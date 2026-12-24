#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Read-only OpenEXR v2 header validator for the Riemann-World(TM) metric AOV profile.

Parses the magic number, version field and flags, walks the attribute list, and
checks that the required AOV channels are declared as 32-bit FLOAT and that the
header does not contradict bit-exact round-tripping. Pure Python standard
library; no OpenEXR library is required or used.

Scope: single-part scanline or tiled image headers (version 2). Pixel data is
never read, so this validator cannot prove bit-exactness by itself; it checks
that the header declares configuration compatible with bit-exact round-tripping.

License: Evaluation & Non-Commercial Academic Attribution License only.
Non-commercial academic use only. Cite Kin Cheong Yim, Riemann-World(TM),
DOI placeholder 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033.
"""

import argparse
import io
import math
import struct
import sys

EXR_MAGIC = 20000630  # 0x01312f76, stored little-endian
EXR_VERSION = 2
TILED_FLAG = 0x200
LONG_NAMES_FLAG = 0x400
NON_IMAGE_FLAG = 0x800
MULTI_PART_FLAG = 0x1000
KNOWN_FLAGS = TILED_FLAG | LONG_NAMES_FLAG | NON_IMAGE_FLAG | MULTI_PART_FLAG

PIXEL_UINT, PIXEL_HALF, PIXEL_FLOAT = 0, 1, 2
PIXEL_TYPE_NAMES = {0: "UINT", 1: "HALF", 2: "FLOAT"}

COMPRESSION_NAMES = {
    0: "NO_COMPRESSION", 1: "RLE", 2: "ZIPS", 3: "ZIP", 4: "PIZ",
    5: "PXR24", 6: "B44", 7: "B44A", 8: "DWAA", 9: "DWAB",
}
# Compression codes that are lossless for 32-bit float data. PXR24 truncates
# float mantissas; B44/B44A are lossy; DWAA/DWAB are lossy.
LOSSLESS_COMPRESSIONS = {0, 1, 2, 3, 4}

REQUIRED_ATTRS = (
    "channels", "compression", "dataWindow", "displayWindow",
    "lineOrder", "pixelAspectRatio", "screenWindowCenter", "screenWindowWidth",
)
# Profile defaults for the metric AOVs: colour, alpha, linear depth, metric depth.
DEFAULT_REQUIRED_AOVS = ("R", "G", "B", "A", "Z", "metric_depth")
MAX_IMAGE_DIM = 65536
MAX_ATTR_SIZE = 64 * 1024 * 1024

KNOWN_ATTR_TYPES = {
    "box2i", "box2f", "chlist", "chromaticities", "compression", "double",
    "envmap", "float", "floatvector", "half", "int", "intvector", "keycode",
    "lineOrder", "m33d", "m33f", "preview", "rational", "string",
    "stringvector", "doublevector", "tiledesc", "timecode", "uint", "v2d",
    "v2f", "v2i", "v3d", "v3f",
}
FIXED_TYPE_SIZES = {
    "box2f": 16, "chromaticities": 32, "double": 8, "float": 4, "half": 2,
    "int": 4, "keycode": 28, "m33d": 72, "m33f": 36, "rational": 8,
    "timecode": 8, "uint": 4, "v2d": 16, "v2f": 8, "v2i": 8, "v3d": 24,
    "v3f": 12,
}


class ExrError(Exception):
    pass


class _Reader:
    def __init__(self, stream):
        self.stream = stream
        self.pos = 0

    def read(self, n):
        if n < 0:
            raise ExrError("negative read length")
        b = self.stream.read(n)
        if len(b) != n:
            raise ExrError("unexpected end of header (wanted {} bytes, got {})".format(n, len(b)))
        self.pos += n
        return b

    def u32(self):
        return struct.unpack("<I", self.read(4))[0]

    def i32(self):
        return struct.unpack("<i", self.read(4))[0]

    def cstr(self, max_len=256):
        out = bytearray()
        while True:
            c = self.read(1)[0]
            if c == 0:
                break
            out.append(c)
            if len(out) > max_len:
                raise ExrError("NUL-terminated name exceeds {} bytes".format(max_len))
        try:
            return out.decode("ascii")
        except UnicodeDecodeError:
            raise ExrError("attribute or channel name is not ASCII")


def _parse_chlist(raw):
    channels = []
    i = 0
    n = len(raw)
    while True:
        if i >= n:
            raise ExrError("chlist missing terminating NUL byte")
        if raw[i] == 0:
            i += 1
            break
        j = raw.find(b"\x00", i)
        if j < 0:
            raise ExrError("unterminated channel name in chlist")
        try:
            cname = raw[i:j].decode("ascii")
        except UnicodeDecodeError:
            raise ExrError("channel name is not ASCII")
        if cname == "":
            raise ExrError("empty channel name in chlist")
        i = j + 1
        if i + 16 > n:
            raise ExrError("truncated channel entry for '{}'".format(cname))
        pixel_type, p_linear, x_samp, y_samp = struct.unpack_from("<iB3xii", raw, i)
        i += 16
        if pixel_type not in (PIXEL_UINT, PIXEL_HALF, PIXEL_FLOAT):
            raise ExrError("channel '{}' has invalid pixel type {}".format(cname, pixel_type))
        if x_samp < 1 or y_samp < 1:
            raise ExrError("channel '{}' has invalid sampling ({}, {})".format(cname, x_samp, y_samp))
        channels.append({
            "name": cname, "pixel_type": pixel_type, "p_linear": p_linear,
            "x_sampling": x_samp, "y_sampling": y_samp,
        })
    if i != n:
        raise ExrError("trailing bytes inside chlist attribute")
    if not channels:
        raise ExrError("chlist declares no channels")
    return channels


def _parse_attr(name, atype, raw):
    size = len(raw)
    if atype in FIXED_TYPE_SIZES and size != FIXED_TYPE_SIZES[atype]:
        raise ExrError("attribute '{}' of type '{}' has size {} (expected {})".format(
            name, atype, size, FIXED_TYPE_SIZES[atype]))
    value = None
    if atype == "chlist":
        value = _parse_chlist(raw)
    elif atype == "box2i":
        if size != 16:
            raise ExrError("attribute '{}' (box2i) has size {} (expected 16)".format(name, size))
        value = struct.unpack("<iiii", raw)
    elif atype == "compression":
        if size != 1:
            raise ExrError("attribute '{}' (compression) has size {} (expected 1)".format(name, size))
        value = raw[0]
    elif atype == "lineOrder":
        if size != 1:
            raise ExrError("attribute '{}' (lineOrder) has size {} (expected 1)".format(name, size))
        value = raw[0]
    elif atype == "float":
        value = struct.unpack("<f", raw)[0]
    elif atype == "int":
        value = struct.unpack("<i", raw)[0]
    elif atype == "v2f":
        value = struct.unpack("<ff", raw)
    elif atype == "string":
        value = raw.decode("ascii", "replace")
    elif atype == "tiledesc":
        if size != 9:
            raise ExrError("attribute '{}' (tiledesc) has size {} (expected 9)".format(name, size))
        xs, ys, mode = struct.unpack("<IIB", raw)
        value = {
            "x_size": xs, "y_size": ys,
            "level_mode": mode & 0x0F, "rounding_mode": (mode >> 4) & 0x0F,
        }
    elif atype == "envmap":
        if size != 1:
            raise ExrError("attribute '{}' (envmap) has size {} (expected 1)".format(name, size))
        value = raw[0]
    return {
        "type": atype, "value": value, "size": size,
        "known_type": atype in KNOWN_ATTR_TYPES,
    }


def _flag_names(flags):
    names = []
    for bit, nm in ((TILED_FLAG, "TILED"), (LONG_NAMES_FLAG, "LONG_NAMES"),
                    (NON_IMAGE_FLAG, "NON_IMAGE"), (MULTI_PART_FLAG, "MULTI_PART")):
        if flags & bit:
            names.append(nm)
    return names


def _check_box(label, box, errors):
    xmin, ymin, xmax, ymax = box
    if xmax < xmin or ymax < ymin:
        errors.append("{} has inverted bounds {}".format(label, box))
        return
    w = xmax - xmin + 1
    h = ymax - ymin + 1
    if w < 1 or h < 1:
        errors.append("{} is empty: {}x{}".format(label, w, h))
    if w > MAX_IMAGE_DIM or h > MAX_IMAGE_DIM:
        errors.append("{} dimensions {}x{} exceed the validator limit of {} per side".format(
            label, w, h, MAX_IMAGE_DIM))


def _validate(attrs, flags, required_aovs, errors, warnings, info):
    for req in REQUIRED_ATTRS:
        if req not in attrs:
            errors.append("missing required OpenEXR header attribute '{}'".format(req))

    if "channels" in attrs:
        ch = attrs["channels"]["value"]
        info["channels"] = [(c["name"], PIXEL_TYPE_NAMES.get(c["pixel_type"], str(c["pixel_type"])))
                            for c in ch]
        by_name = {}
        for c in ch:
            if c["name"] in by_name:
                errors.append("duplicate channel name '{}'".format(c["name"]))
            by_name[c["name"]] = c
        for req_name in required_aovs:
            c = by_name.get(req_name)
            if c is None:
                errors.append("missing required AOV channel '{}'".format(req_name))
                continue
            if c["pixel_type"] != PIXEL_FLOAT:
                errors.append("required AOV channel '{}' is declared {}; required AOV channels must be FLOAT "
                              "(32-bit) for bit-exact round-tripping".format(
                                  req_name, PIXEL_TYPE_NAMES.get(c["pixel_type"], str(c["pixel_type"]))))
            if c["x_sampling"] != 1 or c["y_sampling"] != 1:
                errors.append("required AOV channel '{}' has sampling ({}, {}); required channels must be full "
                              "resolution (1, 1)".format(req_name, c["x_sampling"], c["y_sampling"]))
        non_float = [c["name"] for c in ch if c["pixel_type"] != PIXEL_FLOAT]
        if non_float:
            warnings.append("non-FLOAT channels present (allowed only for non-required auxiliary channels): "
                            + ", ".join(non_float))

    if "compression" in attrs:
        comp = attrs["compression"]["value"]
        info["compression"] = "{} ({})".format(COMPRESSION_NAMES.get(comp, "UNKNOWN"), comp)
        if comp not in COMPRESSION_NAMES:
            errors.append("invalid compression code {}".format(comp))
        elif comp not in LOSSLESS_COMPRESSIONS:
            errors.append("compression {} ({}) is lossy or not bit-exact; it contradicts bit-exact "
                          "round-tripping".format(COMPRESSION_NAMES[comp], comp))

    if "dwaCompressionLevel" in attrs:
        lvl = attrs["dwaCompressionLevel"]["value"]
        if lvl is None or lvl != 0.0:
            errors.append("dwaCompressionLevel = {} contradicts bit-exact round-tripping "
                          "(must be absent or 0.0)".format(lvl))

    dw = attrs["dataWindow"]["value"] if "dataWindow" in attrs else None
    dpw = attrs["displayWindow"]["value"] if "displayWindow" in attrs else None
    if dw is not None:
        info["dataWindow"] = dw
        _check_box("dataWindow", dw, errors)
    if dpw is not None:
        info["displayWindow"] = dpw
        _check_box("displayWindow", dpw, errors)
    if dw is not None and dpw is not None:
        if not (dpw[0] <= dw[0] and dpw[1] <= dw[1] and dw[2] <= dpw[2] and dw[3] <= dpw[3]):
            errors.append("dataWindow {} is not contained in displayWindow {}; this profile requires the data "
                          "window to be a crop of the display window".format(dw, dpw))

    if "lineOrder" in attrs:
        lo = attrs["lineOrder"]["value"]
        if lo not in (0, 1, 2):
            errors.append("invalid lineOrder value {} (expected 0, 1 or 2)".format(lo))

    if "pixelAspectRatio" in attrs:
        par = attrs["pixelAspectRatio"]["value"]
        if not (isinstance(par, float) and math.isfinite(par) and par > 0.0):
            errors.append("pixelAspectRatio must be finite and > 0, got {}".format(par))

    if "screenWindowWidth" in attrs:
        sww = attrs["screenWindowWidth"]["value"]
        if not (isinstance(sww, float) and math.isfinite(sww) and sww >= 0.0):
            errors.append("screenWindowWidth must be finite and >= 0, got {}".format(sww))

    if "screenWindowCenter" in attrs:
        swc = attrs["screenWindowCenter"]["value"]
        if not all(math.isfinite(v) for v in swc):
            errors.append("screenWindowCenter must be finite")

    tiled = bool(flags & TILED_FLAG)
    if tiled:
        if "tiles" not in attrs:
            errors.append("TILED flag is set but no 'tiles' (tiledesc) attribute is present")
        else:
            tl = attrs["tiles"]["value"]
            if tl["level_mode"] not in (0, 1, 2):
                errors.append("tiledesc has invalid level mode {}".format(tl["level_mode"]))
            if tl["rounding_mode"] not in (0, 1):
                errors.append("tiledesc has invalid rounding mode {}".format(tl["rounding_mode"]))
            if tl["x_size"] < 1 or tl["y_size"] < 1:
                errors.append("tiledesc has non-positive tile size {}x{}".format(tl["x_size"], tl["y_size"]))
    elif "tiles" in attrs:
        errors.append("'tiles' attribute present but TILED flag (0x200) is not set")

    if "type" in attrs:
        t = attrs["type"]["value"]
        info["type"] = t
        if t not in ("scanlineimage", "tiledimage"):
            errors.append("unsupported header 'type' {!r}; this single-part image validator accepts "
                          "'scanlineimage' or 'tiledimage'".format(t))
        elif t == "scanlineimage" and tiled:
            errors.append("header type is 'scanlineimage' but TILED flag is set (contradiction)")
        elif t == "tiledimage" and not tiled:
            errors.append("header type is 'tiledimage' but TILED flag is not set (contradiction)")

    info["required_aovs"] = list(required_aovs)


def inspect_exr(stream, required_aovs=DEFAULT_REQUIRED_AOVS):
    """Inspect an OpenEXR v2 header from a binary stream; pixel data is not read."""
    required_aovs = tuple(required_aovs)
    info = {
        "magic": None, "version": None, "flags": None, "flag_names": [],
        "attributes": [],
    }
    errors = []
    warnings = []
    try:
        rd = _Reader(stream)
        magic = rd.u32()
        info["magic"] = "0x{:08x}".format(magic)
        if magic != EXR_MAGIC:
            raise ExrError("bad magic 0x{:08x}; expected 0x{:08x}".format(magic, EXR_MAGIC))
        vf = rd.u32()
        version = vf & 0xFF
        flags = vf & 0xFFFFFF00
        info["version"] = version
        info["flags"] = "0x{:04x}".format(flags)
        info["flag_names"] = _flag_names(flags)
        if version != EXR_VERSION:
            raise ExrError("unsupported OpenEXR version {}; this validator accepts version 2 only".format(version))
        unknown = flags & ~KNOWN_FLAGS
        if unknown:
            raise ExrError("unknown version flag bits 0x{:x}".format(unknown))
        if flags & NON_IMAGE_FLAG:
            raise ExrError("deep/non-image EXR (NON_IMAGE flag) is outside this image-AOV validator scope")
        if flags & MULTI_PART_FLAG:
            raise ExrError("multipart EXR (MULTI_PART flag) is outside this single-part AOV validator scope")
        attrs = {}
        while True:
            name = rd.cstr()
            if name == "":
                break
            atype = rd.cstr()
            if atype == "":
                raise ExrError("attribute '{}' has an empty type name".format(name))
            size = rd.i32()
            if size < 0 or size > MAX_ATTR_SIZE:
                raise ExrError("attribute '{}' has invalid size {}".format(name, size))
            raw = rd.read(size)
            if name in attrs:
                raise ExrError("duplicate attribute '{}'".format(name))
            attrs[name] = _parse_attr(name, atype, raw)
        info["header_bytes"] = rd.pos
    except ExrError as exc:
        errors.append(str(exc))
        return {"ok": False, "errors": errors, "warnings": warnings, "info": info}

    info["attribute_count"] = len(attrs)
    info["attributes"] = [(n, attrs[n]["type"], attrs[n]["size"]) for n in attrs]
    unknown_types = sorted({attrs[n]["type"] for n in attrs if not attrs[n]["known_type"]})
    if unknown_types:
        warnings.append("unknown attribute types skipped by declared size: " + ", ".join(unknown_types))
    _validate(attrs, flags, required_aovs, errors, warnings, info)
    return {"ok": not errors, "errors": errors, "warnings": warnings, "info": info}


# ---------------------------------------------------------------------------
# In-memory header construction for --selftest
# ---------------------------------------------------------------------------

def _attr(name, atype, payload):
    return (name.encode("ascii") + b"\x00" + atype.encode("ascii") + b"\x00"
            + struct.pack("<i", len(payload)) + payload)


def build_header_bytes(channels, compression=0, data_window=(0, 0, 1919, 1079),
                       display_window=None, flags=0, magic=EXR_MAGIC,
                       version=EXR_VERSION, extra_attrs=None):
    """Build a minimal single-part OpenEXR v2 header (no pixel data)."""
    if display_window is None:
        display_window = data_window
    chlist = b"".join(
        n.encode("ascii") + b"\x00" + struct.pack("<iB3xii", pt, 0, 1, 1)
        for n, pt in channels
    ) + b"\x00"
    parts = [
        _attr("channels", "chlist", chlist),
        _attr("compression", "compression", bytes([compression])),
        _attr("dataWindow", "box2i", struct.pack("<iiii", *data_window)),
        _attr("displayWindow", "box2i", struct.pack("<iiii", *display_window)),
        _attr("lineOrder", "lineOrder", bytes([0])),
        _attr("pixelAspectRatio", "float", struct.pack("<f", 1.0)),
        _attr("screenWindowCenter", "v2f", struct.pack("<ff", 0.0, 0.0)),
        _attr("screenWindowWidth", "float", struct.pack("<f", 1.0)),
    ]
    if extra_attrs:
        for name, atype, payload in extra_attrs:
            parts.append(_attr(name, atype, payload))
    prefix = struct.pack("<II", magic, (version & 0xFF) | (flags & 0xFFFFFF00))
    return prefix + b"".join(parts) + b"\x00"


def selftest():
    required = DEFAULT_REQUIRED_AOVS
    channels = [(n, PIXEL_FLOAT) for n in required]
    bad_ch = [(n, PIXEL_HALF if n == "Z" else PIXEL_FLOAT) for n in required]
    missing = [(n, PIXEL_FLOAT) for n in required if n != "metric_depth"]
    cases = [
        ("valid_minimal", build_header_bytes(
            channels, extra_attrs=[("comment", "string", b"synthetic selftest frame")]),
         True, None),
        ("bad_magic", build_header_bytes(channels, magic=0xDEADBEEF),
         False, "bad magic"),
        ("half_precision_required_aov", build_header_bytes(bad_ch),
         False, "must be FLOAT"),
        ("lossy_compression_dwaa", build_header_bytes(channels, compression=8),
         False, "lossy"),
        ("inverted_data_window", build_header_bytes(
            channels, data_window=(100, 100, 50, 50), display_window=(0, 0, 1919, 1079)),
         False, "inverted"),
        ("missing_required_aov", build_header_bytes(missing),
         False, "missing required AOV channel 'metric_depth'"),
    ]
    all_ok = True
    lines = ["OpenEXR v2 AOV header checker selftest (in-memory headers; no files written)"]
    for name, data, expect_ok, expect_sub in cases:
        res = inspect_exr(io.BytesIO(data), required)
        ok = (res["ok"] == expect_ok)
        if expect_sub is not None:
            ok = ok and (expect_sub in " | ".join(res["errors"]))
        all_ok = all_ok and ok
        lines.append("  {:<32} expected={:<6} got={:<6} {}  {}".format(
            name, "accept" if expect_ok else "reject",
            "accept" if res["ok"] else "reject", "OK" if ok else "MISMATCH",
            ("errors=" + " | ".join(res["errors"])) if res["errors"] else ""))
    lines.append("selftest: " + ("PASS" if all_ok else "FAIL"))
    print("\n".join(lines))
    return 0 if all_ok else 1


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Read-only OpenEXR v2 header validator for the Riemann-World(TM) metric AOV profile.")
    ap.add_argument("--file", help="path to an OpenEXR v2 file; only the header is read")
    ap.add_argument("--require", default=",".join(DEFAULT_REQUIRED_AOVS),
                    help="comma-separated required AOV channel names (default: "
                         + ",".join(DEFAULT_REQUIRED_AOVS) + ")")
    ap.add_argument("--selftest", action="store_true",
                    help="validate one in-memory good header and several malformed headers")
    args = ap.parse_args(argv)
    if args.selftest:
        return selftest()
    if not args.file:
        ap.error("provide --file PATH or --selftest")
    required = tuple(s for s in (x.strip() for x in args.require.split(",")) if s)
    if not required:
        ap.error("--require must name at least one channel")
    try:
        with open(args.file, "rb") as f:
            res = inspect_exr(f, required)
    except OSError as exc:
        print("error: cannot open file: {}".format(exc))
        return 2

    info = res["info"]
    lines = [
        "OpenEXR v2 AOV header check (read-only; pure stdlib; no OpenEXR library)",
        "source: " + args.file,
        "magic: {}; version: {}; flags: {} ({})".format(
            info.get("magic", "unreadable"), info.get("version", "?"),
            info.get("flags", "?"), ", ".join(info.get("flag_names", [])) or "none"),
    ]
    if "attribute_count" in info:
        lines.append("attributes parsed: {} (header bytes consumed: {})".format(
            info["attribute_count"], info.get("header_bytes", "?")))
        for name, atype, size in info["attributes"]:
            lines.append("  attr {:<22} type={:<10} size={}".format(name, atype, size))
    if "channels" in info:
        lines.append("channels: " + ", ".join("{}:{}".format(n, t) for n, t in info["channels"]))
    if "compression" in info:
        lines.append("compression: " + info["compression"])
    for key in ("dataWindow", "displayWindow"):
        if key in info:
            b = info[key]
            lines.append("{}: {} -> {}x{}".format(key, b, b[2] - b[0] + 1, b[3] - b[1] + 1))
    lines.append("required AOVs (FLOAT, full resolution, bit-exact): " + ", ".join(required))
    for w in res["warnings"]:
        lines.append("warning: " + w)
    if res["errors"]:
        lines.append("errors ({}):".format(len(res["errors"])))
        for e in res["errors"]:
            lines.append("  - " + e)
    else:
        lines.append("errors: none")
    lines.append("verdict: " + ("PASS" if res["ok"] else "FAIL"))
    print("\n".join(lines))
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
