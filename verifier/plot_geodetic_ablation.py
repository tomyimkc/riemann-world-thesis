#!/usr/bin/env python3
"""Figure 2.1 -- four-way geodetic precision ablation on log-log axes (M-46).

Writes paper/fig_2_1_geodetic_ablation.pdf from the same computation as
verifier/geodetic_ablation.py. Pure standard library, deterministic, no network
and no third-party plotting dependency: the figure is written directly as a
single-page PDF using the base-14 Helvetica faces, so the artefact is
reproducible byte-for-byte on any machine with CPython.

The script re-derives the ablation table, formats it exactly as
geodetic_ablation.main() does, and refuses to write the figure unless the
SHA-256 of that text equals the published M-46 receipt. The figure therefore
cannot silently drift from the receipt it illustrates.

Usage:  python3 verifier/plot_geodetic_ablation.py [output.pdf]

Licence: Evaluation & Non-Commercial Academic Attribution. Cite Kin Cheong Yim,
Riemann-World(TM), DOI placeholder 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033.
"""
import hashlib
import math
import os
import sys

sys.dont_write_bytecode = True  # a .pyc would embed the absolute source path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import geodetic_ablation as ga  # noqa: E402  (helpers only; main() is not called)

EXPECTED_RECEIPT = "0b2702ab0d5e7b7239ac29fd2d318aae28464c6230dd8627ecfab73ead879149"
DISTANCES = (0.5, 10.0, 26.0, 100.0, 1000.0, 50000.0)
SERIES = (
    ("raw ECEF BF16", (0.70, 0.10, 0.10), "square"),
    ("plain ENU FP16", (0.10, 0.35, 0.75), "circle"),
    ("plain ENU FP32", (0.10, 0.55, 0.25), "triangle"),
    ("contracted FP16", (0.15, 0.15, 0.15), "diamond"),
)

WIDTH, HEIGHT = 470.0, 352.0
PX0, PX1 = 68.0, 454.0
PY0, PY1 = 48.0, 302.0

HELV = {
    " ": 278, "!": 278, "(": 333, ")": 333, "+": 584, ",": 278, "-": 333, ".": 278,
    "/": 278, ":": 278, "=": 584, "%": 889, "0": 556, "1": 556, "2": 556, "3": 556,
    "4": 556, "5": 556, "6": 556, "7": 556, "8": 556, "9": 556,
    "A": 667, "B": 667, "C": 722, "D": 722, "E": 667, "F": 611, "G": 778, "H": 722,
    "I": 278, "J": 500, "K": 667, "L": 556, "M": 833, "N": 722, "O": 778, "P": 667,
    "Q": 778, "R": 722, "S": 667, "T": 611, "U": 722, "V": 667, "W": 944, "X": 667,
    "Y": 667, "Z": 611,
    "a": 556, "b": 556, "c": 500, "d": 556, "e": 556, "f": 278, "g": 556, "h": 556,
    "i": 222, "j": 222, "k": 500, "l": 222, "m": 833, "n": 556, "o": 556, "p": 556,
    "q": 556, "r": 333, "s": 500, "t": 278, "u": 556, "v": 500, "w": 722, "x": 500,
    "y": 500, "z": 500,
}


def text_width(s, size):
    return sum(HELV.get(ch, 556) for ch in s) / 1000.0 * size


def esc(s):
    return s.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")


def compute():
    """Re-derive the ablation exactly as geodetic_ablation.main() does."""
    dirs = ga.directions(ga.N_DIRS)
    header = "d(m) | raw ECEF BF16 | ENU FP16 | ENU FP32 | contracted FP16"
    lines = [header, "-" * len(header)]
    rows = []
    for d in DISTANCES:
        acc = [0.0, 0.0, 0.0, 0.0]
        for dx, dy, dz in dirs:
            x = (dx * d, dy * d, dz * d)
            ecef = (x[0] + ga.R_EARTH, x[1], x[2])
            q = [ga.bf16(v) for v in ecef]
            acc[0] += sum((ecef[i] - q[i]) ** 2 for i in range(3))
            q = [ga.f16(v) for v in x]
            acc[1] += sum((x[i] - q[i]) ** 2 for i in range(3))
            q = [ga.f32(v) for v in x]
            acc[2] += sum((x[i] - q[i]) ** 2 for i in range(3))
            u = [ga.f16(v) for v in ga.contract(x)]
            xr = ga.invert(u)
            acc[3] += sum((x[i] - xr[i]) ** 2 for i in range(3))
        vals = [1000.0 * math.sqrt(a / len(dirs)) for a in acc]
        rows.append((d, vals))
        lines.append("%9.1f | %16.4f | %11.4f | %11.6f | %11.4f" % (d, vals[0], vals[1], vals[2], vals[3]))
    return rows, "\n".join(lines)


class Canvas(object):
    def __init__(self):
        self.ops = []

    def line(self, x1, y1, x2, y2, rgb=(0, 0, 0), w=0.6, dash=None):
        d = "[] 0 d" if dash is None else "[%s] 0 d" % " ".join("%.2f" % v for v in dash)
        self.ops.append("q %.3f %.3f %.3f RG %.2f w %s %.2f %.2f m %.2f %.2f l S Q"
                        % (rgb[0], rgb[1], rgb[2], w, d, x1, y1, x2, y2))

    def polyline(self, pts, rgb, w=1.0):
        if not pts:
            return
        seg = " ".join("%.2f %.2f %s" % (x, y, "m" if i == 0 else "l")
                       for i, (x, y) in enumerate(pts))
        self.ops.append("q %.3f %.3f %.3f RG %.2f w [] 0 d %s S Q"
                        % (rgb[0], rgb[1], rgb[2], w, seg))

    def text(self, x, y, s, size=8.0, font="F1", rgb=(0, 0, 0), align="left", rotate=False):
        w = text_width(s, size)
        if rotate:
            if align == "center":
                y -= w / 2.0
            elif align == "right":
                y -= w
            tm = "0 1 -1 0 %.2f %.2f" % (x, y)
        else:
            if align == "center":
                x -= w / 2.0
            elif align == "right":
                x -= w
            tm = "1 0 0 1 %.2f %.2f" % (x, y)
        self.ops.append("q BT /%s %.2f Tf %.3f %.3f %.3f rg %s Tm (%s) Tj ET Q"
                        % (font, size, rgb[0], rgb[1], rgb[2], tm, esc(s)))

    def marker(self, kind, x, y, r, rgb):
        if kind == "square":
            path = "%.2f %.2f %.2f %.2f re" % (x - r, y - r, 2 * r, 2 * r)
        elif kind == "circle":
            k = 0.5523 * r
            path = ("%.2f %.2f m %.2f %.2f %.2f %.2f %.2f %.2f c "
                    "%.2f %.2f %.2f %.2f %.2f %.2f c "
                    "%.2f %.2f %.2f %.2f %.2f %.2f c "
                    "%.2f %.2f %.2f %.2f %.2f %.2f c h"
                    % (x + r, y, x + r, y + k, x + k, y + r, x, y + r,
                       x - k, y + r, x - r, y + k, x - r, y,
                       x - r, y - k, x - k, y - r, x, y - r,
                       x + k, y - r, x + r, y - k, x + r, y))
        elif kind == "triangle":
            path = "%.2f %.2f m %.2f %.2f l %.2f %.2f l h" % (
                x, y + r, x - 0.866 * r, y - 0.5 * r, x + 0.866 * r, y - 0.5 * r)
        else:  # diamond
            path = "%.2f %.2f m %.2f %.2f l %.2f %.2f l %.2f %.2f l h" % (
                x, y + r, x + r, y, x, y - r, x - r, y)
        self.ops.append("q %.3f %.3f %.3f rg 1 1 1 RG 0.50 w %s B Q"
                        % (rgb[0], rgb[1], rgb[2], path))

    def pow10(self, x, y, exp, size=7.0, align="right"):
        base, sup = "10", str(exp)
        total = text_width(base, size) + text_width(sup, size * 0.72)
        if align == "right":
            x0 = x - total
        elif align == "center":
            x0 = x - total / 2.0
        else:
            x0 = x
        self.text(x0, y, base, size)
        self.text(x0 + text_width(base, size), y + size * 0.38, sup, size * 0.72)


def build_figure(rows):
    c = Canvas()
    xs = [d for d, _ in rows]
    allv = [v for _, vals in rows for v in vals]
    lx0, lx1 = -0.5, 5.0
    ly0 = math.floor(math.log10(min(allv))) - 0.5
    ly1 = math.ceil(math.log10(max(allv))) + 0.5

    def mx(v):
        return PX0 + (math.log10(v) - lx0) / (lx1 - lx0) * (PX1 - PX0)

    def my(v):
        return PY0 + (math.log10(v) - ly0) / (ly1 - ly0) * (PY1 - PY0)

    grid = (0.86, 0.86, 0.86)
    axis = (0.25, 0.25, 0.25)

    # decade gridlines and tick labels
    for k in range(0, 5):
        x = mx(10.0 ** k)
        c.line(x, PY0, x, PY1, grid, 0.4)
        c.line(x, PY0, x, PY0 - 3.0, axis, 0.6)
        label = {0: "1", 1: "10", 2: "100", 3: "1 000", 4: "10 000"}[k]
        c.text(x, PY0 - 11.0, label, 7.0, align="center")
        for m in range(2, 10):
            xm = mx(m * 10.0 ** k)
            if PX0 < xm < PX1:
                c.line(xm, PY0, xm, PY0 - 1.8, axis, 0.4)
    for k in range(int(math.ceil(ly0)), int(math.floor(ly1)) + 1):
        y = my(10.0 ** k)
        c.line(PX0, y, PX1, y, grid, 0.4)
        c.line(PX0, y, PX0 - 3.0, y, axis, 0.6)
        for m in range(2, 10):
            ym = my(m * 10.0 ** k)
            if PY0 < ym < PY1:
                c.line(PX0, ym, PX0 - 1.8, ym, axis, 0.4)
        if k % 2 == 0:
            c.pow10(PX0 - 6.0, y - 2.4, k, 7.0, align="right")

    # frame
    c.line(PX0, PY0, PX1, PY0, axis, 0.8)
    c.line(PX0, PY1, PX1, PY1, axis, 0.8)
    c.line(PX0, PY0, PX0, PY1, axis, 0.8)
    c.line(PX1, PY0, PX1, PY1, axis, 0.8)

    # 26 m crossover marker
    x26 = mx(26.0)
    c.line(x26, PY0, x26, PY1, (0.55, 0.55, 0.55), 0.5, dash=(1.5, 2.0))
    c.text(x26 + 2.5, PY1 - 9.0, "26 m: plain ENU FP16 ties the contraction", 6.4,
           rgb=(0.35, 0.35, 0.35))

    # series
    for si, (label, rgb, kind) in enumerate(SERIES):
        pts = [(mx(d), my(vals[si])) for d, vals in rows]
        c.polyline(pts, rgb, 1.1)
        for (x, y) in pts:
            c.marker(kind, x, y, 2.3, rgb)

    # legend row above the plot
    lx = PX0
    ly = PY1 + 22.0
    for label, rgb, kind in SERIES:
        c.line(lx, ly, lx + 12.0, ly, rgb, 1.1)
        c.marker(kind, lx + 6.0, ly, 2.3, rgb)
        c.text(lx + 15.0, ly - 2.6, label, 7.2)
        lx += 15.0 + text_width(label, 7.2) + 12.0

    # axis titles
    c.text((PX0 + PX1) / 2.0, PY0 - 26.0, "distance from the chart origin (m, log scale)",
           7.6, align="center")
    c.text(PX0 - 46.0, (PY0 + PY1) / 2.0, "3-D RMS positional error (mm, log scale)",
           7.6, align="center", rotate=True)
    return c.ops


def build_pdf(ops):
    stream = "\n".join(ops).encode("latin-1")
    objs = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
        ("<< /Type /Page /Parent 2 0 R /MediaBox [0 0 %.2f %.2f] /Resources "
         "<< /Font << /F1 4 0 R /F2 5 0 R >> >> /Contents 6 0 R >>" % (WIDTH, HEIGHT)).encode("latin-1"),
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>",
        ("<< /Length %d >>\nstream\n" % len(stream)).encode("latin-1") + stream + b"\nendstream",
    ]
    out = bytearray(b"%PDF-1.4\n")
    offsets = []
    for i, body in enumerate(objs, start=1):
        offsets.append(len(out))
        out += ("%d 0 obj\n" % i).encode("latin-1") + body + b"\nendobj\n"
    xref = len(out)
    out += ("xref\n0 %d\n" % (len(objs) + 1)).encode("latin-1")
    out += b"0000000000 65535 f \n"
    for off in offsets:
        out += ("%010d 00000 n \n" % off).encode("latin-1")
    out += ("trailer\n<< /Size %d /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n"
            % (len(objs) + 1, xref)).encode("latin-1")
    return bytes(out)


def main():
    rows, text = compute()
    receipt = hashlib.sha256(text.encode("utf-8")).hexdigest()
    if receipt != EXPECTED_RECEIPT:
        sys.stderr.write("refusing to write the figure: recomputed table receipt\n  %s\n"
                         "does not equal the published M-46 receipt\n  %s\n"
                         % (receipt, EXPECTED_RECEIPT))
        return 2

    out_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "paper", "fig_2_1_geodetic_ablation.pdf")
    pdf = build_pdf(build_figure(rows))
    with open(out_path, "wb") as fh:
        fh.write(pdf)

    print("Figure 2.1 -- four-way geodetic ablation (M-46), log-log")
    print("table receipt verified: " + receipt)
    print()
    print(text)
    print()
    print("wrote %s (%d bytes)" % (out_path, len(pdf)))
    print("figure_sha256: " + hashlib.sha256(pdf).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
