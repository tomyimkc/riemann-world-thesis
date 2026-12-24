#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Pure-stdlib validator for the WorldStateSnapshot JSON Schema (draft 2020-12 subset).

Reads the sibling schema file world_state_snapshot.schema.json and interprets
the subset of JSON Schema keywords that the schema uses:

    type, const, enum, required, properties, additionalProperties (false or
    schema), items, minItems, maxItems, minimum, maximum, exclusiveMinimum,
    exclusiveMaximum, pattern, minLength, maxLength, $ref (local JSON Pointer)

plus a few cross-field semantic checks (unique chart ids, unique actor ids,
calendar-valid UTC timestamp, principal point within 2x image bounds).
Any schema keyword outside the supported subset raises an error instead of
being silently ignored. No third-party package (jsonschema is NOT imported),
no network access, read-only.

Usage:
    python3 validate_snapshot.py --selftest
    python3 validate_snapshot.py --print-example
    python3 validate_snapshot.py SNAPSHOT.json [SNAPSHOT.json ...]

License: Evaluation & Non-Commercial Academic Attribution License only.
Cite Kin Cheong Yim, Riemann-World(TM), DOI placeholder 10.5281/zenodo.XXXXXXX,
ORCID 0009-0005-9520-0033.
"""

import argparse
import copy
import datetime as _dt
import json
import math
import os
import re
import sys

VERSION = "1.0.0"
HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_SCHEMA_PATH = os.path.join(HERE, "world_state_snapshot.schema.json")

SUPPORTED_KEYWORDS = {
    "$ref", "type", "const", "enum", "required", "properties",
    "additionalProperties", "items", "minItems", "maxItems", "minimum",
    "maximum", "exclusiveMinimum", "exclusiveMaximum", "pattern",
    "minLength", "maxLength",
}
ANNOTATION_KEYWORDS = {"$schema", "$id", "$defs", "title", "description", "examples", "$comment", "default"}
TYPE_NAMES = {"object", "array", "string", "boolean", "null", "number", "integer"}

VALID_EXAMPLE = {
    "schema_version": "1.0.0",
    "timestamp": "2026-12-24T04:30:00Z",
    "frame_id": "frame-000042",
    "charts": [
        {
            "id": "C01",
            "anchor_latitude_deg": 22.3,
            "anchor_longitude_deg": 114.17,
            "anchor_height_m": 8.5,
            "r0_m": 25.0,
        },
        {
            "id": "C02",
            "anchor_latitude_deg": 22.3012,
            "anchor_longitude_deg": 114.1715,
            "anchor_height_m": 8.5,
            "r0_m": 25.0,
        },
    ],
    "camera": {
        "model": "pinhole_off_axis",
        "width_px": 1280,
        "height_px": 720,
        "fx_px": 905.0,
        "fy_px": 902.5,
        "cx_px": 643.25,
        "cy_px": 357.5,
    },
    "actors": [
        {"actor_id": "S01", "synthetic": True, "height_m": 1.72, "position_m": [3.5, -2.0, 0.0]},
        {"actor_id": "S02", "synthetic": True, "height_m": 1.68, "position_m": [-1.25, 4.0, 0.0]},
    ],
    "gaussian_count": 184320,
    "provenance": {
        "generator": "synthetic-worldstate-example",
        "license": "Evaluation & Non-Commercial Academic Attribution License",
        "citation": "Kin Cheong Yim, Riemann-World, DOI 10.5281/zenodo.XXXXXXX, ORCID 0009-0005-9520-0033",
        "orcid": "0009-0005-9520-0033",
        "doi": "10.5281/zenodo.XXXXXXX",
        "contains_private_data": False,
    },
    "notes": "Synthetic example snapshot for schema and validator self-test.",
}


class UnsupportedKeyword(Exception):
    pass


# ---------------------------------------------------------------------------
# Strict JSON loading
# ---------------------------------------------------------------------------


def _reject_constant(tok):
    raise ValueError("non-finite JSON constant not allowed: %s" % tok)


def _no_duplicate_keys(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise ValueError("duplicate JSON object key: %r" % k)
        d[k] = v
    return d


def load_json_text(text):
    return json.loads(text, parse_constant=_reject_constant, object_pairs_hook=_no_duplicate_keys)


# ---------------------------------------------------------------------------
# Schema subset validator
# ---------------------------------------------------------------------------


def _is_number(v):
    return isinstance(v, (int, float)) and not isinstance(v, bool) and math.isfinite(v)


def _is_integer(v):
    if isinstance(v, bool):
        return False
    if isinstance(v, int):
        return True
    return isinstance(v, float) and math.isfinite(v) and v.is_integer()


def _type_name(v):
    if v is None:
        return "null"
    if isinstance(v, bool):
        return "boolean"
    if isinstance(v, int):
        return "integer"
    if isinstance(v, float):
        return "number"
    if isinstance(v, str):
        return "string"
    if isinstance(v, list):
        return "array"
    if isinstance(v, dict):
        return "object"
    return type(v).__name__


def _matches_type(v, t):
    if t == "object":
        return isinstance(v, dict)
    if t == "array":
        return isinstance(v, list)
    if t == "string":
        return isinstance(v, str)
    if t == "boolean":
        return isinstance(v, bool)
    if t == "null":
        return v is None
    if t == "number":
        return _is_number(v)
    if t == "integer":
        return _is_integer(v)
    raise UnsupportedKeyword("type %r is not supported by this subset" % t)


def _json_equal(a, b):
    if isinstance(a, bool) or isinstance(b, bool):
        return isinstance(a, bool) and isinstance(b, bool) and a == b
    if _is_number(a) and _is_number(b):
        return a == b
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(_json_equal(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(_json_equal(x, y) for x, y in zip(a, b))
    return a == b


def _resolve_ref(root, ref):
    if not ref.startswith("#/"):
        raise UnsupportedKeyword("only local JSON Pointer $ref is supported: %r" % ref)
    node = root
    for part in ref[2:].split("/"):
        part = part.replace("~1", "/").replace("~0", "~")
        if isinstance(node, dict) and part in node:
            node = node[part]
        else:
            raise ValueError("unresolvable $ref: %r" % ref)
    return node


def validate_node(instance, schema, root, path, errors):
    if schema is True:
        return
    if schema is False:
        errors.append("%s: schema false (no value allowed)" % path)
        return
    if not isinstance(schema, dict):
        raise UnsupportedKeyword("schema node at %s must be an object or boolean" % path)
    for key in schema:
        if key not in SUPPORTED_KEYWORDS and key not in ANNOTATION_KEYWORDS:
            raise UnsupportedKeyword("unsupported schema keyword %r at %s" % (key, path))

    if "$ref" in schema:
        validate_node(instance, _resolve_ref(root, schema["$ref"]), root, path, errors)

    if "type" in schema:
        types = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(_matches_type(instance, t) for t in types):
            errors.append("%s: expected type %s, got %s" % (
                path, "/".join(types), _type_name(instance)))
            return

    if "const" in schema:
        if not _json_equal(instance, schema["const"]):
            errors.append("%s: must equal %r" % (path, schema["const"]))
    if "enum" in schema:
        if not any(_json_equal(instance, e) for e in schema["enum"]):
            errors.append("%s: must be one of %r" % (path, schema["enum"]))

    if isinstance(instance, str):
        if "minLength" in schema and len(instance) < schema["minLength"]:
            errors.append("%s: string shorter than minLength %d" % (path, schema["minLength"]))
        if "maxLength" in schema and len(instance) > schema["maxLength"]:
            errors.append("%s: string longer than maxLength %d" % (path, schema["maxLength"]))
        if "pattern" in schema:
            try:
                if re.search(schema["pattern"], instance) is None:
                    errors.append("%s: does not match pattern %r" % (path, schema["pattern"]))
            except re.error as exc:
                raise UnsupportedKeyword("invalid regex %r: %s" % (schema["pattern"], exc))

    if _is_number(instance):
        if "minimum" in schema and instance < schema["minimum"]:
            errors.append("%s: %r is below minimum %r" % (path, instance, schema["minimum"]))
        if "maximum" in schema and instance > schema["maximum"]:
            errors.append("%s: %r is above maximum %r" % (path, instance, schema["maximum"]))
        if "exclusiveMinimum" in schema and instance <= schema["exclusiveMinimum"]:
            errors.append("%s: %r must be greater than %r" % (path, instance, schema["exclusiveMinimum"]))
        if "exclusiveMaximum" in schema and instance >= schema["exclusiveMaximum"]:
            errors.append("%s: %r must be less than %r" % (path, instance, schema["exclusiveMaximum"]))

    if isinstance(instance, list):
        if "minItems" in schema and len(instance) < schema["minItems"]:
            errors.append("%s: array has %d items, fewer than minItems %d" % (
                path, len(instance), schema["minItems"]))
        if "maxItems" in schema and len(instance) > schema["maxItems"]:
            errors.append("%s: array has %d items, more than maxItems %d" % (
                path, len(instance), schema["maxItems"]))
        if "items" in schema:
            item_schema = schema["items"]
            if not isinstance(item_schema, dict):
                raise UnsupportedKeyword("only a single schema for 'items' is supported")
            for i, item in enumerate(instance):
                validate_node(item, item_schema, root, "%s[%d]" % (path, i), errors)

    if isinstance(instance, dict):
        for rk in schema.get("required", []):
            if rk not in instance:
                errors.append("%s: missing required key %r" % (path, rk))
        props = schema.get("properties", {})
        addl = schema.get("additionalProperties", True)
        for k, v in instance.items():
            if k in props:
                validate_node(v, props[k], root, "%s.%s" % (path, k), errors)
            elif addl is False:
                errors.append("%s: unknown key %r (additionalProperties is false)" % (path, k))
            elif isinstance(addl, dict):
                validate_node(v, addl, root, "%s.%s" % (path, k), errors)


def check_schema_keywords(schema, path="#"):
    """Statically verify that the schema uses only keywords this validator supports."""
    if isinstance(schema, bool):
        return
    if not isinstance(schema, dict):
        raise UnsupportedKeyword("non-object schema at %s" % path)
    for key in schema:
        if key not in SUPPORTED_KEYWORDS and key not in ANNOTATION_KEYWORDS:
            raise UnsupportedKeyword("unsupported keyword %r at %s" % (key, path))
    if "$ref" in schema:
        if not isinstance(schema["$ref"], str):
            raise UnsupportedKeyword("$ref must be a string at %s" % path)
    if "type" in schema:
        ts = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        for t in ts:
            if t not in TYPE_NAMES:
                raise UnsupportedKeyword("unsupported type %r at %s" % (t, path))
    if "items" in schema:
        if not isinstance(schema["items"], dict):
            raise UnsupportedKeyword("items must be a schema object at %s" % path)
        check_schema_keywords(schema["items"], path + ".items")
    for k, sub in schema.get("properties", {}).items():
        check_schema_keywords(sub, path + ".properties." + k)
    addl = schema.get("additionalProperties", True)
    if isinstance(addl, dict):
        check_schema_keywords(addl, path + ".additionalProperties")
    for k, sub in schema.get("$defs", {}).items():
        check_schema_keywords(sub, path + ".$defs." + k)


# ---------------------------------------------------------------------------
# Cross-field semantic checks
# ---------------------------------------------------------------------------

_TS_RE = re.compile(
    r"^(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,9}))?Z$")


def _timestamp_error(ts):
    m = _TS_RE.match(ts)
    if not m:
        return "not an RFC 3339 UTC timestamp"
    y, mo, d, hh, mm, ss = (int(m.group(i)) for i in range(1, 7))
    frac = (m.group(7) or "").ljust(6, "0")[:6]
    us = int(frac) if frac else 0
    try:
        _dt.datetime(y, mo, d, hh, mm, ss, us)
    except ValueError as exc:
        return "not a valid calendar instant (%s)" % exc
    return None


def semantic_checks(doc):
    errs = []
    if not isinstance(doc, dict):
        return errs
    charts = doc.get("charts")
    if isinstance(charts, list):
        cids = [c.get("id") for c in charts if isinstance(c, dict) and "id" in c]
        if len(set(map(repr, cids))) != len(cids):
            errs.append("$.charts: duplicate chart id")
    actors = doc.get("actors")
    if isinstance(actors, list):
        aids = [a.get("actor_id") for a in actors if isinstance(a, dict) and "actor_id" in a]
        if len(set(map(repr, aids))) != len(aids):
            errs.append("$.actors: duplicate actor_id")
    cam = doc.get("camera")
    if isinstance(cam, dict):
        w, h, cx, cy = cam.get("width_px"), cam.get("height_px"), cam.get("cx_px"), cam.get("cy_px")
        if all(_is_number(v) for v in (w, h, cx, cy)):
            if cx > 2.0 * w or cy > 2.0 * h:
                errs.append("$.camera: principal point (cx_px, cy_px) is outside 2x the image bounds")
    ts = doc.get("timestamp")
    if isinstance(ts, str):
        terr = _timestamp_error(ts)
        if terr:
            errs.append("$.timestamp: " + terr)
    return errs


def validate_document(doc, schema):
    errors = []
    try:
        validate_node(doc, schema, schema, "$", errors)
    except UnsupportedKeyword:
        raise
    errors.extend(semantic_checks(doc))
    return errors


# ---------------------------------------------------------------------------
# Self-test / CLI
# ---------------------------------------------------------------------------


def load_schema(path):
    with open(path, "r", encoding="utf-8") as fh:
        return load_json_text(fh.read())


def run_selftest(schema, schema_path):
    print("validate_snapshot v%s self-test" % VERSION)
    print("schema: %s" % os.path.basename(schema_path))
    failures = 0

    try:
        check_schema_keywords(schema)
        print("[PASS] schema_keyword_subset             all schema keywords are supported by this validator")
    except Exception as exc:  # noqa: BLE001 - self-test reporting
        failures += 1
        print("[FAIL] schema_keyword_subset: %s" % exc)

    errs = validate_document(VALID_EXAMPLE, schema)
    if not errs:
        print("[PASS] valid_example                    accepted with 0 errors")
    else:
        failures += 1
        print("[FAIL] valid_example rejected: %s" % errs)

    cases = []

    def add_case(name, mutate):
        doc = copy.deepcopy(VALID_EXAMPLE)
        mutate(doc)
        cases.append((name, doc))

    add_case("missing_required_provenance", lambda d: d.pop("provenance"))
    add_case("unknown_top_level_key", lambda d: d.__setitem__("private_notes", "not allowed"))
    add_case("actor_id_out_of_pattern_S08", lambda d: d["actors"][0].__setitem__("actor_id", "S08"))
    add_case("actor_id_not_synthetic_pattern", lambda d: d["actors"][0].__setitem__("actor_id", "JaneDoe"))
    add_case("actor_synthetic_false", lambda d: d["actors"][0].__setitem__("synthetic", False))
    add_case("chart_r0_zero", lambda d: d["charts"][0].__setitem__("r0_m", 0.0))
    add_case("chart_latitude_out_of_range", lambda d: d["charts"][0].__setitem__("anchor_latitude_deg", 91.0))
    add_case("chart_unknown_key", lambda d: d["charts"][0].__setitem__("anchor_frame", "ECEF"))
    add_case("camera_fx_wrong_type", lambda d: d["camera"].__setitem__("fx_px", "905.0"))
    add_case("camera_width_not_integer", lambda d: d["camera"].__setitem__("width_px", 1280.5))
    add_case("camera_missing_cy", lambda d: d["camera"].pop("cy_px"))
    add_case("camera_principal_point_far_outside", lambda d: d["camera"].__setitem__("cx_px", 5000.0))
    add_case("camera_bad_model_enum", lambda d: d["camera"].__setitem__("model", "fisheye"))
    add_case("gaussian_count_negative", lambda d: d.__setitem__("gaussian_count", -1))
    add_case("gaussian_count_bool", lambda d: d.__setitem__("gaussian_count", True))
    add_case("duplicate_actor_ids", lambda d: d["actors"][1].__setitem__("actor_id", "S01"))
    add_case("duplicate_chart_ids", lambda d: d["charts"][1].__setitem__("id", "C01"))
    add_case("provenance_bad_license", lambda d: d["provenance"].__setitem__("license", "MIT"))
    add_case("provenance_bad_orcid", lambda d: d["provenance"].__setitem__("orcid", "0000-0000-0000-0000"))
    add_case("provenance_bad_doi", lambda d: d["provenance"].__setitem__("doi", "11.1234/not-zenodo"))
    add_case("provenance_private_data_true", lambda d: d["provenance"].__setitem__("contains_private_data", True))
    add_case("provenance_citation_missing_author", lambda d: d["provenance"].__setitem__("citation", "Anonymous"))
    add_case("timestamp_impossible_date", lambda d: d.__setitem__("timestamp", "2026-13-40T25:61:61Z"))
    add_case("schema_version_wrong", lambda d: d.__setitem__("schema_version", "2.0.0"))
    add_case("actor_count_exceeds_seven", lambda d: d.__setitem__(
        "actors", [{"actor_id": "S0%d" % i, "synthetic": True} for i in range(1, 8)] + [{"actor_id": "S01", "synthetic": True}]))
    add_case("empty_charts", lambda d: d.__setitem__("charts", []))
    add_case("nan_gaussian_count", lambda d: d.__setitem__("gaussian_count", float("nan")))

    for name, doc in cases:
        try:
            errs = validate_document(doc, schema)
        except Exception as exc:  # noqa: BLE001 - a raise instead of an error is a test failure
            failures += 1
            print("[FAIL] reject_%-32s validator raised %s" % (name, exc))
            continue
        if errs:
            print("[PASS] reject_%-32s %d error(s); first: %s" % (name, len(errs), errs[0]))
        else:
            failures += 1
            print("[FAIL] reject_%-32s was accepted" % name)

    total = 1 + 1 + len(cases)
    print("SELFTEST: %s (%d checks, %d failed)" % (
        "PASS" if failures == 0 else "FAIL", total, failures))
    return 0 if failures == 0 else 1


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Pure-stdlib validator for the WorldStateSnapshot JSON Schema (draft 2020-12 subset).")
    parser.add_argument("files", nargs="*", help="snapshot JSON files to validate")
    parser.add_argument("--selftest", action="store_true", help="run in-memory self-tests and exit")
    parser.add_argument("--print-example", action="store_true", help="print the valid example snapshot as JSON and exit")
    parser.add_argument("--schema", default=DEFAULT_SCHEMA_PATH, help="path to the schema JSON (default: sibling file)")
    args = parser.parse_args(argv)

    try:
        schema = load_schema(args.schema)
    except (OSError, ValueError) as exc:
        sys.stderr.write("error: cannot load schema %s: %s\n" % (os.path.basename(args.schema), exc))
        return 2

    if args.print_example:
        print(json.dumps(VALID_EXAMPLE, indent=2))
        return 0
    if args.selftest:
        return run_selftest(schema, args.schema)
    if not args.files:
        parser.print_usage(sys.stderr)
        sys.stderr.write("error: provide at least one snapshot file, --selftest or --print-example\n")
        return 2

    exit_code = 0
    for path in args.files:
        label = os.path.basename(path)
        try:
            with open(path, "r", encoding="utf-8") as fh:
                doc = load_json_text(fh.read())
        except OSError as exc:
            print("INVALID %s (cannot read: %s)" % (label, exc.strerror or "I/O error"))
            exit_code = 1
            continue
        except ValueError as exc:
            print("INVALID %s (not strict JSON: %s)" % (label, exc))
            exit_code = 1
            continue
        try:
            errs = validate_document(doc, schema)
        except UnsupportedKeyword as exc:
            sys.stderr.write("error: %s\n" % exc)
            return 2
        if errs:
            exit_code = 1
            print("INVALID %s (%d error(s))" % (label, len(errs)))
            for e in errs:
                print("  - " + e)
        else:
            print("VALID %s" % label)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
