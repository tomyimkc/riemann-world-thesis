#!/usr/bin/env python3
"""Verify a SHA256SUMS manifest against files on disk (standard library only).

Behaviour
---------
* Each manifest line is ``<64-hex-sha256>  <path>`` (two spaces, or a tab, or a
  leading ``*`` before the path as produced by some sha256 tools). Blank lines
  and lines starting with ``#`` are ignored.
* If the file exists, its SHA-256 is recomputed and compared with the manifest.
* If the file is absent, it is reported as
      PRIVATE (not present in the public repo)
  and this is NOT an error: files hashed from the private trees are
  intentionally not published in this repository.
* Exit status:
      0  every present file matched its recorded hash (absent files are expected)
      1  at least one present file mismatched, was unreadable, or a manifest
         line was malformed
      2  usage error, or the manifest is missing / empty / unreadable

Usage
-----
    python3 scripts/verify_artifacts.py [SHA256SUMS] [--root DIR]

Relative paths in the manifest are resolved against --root when given, or
against the directory containing the manifest otherwise.
"""

import argparse
import hashlib
import os
import re
import sys

ABSENT_LABEL = "PRIVATE (not present in the public repo)"
CHUNK_SIZE = 1024 * 1024
LINE_RE = re.compile(r"^([0-9a-fA-F]{64})[ \t]+\*?(.*)$")


def sha256_file(path):
    """Return the lowercase hex SHA-256 digest of a file, read in chunks."""
    digest = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(CHUNK_SIZE)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def parse_manifest(manifest_path):
    """Return (entries, malformed); entries are (lineno, digest, rel_path)."""
    entries = []
    malformed = []
    with open(manifest_path, "r", encoding="utf-8", errors="replace") as fh:
        for lineno, raw in enumerate(fh, start=1):
            line = raw.rstrip("\r\n")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            match = LINE_RE.match(line)
            if not match:
                malformed.append((lineno, line))
                continue
            digest = match.group(1).lower()
            rel = match.group(2).rstrip()
            if not rel:
                malformed.append((lineno, line))
                continue
            entries.append((lineno, digest, rel))
    return entries, malformed


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Verify SHA256SUMS entries; report absent files as PRIVATE instead of failing."
    )
    parser.add_argument(
        "manifest",
        nargs="?",
        default="SHA256SUMS",
        help="path to SHA256SUMS (default: ./SHA256SUMS)",
    )
    parser.add_argument(
        "--root",
        default=None,
        help="directory for relative manifest paths (default: the manifest's own directory)",
    )
    args = parser.parse_args(argv)

    manifest_path = args.manifest
    if not os.path.isfile(manifest_path):
        print("ERROR: manifest not found: %s" % manifest_path, file=sys.stderr)
        return 2
    try:
        entries, malformed = parse_manifest(manifest_path)
    except OSError as exc:
        print("ERROR: cannot read manifest %s: %s" % (manifest_path, exc), file=sys.stderr)
        return 2
    if not entries:
        print("ERROR: manifest has no hash entries: %s" % manifest_path, file=sys.stderr)
        return 2

    if args.root is not None:
        root = args.root
    else:
        root = os.path.dirname(os.path.abspath(manifest_path))

    matched = 0
    absent = 0
    mismatched = 0
    unreadable = 0

    print("Verifying %d entr%s from %s" % (len(entries), "y" if len(entries) == 1 else "ies", manifest_path))
    for _lineno, expected, rel in entries:
        target = rel if os.path.isabs(rel) else os.path.join(root, rel)
        if not os.path.exists(target):
            print("%s  %s" % (ABSENT_LABEL, rel))
            absent += 1
            continue
        if not os.path.isfile(target):
            print("ERROR (not a regular file)  %s" % rel)
            unreadable += 1
            continue
        try:
            actual = sha256_file(target)
        except OSError as exc:
            print("ERROR (unreadable: %s)  %s" % (exc, rel))
            unreadable += 1
            continue
        if actual == expected:
            print("OK  %s" % rel)
            matched += 1
        else:
            print("MISMATCH  %s" % rel)
            print("  expected: %s" % expected)
            print("  actual:   %s" % actual)
            mismatched += 1

    print("")
    if malformed:
        print("Malformed manifest lines: %d" % len(malformed))
        for lineno, line in malformed:
            print("  line %d: %r" % (lineno, line))
    print(
        "Summary: %d listed | %d matched | %d mismatched | %d absent (PRIVATE) | %d unreadable | %d malformed"
        % (len(entries), matched, mismatched, absent, unreadable, len(malformed))
    )

    if mismatched or unreadable or malformed:
        print("RESULT: FAIL")
        return 1
    print("RESULT: PASS — every present file matches; absent files are private and expected.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
