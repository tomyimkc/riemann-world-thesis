#!/usr/bin/env python3
# Zero-leak SHA-256 Merkle timestamp over the private trees.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
"""Emit a public digest over private trees: no filenames, no paths, no code.

Run it at the release tag, on a clean tree. Directory roots are supplied on the
command line; nothing about them is written into this file or into the receipt.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path

SKIP_DIRS = {".git", ".lake", ".venv", "__pycache__", ".pytest_cache", ".mypy_cache", "node_modules"}
SKIP_NAMES = {".DS_Store"}


def sha256_file(path: Path) -> bytes:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1024 * 1024), b""):
            h.update(chunk)
    return h.digest()


def collect_leaf_hashes(label: str, root: Path) -> list[bytes]:
    if not root.is_dir():
        raise SystemExit(f"ERROR: directory for {label} does not exist or is not mounted.")
    entries: list[tuple[str, bytes]] = []
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        rel_dir = Path(dirpath).relative_to(root)
        for fname in sorted(filenames):
            if fname in SKIP_NAMES:
                continue
            fpath = Path(dirpath) / fname
            if fpath.is_symlink() or not fpath.is_file():
                continue
            logical = f"{label}/{(rel_dir / fname).as_posix()}" if str(rel_dir) != "." else f"{label}/{fname}"
            leaf = hashlib.sha256(b"\x00" + logical.encode("utf-8") + b"\x00" + sha256_file(fpath)).digest()
            entries.append((logical, leaf))
    entries.sort(key=lambda item: item[0])
    return [leaf for _, leaf in entries]


def merkle_root(leaves: list[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = list(leaves)
    while len(level) > 1:
        nxt: list[bytes] = []
        for i in range(0, len(level), 2):
            if i + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest())
            else:
                nxt.append(level[i])
        level = nxt
    return level[0].hex()


def main() -> int:
    ap = argparse.ArgumentParser(description="Emit a public zero-leak Merkle digest over private trees.")
    ap.add_argument("--phases-dir", required=True, help="local directory mapped to PRIVATE-PHASES13-15")
    ap.add_argument("--core-dir", required=True, help="local directory mapped to PRIVATE-CORE")
    ap.add_argument("--tag", default="v1.0.0")
    ap.add_argument("--out", default="verifier/private_core_merkle_receipt.json")
    ap.add_argument("--disclose-file-count", action="store_true",
                    help="include the total number of committed files (off by default)")
    args = ap.parse_args()

    leaves = collect_leaf_hashes("PRIVATE-PHASES13-15", Path(args.phases_dir))
    leaves.extend(collect_leaf_hashes("PRIVATE-CORE", Path(args.core_dir)))
    root_hex = merkle_root(leaves)

    receipt = {
        "schema": "riemann-world.private-merkle-timestamp.v1",
        "release_tag": args.tag,
        "logical_roots": ["PRIVATE-PHASES13-15", "PRIVATE-CORE"],
        "hash_algorithm": "SHA-256, RFC-6962 domain-separated binary Merkle tree",
        "merkle_root_sha256": root_hex,
        "generated_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "disclosure_boundary": "Digest only: no filenames, paths, sizes, weights or source code.",
    }
    if args.disclose_file_count:
        receipt["total_committed_files"] = len(leaves)
    out_path = Path(args.out)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"MERKLE_ROOT_SHA256={root_hex} -> {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
