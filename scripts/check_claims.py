#!/usr/bin/env python3
# Mechanical claim, Lean-count, receipt and sanitisation gate.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
# Patent, trademark (Riemann-World) and trade-secret rights reserved.
"""Fail loudly if a published number, tier, receipt or sanitisation rule drifts."""
from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VALID_TIERS = {"formally-proved", "hardware-benchmarked", "visually-verified", "candidate"}
SKIP_DIRS = {".lake", ".git", "__pycache__", ".venv", "node_modules"}

# Built from fragments so this file does not trip its own scan.
FORBIDDEN_PATTERNS = [
    re.compile("/" + "Users/[A-Za-z0-9._-]+"),
    re.compile("/" + "Volumes/[^\\s\"']+"),
    re.compile("127" + "\\.0\\.0\\.1:(?:8080|8188|8190|8191)"),
    re.compile("AIza" + "[0-9A-Za-z_-]{35}"),
    re.compile("hf_" + "[A-Za-z0-9]{20,}"),
]
FORBIDDEN_LEAN = re.compile(r"\b(sorry|axiom|native_decide|partial|unsafe)\b")
DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma)\s+([A-Za-z0-9_']+)",
    re.M,
)
TEXT_EXT = {".md", ".tex", ".bib", ".py", ".sh", ".lean", ".html", ".cff", ".json", ".yml", ".yaml"}
SPDX = re.compile(r"SPDX-License-Identifier:\s*(Apache-2\.0|MIT)\b")


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", src)


def sha256_path(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_lean_layers(errors: list[str]) -> tuple[int, int]:
    thm = lem = 0
    for layer in ("sample", "sample-mathlib"):
        layer_dir = ROOT / layer
        if not layer_dir.is_dir():
            errors.append(f"missing Lean directory: {layer}")
            continue
        for lf in sorted(layer_dir.rglob("*.lean")):
            if ".lake" in lf.parts:
                continue
            clean = strip_lean_comments(lf.read_text(encoding="utf-8"))
            for m in FORBIDDEN_LEAN.finditer(clean):
                errors.append(f"forbidden Lean token '{m.group(1)}' in {lf.relative_to(ROOT)}")
            if layer == "sample-mathlib":
                for m in DECL.finditer(clean):
                    if m.group(1) == "theorem":
                        thm += 1
                    else:
                        lem += 1
    if (thm, lem) != (207, 88):
        errors.append(f"Mathlib declaration count is {thm}+{lem}, expected 207+88")
    return thm, lem


def check_sha256sums(errors: list[str]) -> tuple[int, int]:
    """Private receipts are published as digests only; absence is expected."""
    sums = ROOT / "SHA256SUMS"
    if not sums.is_file():
        errors.append("missing SHA256SUMS")
        return 0, 0
    present = absent = 0
    for raw in sums.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split(None, 1)
        if len(parts) != 2:
            errors.append(f"malformed SHA256SUMS line: {line}")
            continue
        expected, rel = parts[0], parts[1].lstrip("*")
        target = ROOT / rel
        if not target.is_file():
            if rel.startswith("PRIVATE-"):
                absent += 1
                continue
            errors.append(f"SHA256SUMS target missing and not private: {rel}")
        elif sha256_path(target) != expected:
            errors.append(f"SHA256 mismatch for {rel}")
        else:
            present += 1
    return present, absent


def check_sanitisation(errors: list[str]) -> int:
    """Scan every text file for leaked paths, hosts, ports and key shapes."""
    scanned = 0
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fname in sorted(filenames):
            p = Path(dirpath) / fname
            if p.suffix not in TEXT_EXT:
                continue
            rel = p.relative_to(ROOT).as_posix()
            text = p.read_text(encoding="utf-8", errors="replace")
            scanned += 1
            for pat in FORBIDDEN_PATTERNS:
                m = pat.search(text)
                if m:
                    errors.append(f"sanitisation violation in {rel}: '{m.group(0)}'")
            if p.suffix in {".py", ".sh", ".lean"}:
                head = "\n".join(text.splitlines()[:12])
                if SPDX.search(head):
                    errors.append(f"permissive SPDX header on author code: {rel}")
    return scanned


def check_no_bytecode(errors: list[str]) -> int:
    """A .pyc embeds the absolute source path; it must never be shipped."""
    found = 0
    for dirpath, dirnames, filenames in os.walk(ROOT):
        dirnames[:] = sorted(d for d in dirnames if d not in {".lake", ".git"})
        for fname in filenames:
            if fname.endswith(".pyc"):
                found += 1
                errors.append(f"bytecode cache present: {Path(dirpath, fname).relative_to(ROOT)}")
    return found


def check_git_excludes_lake(errors: list[str]) -> None:
    if not (ROOT / ".git").exists():
        return
    res = subprocess.run(["git", "-C", str(ROOT), "ls-files"], capture_output=True, text=True, check=False)
    for line in res.stdout.splitlines():
        if ".lake/" in line:
            errors.append(f"tracked .lake artifact: {line}")


def check_registry(errors: list[str]) -> int:
    reg_path = ROOT / "verifier" / "claims_registry.json"
    if not reg_path.is_file():
        errors.append("missing verifier/claims_registry.json")
        return 0
    claims = json.loads(reg_path.read_text(encoding="utf-8")).get("claims", [])
    for c in claims:
        cid = c.get("id", "<unnamed>")
        tier = c.get("tier")
        if tier not in VALID_TIERS:
            errors.append(f"claim {cid}: invalid tier '{tier}'")
        if not c.get("scope_boundary"):
            errors.append(f"claim {cid}: missing scope_boundary")
        if tier in {"hardware-benchmarked", "visually-verified"} and not c.get("receipt_sha256_prefix"):
            errors.append(f"claim {cid}: tier '{tier}' requires receipt_sha256_prefix")
        for doc_rel in c.get("must_appear_in", []):
            doc = ROOT / doc_rel
            if not doc.is_file():
                errors.append(f"claim {cid}: missing document {doc_rel}")
                continue
            if str(c["literal"]) not in doc.read_text(encoding="utf-8"):
                errors.append(f"claim {cid}: literal '{c['literal']}' not found in {doc_rel}")
    return len(claims)


def main() -> int:
    errors: list[str] = []
    check_git_excludes_lake(errors)
    thm, lem = check_lean_layers(errors)
    present, absent = check_sha256sums(errors)
    scanned = check_sanitisation(errors)
    check_no_bytecode(errors)
    n_claims = check_registry(errors)
    if errors:
        print("CLAIM GATE FAILED:", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1
    print(
        "CLAIM GATE OK: %d theorems + %d lemmas = %d declarations; "
        "%d receipts present, %d private and intentionally absent; "
        "%d text files scanned; %d registered claims verified."
        % (thm, lem, thm + lem, present, absent, scanned, n_claims)
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
