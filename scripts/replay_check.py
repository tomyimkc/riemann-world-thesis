#!/usr/bin/env python3
# Optional deep check: replay both Lean proof layers through leanchecker.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
"""Independent kernel replay of both proof layers.

This is deliberately NOT part of check.sh, verify-fast, verify-full or CI: the
Mathlib replay re-checks every transitive Mathlib import and takes about 24
minutes on the authoring machine. The core-only layer replays in seconds.

Usage:  python3 scripts/replay_check.py [--core-only]
"""
from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ELAN = Path.home() / ".elan" / "bin" / "elan"
LAKE = Path.home() / ".elan" / "bin" / "lake"
TOOLCHAIN = "leanprover/lean4:v4.36.0"


def run(cmd, cwd=None, env=None):
    start = time.time()
    proc = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return proc.returncode, (proc.stdout or "") + (proc.stderr or ""), time.time() - start


def elan(*args):
    return [str(ELAN), "run", TOOLCHAIN, *args]


def main() -> int:
    if not ELAN.exists():
        print("ERROR: elan not found at %s" % ELAN, file=sys.stderr)
        return 3

    with tempfile.TemporaryDirectory(prefix="riemann-replay-") as tmp:
        olean = Path(tmp) / "RiemannWorldProofs.olean"
        code, out, secs = run(elan("lean", "-o", str(olean), "RiemannWorldProofs.lean"), cwd=ROOT / "sample")
        if code != 0:
            print("core build FAILED (%.1fs)\n%s" % (secs, out), file=sys.stderr)
            return 1
        env = dict(os.environ, LEAN_PATH=tmp)
        code, out, secs = run(elan("leanchecker", "--fresh", "RiemannWorldProofs"), cwd=ROOT / "sample", env=env)
        if code != 0:
            print("core-only replay FAILED (%.1fs)\n%s" % (secs, out), file=sys.stderr)
            return 1
        print("core-only layer: replay OK (%.1fs)" % secs)

    if "--core-only" in sys.argv:
        print("Mathlib layer skipped (--core-only)")
        return 0

    code, out, secs = run([str(LAKE), "env", "leanchecker", "--fresh", "RiemannWorldMathlib"],
                          cwd=ROOT / "sample-mathlib")
    if code != 0:
        print("Mathlib replay FAILED (%.1fs)\n%s" % (secs, out), file=sys.stderr)
        return 1
    print("Mathlib layer: replay OK (%.1fs)" % secs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
