# Third-party notices — Riemann-World™

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033`

This repository depends on, but does not redistribute, the following third-party software. No copyleft dependency is used anywhere in the public package.

## Lean 4 core

- **Project:** Lean 4, `leanprover/lean4:v4.36.0`
- **Licence:** Apache License 2.0
- **Use:** the toolchain that compiles every proof in `sample/` and `sample-mathlib/`.
- **Redistribution:** none. The toolchain is installed by the reviewer through `elan`.

## Mathlib4

- **Project:** Mathlib4, tag `v4.36.0` (commit `fc4f59e5`)
- **Licence:** Apache License 2.0
- **Use:** imported by the modules in `sample-mathlib/`.
- **Redistribution:** none. Mathlib is fetched by the reviewer with `lake update && lake exe cache get`; the dependency cache under `sample-mathlib/.lake/` is git-ignored and must never be committed or archived.
- **Notice:** Copyright (c) the Mathlib contributors. Licensed under the Apache License, Version 2.0; you may obtain a copy at `https://www.apache.org/licenses/LICENSE-2.0`.

## Python standard library

The scripts in `verifier/` and `scripts/` import only the Python standard library. No third-party Python package is required or used.

## What is not used

No GPL, AGPL or other copyleft component appears in this repository. The private production engine, its model checkpoints, its datasets and its native compiler are not part of this package and are not referenced by any file in it.

---

*Prepared as technical and strategic documentation. Not legal advice.*
