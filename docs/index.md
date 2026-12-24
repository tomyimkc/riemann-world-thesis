---
layout: default
title: "Riemann-World™ — Thesis and Verification Repository"
permalink: /
---

# Riemann-World™ — Public Verification Repository

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID [0009-0005-9520-0033](https://orcid.org/0009-0005-9520-0033) · Independent Researcher, Hong Kong
**Version:** 1.0.0 · **Release date:** 2026-12-24
**DOI:** `10.5281/zenodo.25604108` (version DOI for `v1.0.0`; concept DOI `10.5281/zenodo.25603599`)

This site accompanies the **Riemann-World™** monograph: a formally verified geometric substrate and runtime projective consistency gate for 3D-cached world models and geospatial digital twins. It is not a foundational generative world model — photorealistic appearance comes from external pretrained models, and this work supplies the coordinates, the collision solids, the provenance discipline and the runtime gate that keep such a loop metric. It is the public, independently checkable slice of the work. The private production engine is not published; only SHA-256 digests are published in `SHA256SUMS`.

## Repository map

| Document | Link |
| :-- | :-- |
| Monograph and thesis outline | [paper/THESIS-OUTLINE.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/paper/THESIS-OUTLINE.md) |
| Evidence-to-claim matrix | [EVIDENCE-TO-CLAIM-MATRIX.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/EVIDENCE-TO-CLAIM-MATRIX.md) |
| Failure showcase | [FAILURE-SHOWCASE.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/FAILURE-SHOWCASE.md) |
| Public-vs-private partition | [PUBLIC-VS-PRIVATE-PARTITION.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/PUBLIC-VS-PRIVATE-PARTITION.md) |
| Licence — monograph, reports, docs (CC BY 4.0) | [LICENSE-THESIS.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/LICENSE-THESIS.md) |
| Licence — verification sample (non-commercial academic) | [LICENSE-VERIFICATION-SAMPLE.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/LICENSE-VERIFICATION-SAMPLE.md) |
| IP collateral (patent draft, filing runbook, IP strategy, commercial licensing) | Held outside the academic package; not part of this repository |
| Leiden Declaration alignment | [Leiden alignment]({{ site.baseurl }}{% link LEIDEN-ALIGNMENT.md %}) |
| Tool and computational resource disclosure | [Tool disclosure]({{ site.baseurl }}{% link TOOL-DISCLOSURE.md %}) |
| Lean 4 proof slice | [sample/RiemannWorldProofs.lean](https://github.com/tomyimkc/riemann-world-thesis/blob/main/sample/RiemannWorldProofs.lean) · [sample/check.sh](https://github.com/tomyimkc/riemann-world-thesis/blob/main/sample/check.sh) · [TOOLCHAIN.md](https://github.com/tomyimkc/riemann-world-thesis/blob/main/TOOLCHAIN.md) |
| Verifier and helper scripts | [verifier/](https://github.com/tomyimkc/riemann-world-thesis/tree/main/verifier) · [scripts/verify_artifacts.py](https://github.com/tomyimkc/riemann-world-thesis/blob/main/scripts/verify_artifacts.py) · [scripts/notarize_hashes.sh](https://github.com/tomyimkc/riemann-world-thesis/blob/main/scripts/notarize_hashes.sh) |
| SHA-256 digests of private receipts | [SHA256SUMS](https://github.com/tomyimkc/riemann-world-thesis/blob/main/SHA256SUMS) |

## One-command proof check

From the repository root:

```sh
sh sample/check.sh
```

The script kernel-checks the public Lean 4 proof slice with the toolchain described in `TOOLCHAIN.md` (Lean 4.36.0 via elan). The script and its printed output are the receipt; no proof check result is asserted on this page.

## Verify the public hashes

```sh
python3 scripts/verify_artifacts.py SHA256SUMS
```

Entries listed in `SHA256SUMS` that are not present in the public repository are reported as `PRIVATE (not present in the public repo)` rather than treated as failures. A present file whose SHA-256 does not match causes a non-zero exit.

## What is here / what is not here

| Here (public) | Not here (private) |
| :-- | :-- |
| Monograph and thesis materials, evidence matrix, failure showcase, public-vs-private partition, documentation | Private production engine: `PRIVATE-CORE/…` (Phases 1–12) and `PRIVATE-PHASES13-15/…` (candidate) |
| Lean 4 proof slice (`sample/`) and its check script | Private source files, model weights, training data and calibration data |
| Read-only verifier scripts (`verifier/`, `scripts/`) and `SHA256SUMS` digests | Calibration procedures, routing heuristics and other withheld trade secrets |

## Claims and evidence tiers

Every technical claim in the evidence matrix is tagged with the tier its receipt supports — `formally-proved`, `hardware-benchmarked`, `visually-verified` or `candidate` — and is paired with explicit non-claims in the monograph. Negative and falsified results are recorded in `FAILURE-SHOWCASE.md`.

## Recommended citation

```text
Yim, Kin Cheong (嚴健鏘) (ORCID: 0009-0005-9520-0033). (2026). Riemann-World™: A Formally Verified Geometric Substrate and Runtime Consistency Gate for 3D-Cached World Models (Version 1.0.0) [Monograph]. Zenodo. https://doi.org/10.5281/zenodo.25604108
```

`10.5281/zenodo.25604108` is the version DOI for Zenodo release `v1.0.0`; the concept DOI is `10.5281/zenodo.25603599`. Citation metadata is in [CITATION.cff](https://github.com/tomyimkc/riemann-world-thesis/blob/main/CITATION.cff) and [.zenodo.json](https://github.com/tomyimkc/riemann-world-thesis/blob/main/.zenodo.json).

## Licences at a glance

| Material | Licence | File |
| :-- | :-- | :-- |
| Monograph, reports, documentation | CC BY 4.0 — attribution required; commercial reuse and derivatives permitted; no endorsement implied; **no patent licence**; trademark rights reserved | `LICENSE-THESIS.md` |
| Verification sample (Lean proofs and verifier scripts) | Evaluation & Non-Commercial Academic Attribution License — non-commercial only, mandatory citation of author + DOI + ORCID, no redistribution of modified versions, no reverse engineering, no use to train competing models | `LICENSE-VERIFICATION-SAMPLE.md` |
| Marks Riemann-World™, Sculta™, LRFM World Twin™ | Not licensed by CC BY 4.0; reserved by the author | — |
| Patent rights | CC BY 4.0 grants no patent licence; all patent rights are reserved | `LICENSE-THESIS.md` |

The patent draft, filing runbook, IP strategy and commercial licensing documents are held outside the academic package and are not part of this repository.

---

**Not legal advice.** Nothing on this site or in this repository is legal advice; the legal, licensing and policy files are technical and strategic preparation for review by a registered patent agent or attorney. No file in this repository grants a licence to the private engine.
