# Public-versus-Private Partition — Riemann-World™

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033`
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Date:** 2026-12-24

> This repository publishes **proof**, not **product**. The mathematics, the machine-checked slice, the benchmark summaries and the cryptographic digests are public. The production engine, its calibration heuristics, its kernel fusion, its compiler sharding rules, its checkpoints and its datasets stay private and are represented here only by timestamped hashes.

---

## 1. The two-tier principle

| Tier | Contents | How it is protected |
| :-- | :-- | :-- |
| **Public proof** | Equations, the Lean 4 slice, the verifier slice, benchmark summaries with scope notes, the evidence matrix, the failure showcase, licences and metadata. | CC BY 4.0 for prose; Evaluation & Non-Commercial Academic Attribution Licence for code. |
| **Notarised-only** | SHA-256 digests of private receipts and aggregate source-tree digests, plus commit provenance. | Hashes are published; the files are not. A digest proves existence and integrity at a time, not content. |
| **Private core** | Production `riemann_world` Phases 1–15 tree, the native Sculta compiler, ComfyUI and video orchestrators, trained checkpoints, studio applications, proprietary datasets. | Never published. The academic package grants no licence to it; commercial licensing documents are held outside the package and are not part of it. |

## 2. What is here and what is not

| In this repository | Deliberately not in this repository |
| :-- | :-- |
| `paper/THESIS-OUTLINE.md` — seven-chapter outline with equations, table and figure specs | The production source tree (`PRIVATE-CORE`, `PRIVATE-PHASES13-15`) |
| `sample/RiemannWorldProofs.lean`, `sample/check.sh` — core Lean 4.36.0 proof slice | The native Sculta B-Rep compiler and its sharding heuristics |
| `verifier/` — stdlib re-implementation of the published equations | ComfyUI and video-DiT production orchestrators |
| `EVIDENCE-TO-CLAIM-MATRIX.md`, `FAILURE-SHOWCASE.md` | Trained model checkpoints and studio applications |
| `SHA256SUMS` — 29 receipt digests; tree digests in the matrix | Proprietary datasets and any real-individual data |
| `PUBLIC-VS-PRIVATE-PARTITION.md` (this file) | Calibration registries, targetless self-calibration pipelines |
| Licences, `.zenodo.json`, `CITATION.cff`, `docs/`, `scripts/` | Internal hostnames, ports, SSH aliases, NAS mounts, API keys |

The patent draft, filing runbook, IP strategy and commercial licensing documents are held outside the academic package and are not part of it.

## 3. Pillar-by-pillar boundary

| Pillar | Public (this repository) | Notarised only | Private (withheld) |
| :-- | :-- | :-- | :-- |
| **1. Multi-chart geodetic atlas** | The contraction formula and its explicit inverse; the Jacobian derivation; the Lean slice (`F-01`..`F-03`); the planetary precision and corridor summaries (`M-01`..`M-10`) | Receipt digests; source-tree digests | The production multi-chart handoff router; territory spatial indexers; tuned CUDA/MPS mixed-precision dispatch kernels; the dtype-routing thresholds |
| **2. Riemannian 4DGS** | Log-Cholesky parameterisation; affine-invariant geodesic evolution; congruence pushforward; Gram-form closure (`F-04`); permanence and orthogonality summaries (`M-10`, `M-16`, `M-17`) | Receipt digests | The production 4DGS module; fisheye and LiDAR ingestors; targetless self-calibration pipelines; SH3 optimisation hyperparameters (and the relighting module itself, which was not found — `U-15`) |
| **3. Product-manifold LRFM** | The product manifold and flow objective; the structure of the zeta/log-prime encoding; the Cayley step and its norm-conservation core (`F-05`, `F-06`); aliasing and drift summaries (`M-11`..`M-14`) | Receipt digests | The training loop; port-Hamiltonian action weights; the `DirectionalPullbackRegularizer` schedule; sliding-window rollout kernels; **the encoding's channel-to-frequency assignment and interleaving, and the Selberg bridge weights (the frequency table itself is public mathematics and is not withheld)** |
| **4. Lorentz scene graph and Sculta™** | The five-level hierarchy; the hyperboloid lift and invariant; the planarity weight; the fixed-anchor depth encoding; stage and completion summaries (`M-19`, `M-24`..`M-26`) | Receipt digests | The production reverse-CAD compiler; **the under-128-statement sharding rule** (`U-13`); the native compiler; the `jvp`-safe analytical CSG overlay code; entailment-cone aperture function and margin schedule |
| **5. Scale-lock, frustums, projective order** | The Sim(3) ambiguity; Huber IRLS and the Dirichlet harmonic scale-lock; the metric AOV and stereo path (`M-18`..`M-23`, `M-29`..`M-31`); the projective identities as equations | Receipt digests | Production orchestrators; clean-plate linear unmixing parameters and GPU matting pipelines; the biomechanical solver; the exact ROI Savitzky-Golay solver; **all Pillar-5 items with no located receipt (`U-01`..`U-10`)** |

## 4. Why the withheld items are withheld

The line is drawn where publication would hand a competitor the implementation rather than the idea:

1. **Calibration heuristics and thresholds.** Publishing the exact dtype-routing thresholds or the self-calibration acceptance criteria converts a working system into a checklist.
2. **Kernel fusion and dispatch.** The mechanism is public; the fused kernels are the engineering that makes it fast.
3. **Compiler sharding rules.** The under-128-statement rule is the difference between a working B-Rep compiler and a research sketch.
4. **Unmixing and matting parameters.** These are the parameters a clean-room reimplementation would need most.
5. **Schedules and weights.** Loss schedules, cone margins and regulariser weights are tuning that took measurement to find.
6. **Checkpoints and datasets.** Never publishable; also never necessary for verification.

Each withheld item is represented publicly by a digest, so its existence and integrity at a point in time can be checked without disclosing it.

## 5. Provenance and integrity

| Item | Value |
| :-- | :-- |
| `PRIVATE-CORE` commit | `ee9b7b983785dc318cc68ac2a3fb2bab5ca5218b` (2026-12-15 19:42 +0800) |
| Uncommitted modifications | 44 files at authoring time |
| `PRIVATE-PHASES13-15` | not a git checkout; a patch-based candidate checked against a clean archive of `ee9b7b9` |
| `PRIVATE-CORE` tree digest | 88 `.py` files, 4,483,886 bytes, `73d0e028107ca377427d567336607c1278af7a9c6e0f3e53444643fa3c82fc5a` |
| `PRIVATE-PHASES13-15` tree digest | 116 `.py` files, 3,536,600 bytes, `5ea8fcbaef77b0df6cd5b7972167a64238589dcbef34425eb12dd5f33e221c56` |
| Receipt digests | 28 entries in `SHA256SUMS` |

**Suite currency.** The 290-test receipt is historical. The current candidate tree was re-run on 2026-12-24: 563 collected, all passed, receipt hashed into `SHA256SUMS` (`T-07`). Re-run if the candidate changes. See `FAILURE-SHOWCASE.md` §16.

**Deployment note.** The private candidate is separate from the production service; the production Mac service still runs the Phase 12 configuration. Nothing in this repository describes a deployed production system.

## 6. Rules for future additions

Any file added to this repository must pass all of the following before it is committed:

1. **Sanitisation.** No absolute local paths, hostnames, ports, SSH aliases, NAS mounts, API keys, private dataset or model identifiers, or real individuals. Synthetic identifiers only (`Actor A–G`, `S01–S07`).
2. **Tiering.** Every claim carries a tier, and every `hardware-benchmarked` claim names a receipt whose SHA-256 is in `SHA256SUMS`.
3. **Scope notes.** A number is never published without the scope note that makes it honest.
4. **No forbidden licences.** Never Apache-2.0, never MIT.
5. **No invented modules.** A file or package is named publicly only if it exists in the private tree at authoring time.
6. **Receipt currency.** A receipt that no longer matches the tree is demoted, not deleted.

---

*Prepared as technical and strategic documentation for review by a registered patent agent or attorney. Not legal advice.*
