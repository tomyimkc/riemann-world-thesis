# Pre-registered experiments — Riemann-World™

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033`
**Directory:** `preregistration/` · **Status of every manifest:** `pre-registered-not-run`

> These manifests exist because twelve claims in the architecture description have **no receipt**. Each file freezes the protocol, the metrics and the falsification criteria *before* any measurement, so that a later number cannot be retrofitted to a threshold. None of them has been run: every corresponding row in `EVIDENCE-TO-CLAIM-MATRIX.md` stays `candidate` until a receipt exists.

---

## The twelve manifests

| ID | Claim | Manifest |
| :-- | :-- | :-- |
| `U-01` | Projective validator `INV-1..6` under 4 ms | `U-01.yaml` |
| `U-02` | 0.395/255 clean-plate parity for multi-actor isolation | `U-02.yaml` |
| `U-03` | Measured off-axis frustum equivalence | `U-03.yaml` |
| `U-04` | World-pinned stance slip at or below 0.80 mm | `U-04.yaml` |
| `U-05` | 96 Hz social-force plus control-barrier-function avoidance | `U-05.yaml` |
| `U-06` | G2 clothoids and C3 quintic minimum-jerk kinematics | `U-06.yaml` |
| `U-07` | 1,224.6 mm unpinned monocular drift comparator | `U-07.yaml` |
| `U-08` | 2D-to-3DGS colonnade collapse | `U-08.yaml` |
| `U-09` | EXP-02 and EXP-03 falsification reports | `U-09.yaml` |
| `U-10` | Sim(3) A/B | `U-10.yaml` |
| `U-11` | 4K multi-actor video | `U-11.yaml` |
| `U-12` | Thin-wall (0.40 m) and arched-portal collision fidelity | `U-12.yaml` |

## Rules that apply to every manifest

1. **Freeze before measuring.** Hardware SKU, OS build, accelerator backend, private-core commit, dependency versions, PRNG seeds and every threshold are fixed in the manifest *before* the run. A manifest is committed to version control before any data is collected.
2. **No post-hoc thresholds.** Changing a threshold after seeing data invalidates the manifest; the change must be recorded as a deviation, with the original manifest retained.
3. **No aggregation across partial runs.** A run that fails or is interrupted is reported, not dropped.
4. **Synchronise before timing.** Any latency figure requires an explicit device synchronisation after each measured iteration. Unsynchronised timings measure queueing, not compute.
5. **Report tail statistics, not just means.** Where a claim is about a bound (latency, slip, clearance), report p95 and p99 or the maximum, never the mean alone.
6. **Hold out what you fit on.** Where a method is fitted on anchors or boundaries, evaluate on spatially contiguous held-out regions that were excluded from the fit. Two of these manifests exist specifically because an earlier comparison was tautological.

## How a manifest becomes a receipt

1. Run the protocol exactly as written, or record a deviation.
2. Save the raw log and the artifact manifest.
3. Compute SHA-256 of both and add them to `SHA256SUMS` under the private logical root.
4. Add a row to `EVIDENCE-TO-CLAIM-MATRIX.md` §4 with the value, the receipt key and the scope note.
5. Only then may the tier move from `candidate` to `hardware-benchmarked`.

If the run falsifies the claim, that is a result: record it in `FAILURE-SHOWCASE.md` and leave the claim unasserted.

## Placeholders

Fields marked `TO BE PINNED BY AUTHOR` or `TO BE SET BY AUTHOR` must be filled before the manifest is committed for a run. They are deliberately empty: inventing a hardware SKU or a tolerance would defeat the purpose of pre-registration.

---

*Prepared as technical and strategic documentation. Not legal advice.*
