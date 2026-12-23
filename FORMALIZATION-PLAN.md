# Matrix power means and midpoint maximum principles

Audit baseline `11b68d6ca71d16a81c6add0403088b16defe2a17`. Lean toolchain `v4.19.0`.

| Paper | Lean coverage | Reviews |
| --- | --- | --- |
| Nonclosed three-point hulls under matrix power means | PASS. All three numbered results check. The fixed triple, smooth affine trace including coincident endpoints, cone transport across charts, finite descent, and hyperbolic area of the lower graph are covered. | Astra passed the proof and rechecked the repaired draft. Neon made two prose edits in Antigravity. |
| Midpoint maximum principles and projective flatness | PASS. All five numbered results check. The atlas proof gives the exact maximum inequality and coefficient four. The Riemannian form derives the Levi-Civita connection, uses the original ambient minimizing chords, identifies every stage and the hull closure, and gives one constant sectional curvature. | Astra passed the proof and rechecked the two completed formal assemblies. Neon passed the full manuscript and the revised verification appendix in Antigravity. |

## Reproduce the checks

Run from `lean/`.

```sh
lake build MatrixPowerMeanAlignment MatrixPowerMeanSmoothTrace AtlasChordCones MatrixPowerMeanHyperbolicArea AffineMidpointPaper RiemannianMidpointPaper
```

The registered proof build and a fresh repository-wide `lake build` both passed locally using the nine dependency revisions in the Lean manifest. Across the 23 indexed declarations for these two papers, Lean reports only `propext`, `Classical.choice` and `Quot.sound`. See the [theorem index](THEOREM-LEAN-INDEX.md) for declaration links.

Both manuscripts link to the theorem index at proof commit `0c9acecdbc12c0e579c0ba703c2d5b98a3bfed57`.

## Reviewed artifacts

| File | SHA-256 |
| --- | --- |
| [Matrix TeX](preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.tex) | `84ed586c4ae78c5b8a31ebc11b0ceb481cb6a915a7ff7f7570164d2e77aa3a3e` |
| [Matrix PDF](preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.pdf) | `d0bdbb493fc2d9b050bab7bd5f9d4dae5840156d07326df60a8b87bc41d66945` |
| [Midpoint TeX](preprints/midpoint-maximum-principle/midpoint-maximum-principle.tex) | `c7124d894a66e63da10f4b873428e8e16c5e6cd1ab4195ed9dba2b20050924cd` |
| [Midpoint PDF](preprints/midpoint-maximum-principle/midpoint-maximum-principle.pdf) | `dfe15223c78a3d666e9966b355ac0830a924fd96b1839be2995fd029c33f0d9e` |

Both PDFs were rebuilt with `latexmk`. The proof reviews are in the visible Astra thread `01a2274c-349d-7772-814b-ffe51fb7729f` (final turns `01a29fda-f225-79f3-9dd5-fa0b136e66f7` and `01a29fe3-f03e-7a23-8d04-d9ff4b324843`). Astra rechecked all eight numbered statements in turn `01a2a065-e1cf-7ff0-937e-3b1f594baa4d`. Claude Fable 5.2 independently passed all eight numbered results in session `c3d27b7c-e110-450f-8e3e-85ebb76b30a0`. Its report is in visible AGO chat `01a2a066-af2a-7630-966a-6a3cfe71ca91`. Neon reviewed the final disclosures and references in Antigravity session `64eadadb-6fec-4281-849d-edff3379b930` (AGO turns 7–8). Both PDFs include clickable r9 DOIs for the cited companion preprints.

Submissions are on hold.
