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

# Nested Hadamard hulls and pure Nash equilibria

Audit baseline `1644d28acbfa705123b891dcf103d13dc59d629b`. Lean toolchain `v4.19.0`.

| Paper | Required checks | Status |
| --- | --- | --- |
| Nested ordinary convex hulls in Hadamard manifolds | Check the quantitative theorem, its three supporting propositions, and the interior inclusion for ordinary minimizing hulls. | PASS. The binary split and both original-atlas hull statements have direct Lean declarations. |
| Sharpness of the product KKM hypothesis for pure Nash equilibria | Check the same cyclic game for all player counts, all proper restrictions and outside profiles, and both full-label KKM conclusions. Review the cited scope of Park and Tkacz. | PASS. One Lean declaration combines all three assertions. The square witness and the Park–Tkacz comparison were reviewed classically. |

The repository-wide `lake build` passed on the audit worktree. The audited declarations use `propext`, `Classical.choice`, and `Quot.sound`. The four Nested Hulls modules are registered in the default build, with the dependency pins preserved. See the [theorem-to-Lean index](THEOREM-LEAN-INDEX.md#nested-ordinary-convex-hulls-in-hadamard-manifolds).

Astra passed both proof reviews and the final changes in visible AGO thread `01a2274c-349d-7772-814b-ffe51fb7729f` (turns `01a2a23d-200a-7fa0-866d-0e2f5153b108` and `01a2a243-1b67-7220-a61a-bfbdc3867e92`). Neon reviewed both manuscripts with editing rights in Antigravity session `64eadadb-6fec-4281-849d-edff3379b930` (turns 9 and 10) and found no further changes necessary.

| Artifact | SHA-256 |
| --- | --- |
| [Nested Hulls TeX](preprints/nested-hulls-hadamard/nested-hulls-hadamard.tex) | `a985021c115718f5f06b341b53f360cdabbddd802b9281a5924d0e8fb38c28cd` |
| [Nested Hulls PDF](preprints/nested-hulls-hadamard/nested-hulls-hadamard.pdf) | `1ee4a6ecf0ceb15555125a93f0e02278a61a007b431eaf9da2b871850c8f40be` |
| [Nash TeX](preprints/kkm-nash/kkm-nash.tex) | `fab10377562c47e418b715038544469d21b0e2dc9a77374fe296c181124019ee` |
| [Nash PDF](preprints/kkm-nash/kkm-nash.pdf) | `e2b22acac7f5781725ebe2597743705d6c40a52353c9f19ee9047ea26d164002` |

Both PDFs were rebuilt with `latexmk` from proof commit `eea20283d582e4095af450f342a20ab5898a1c99`. The publication commit is pending CI, and no CI pass is claimed here. Submissions remain on hold.

# KKM Products and KKM Subhulls

## Convex hulls in pinched negative curvature

**Uniform constant closed.** `BowditchSlabAtlas.exists_uniform_volume_bounds` chooses one finite constant from the dimension and `κ²` before the manifold, chart model, atlas, centers, and generators. The ball comparison, cone cutoff, and slab taper use the Euclidean unit-ball volume in that dimension. The same coefficient bounds the Riemannian volume of centered finite hulls and the interior trace of mixed visual hulls. The earlier per-atlas exports are preserved. The theorem index also maps the activation count and the null closure increment.

The registered `lake build BowditchSlabAtlas BowditchPorosity FoldedAnnulusNashKKM KKMUniversality` passed from the audit worktree. The focused axiom audit of the new endpoints, count, closure and volume identification reports `propext`, `Classical.choice`, and `Quot.sound`. Astra passed the four written propositions and rechecked the repaired theorem in turn `01a2a4f5-1eb5-79f0-adce-f0c40bbcc076` of the visible Mathematics proof review chat `01a2274c-349d-7772-814b-ffe51fb7729f`. Neon reviewed the working note in AGY, made three hyphenation edits, and the revised ten-page PDF rebuilt with `latexmk`.

## Successful subproducts and failing powers in KKM spaces

**The zero-residue gap is closed.** The finite cubical homotopy in `FoldedAnnulusGcdExtension` uses a signed Bézout balance and descends through the actual folded fibers. Together with the orientation comparison, it gives the three-label criterion for any choice of homeomorphisms. The first failing power theorem covers every positive power. `FoldedAnnulusPatterns` realizes the success pattern, and `KKMProductFiniteDetection` proves the finite closed-test equivalence.

Astra independently passed the zero-residue extension in visible turn `01a2a515-6692-77a0-871d-719236c1c23b` and checked the three-label, threshold and pattern proofs in turn `01a2a521-99de-78d3-9929-a10dc4eff257` of the same Mathematics chat. The arbitrary-homeomorphism wrapper addresses that review’s scope qualification.

**All stated results now have Lean coverage.** `FoldedAnnulusCoveringDimension.factor_covering_dimension_two` proves exact Lebesgue covering dimension, and `FoldedAnnulusPatterns.realize_twoDimensional_threeLabel_patterns` uses those same factors for the pattern theorem. The real square and interval modules check the factor principles, compactness of finite hulls, nonmonotonicity of the interval hull, the real score estimates and the exact open and closed witnesses for the four printed labels. The formal proof of the folded-annulus criterion uses a cubical extension and singular orientation obstruction.

Astra independently passed the square and interval and dimension checks in visible turn `01a2a53c-dfd1-7b40-b1f6-e981975bcab7` of the Mathematics proof review chat.

## The KKM principles for subsets of finite convex hulls

**The simplex witnesses and main convex classification are checked.** `KKMSubhullSimplex` proves both missing-point witnesses, `KKMSubhullRestriction` extends failures outside the chosen finite labels, and `KKMSubhullConvex` proves both equivalences in real Hausdorff topological vector spaces. `KKMUniformSeparation` supplies complete regularity and `KKMSubhullFixedPoint` supplies the simplex covering lemmas. Lean also checks the ambient closedness criterion, actual counterfamilies supported on at most `d+1` labels, and the specified open witness, closed principle, normality and path connectedness for the punctured triangle. `KKMSubhullRadial` constructs the boundary retraction and verifies the split after applying a covariant functor. Astra passed the main lemma and theorem in visible turn `01a2a521-99de-78d3-9929-a10dc4eff257`.

**All stated results now have Lean coverage.** `KKMSubhullAffineCoordinates` identifies relative interior and extends the coordinates by Hahn–Banach. `KKMSubhullHalfspaces` gives the actual ambient halfspace witnesses. `KKMSubhullSimplexConing` and `KKMSubhullTree` prove the real-tree equivalences using the metric tripod laws. The integral reduced singular homology proof constructs a cocycle that evaluates to one on the oriented boundary and proves the split copy of the integers, including degree zero. The two criteria test every finite independent set of size at least two in degree `|A|−2`. Lean also checks nonzero reduced homology of the centroid-punctured triangle.

Astra passed the affine and tree statements in visible turn `01a2a549-cc21-7990-9b13-b5caa44ba04d` and the homology and final tree continuity checks in turn `01a2a553-fd70-72a0-856a-e74b60734212`. Neon reviewed both manuscripts for academic English in Antigravity conversation `64eadadb-6fec-4281-849d-edff3379b930`. The two review PDFs rebuilt with `latexmk`.

Lean 4.19.0 built both proof targets. An audit of 51 declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. Both submissions remain on hold.
