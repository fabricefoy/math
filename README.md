# Geodesic hulls, curvature, and KKM theory

Research preprints and Lean 4 formalizations on geodesic convexity, curvature and rigidity, convex hull approximation, and KKM principles for products, subhulls, and equilibria.

## Papers

| Paper | Main result | Files | DOI / deposit status | Pinned Lean index |
| --- | --- | --- | --- | --- |
| A cubic test for nonclosed three-point hulls | A transverse curvature test produces arbitrarily small nonclosed hulls and yields rigidity from compact three-point hulls. | [PDF](preprints/cubic/three-point-hull-cubic-proof.pdf) · [TeX](preprints/cubic/three-point-hull-cubic-proof.tex) | [10.5281/zenodo.25507680](https://doi.org/10.5281/zenodo.25507680) | [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md#affine-and-cubic-rigidity) |
| Three-point geodesic hulls and constant sectional curvature | Gives a separate three-dimensional rigidity proof and classifies compact three-point hulls in the complex hyperbolic plane and in small strongly convex balls in the complex projective plane. | [PDF](preprints/curvature/nonclosed-three-point-hulls-review.pdf) · [TeX](preprints/curvature/nonclosed-three-point-hulls-review.tex) | [10.5281/zenodo.25507429](https://doi.org/10.5281/zenodo.25507429) | [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md#three-point-geodesic-hulls-and-constant-sectional-curvature) |
| Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds | Constructs nonclosed three-point hulls with compact closure in Gibbons–Hawking, Euclidean Kerr, and Chen–Teo metrics. | [PDF](preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) · [TeX](preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | [10.5281/zenodo.25507719](https://doi.org/10.5281/zenodo.25507719) | [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md) |
| Approximating closed convex hulls by finite geodesic interpolation | Gives Hausdorff error $O(D/\sqrt{m+1})$ at depth $m$ for generator diameter $D$ under a lower curvature bound, with dimension-independent constants and matching examples in dimension three. | [PDF](preprints/interpolation-depth/geodesic-interpolation-depth.pdf) · [TeX](preprints/interpolation-depth/geodesic-interpolation-depth.tex) | [10.5281/zenodo.25544295](https://doi.org/10.5281/zenodo.25544295) | [Lean](https://github.com/fabricefoy/math/blob/7e7632158d506e9cb1910bf78dd2704966ed1342/THEOREM-LEAN-INDEX.md#geodesic-interpolation-depth) |
| Three-dimensional Finsler hulls and reversible sprays | Characterizes local projective flatness in dimension three by compactness of sufficiently small anchored three-point hulls. | [PDF](preprints/three-dimensional-finsler-hulls/three-dimensional-finsler-hulls.pdf) · [TeX](preprints/three-dimensional-finsler-hulls/three-dimensional-finsler-hulls.tex) | [10.5281/zenodo.25544335](https://doi.org/10.5281/zenodo.25544335) | [Lean](https://github.com/fabricefoy/math/blob/7e7632158d506e9cb1910bf78dd2704966ed1342/THEOREM-LEAN-INDEX.md#three-dimensional-finsler-hulls) |
| Nonclosed three-point hulls under matrix power means | The same three positive-definite matrices generate a nonclosed hull with compact closure for every power strictly between −1 and 1. | [PDF](preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.pdf) · [TeX](preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.tex) | [10.5281/zenodo.25548992](https://doi.org/10.5281/zenodo.25548992) | [Lean](https://github.com/fabricefoy/math/blob/0c9acecdbc12c0e579c0ba703c2d5b98a3bfed57/THEOREM-LEAN-INDEX.md#matrix-power-mean-hulls) |
| Midpoint maximum principles and projective flatness | A linear maximum bound on small three-point hulls characterizes local projective flatness and, in the connected Riemannian case, constant sectional curvature. | [PDF](preprints/midpoint-maximum-principle/midpoint-maximum-principle.pdf) · [TeX](preprints/midpoint-maximum-principle/midpoint-maximum-principle.tex) | [10.5281/zenodo.25549042](https://doi.org/10.5281/zenodo.25549042) | [Lean](https://github.com/fabricefoy/math/blob/0c9acecdbc12c0e579c0ba703c2d5b98a3bfed57/THEOREM-LEAN-INDEX.md#midpoint-maximum-principles) |
| Nested ordinary convex hulls in Hadamard manifolds | A quantitative neighborhood of the closure of a finite ordinary hull lies in the ordinary hull of the larger neighborhood in a Hadamard manifold. | [PDF](preprints/nested-hulls-hadamard/nested-hulls-hadamard.pdf) · [TeX](preprints/nested-hulls-hadamard/nested-hulls-hadamard.tex) | [10.5281/zenodo.25572931](https://doi.org/10.5281/zenodo.25572931) | [Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/THEOREM-LEAN-INDEX.md#nested-ordinary-convex-hulls-in-hadamard-manifolds) |
| Sharpness of the product KKM hypothesis for pure Nash equilibria | A continuous cyclic game has an equilibrium on every proper restriction and both KKM principles on every proper subproduct, while the full game has no pure equilibrium. | [PDF](preprints/kkm-nash/kkm-nash.pdf) · [TeX](preprints/kkm-nash/kkm-nash.tex) | [10.5281/zenodo.25573431](https://doi.org/10.5281/zenodo.25573431) | [Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/THEOREM-LEAN-INDEX.md#kkm-nash) |

## Questions answered

- **Innami’s three-point question (1983, p. 86).** If every sufficiently small ordinary three-point hull equals its second interpolation stage, then a connected smooth Riemannian manifold of dimension at least three has constant sectional curvature. [Original](https://doi.org/10.2969/jmsj/03510085) · [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/lean/CubicHullConjectures.lean#L291)
- **Lytchak–Petrunin Conjecture 1.3 (2021 preprint, 2022 journal).** Compactness of every ordinary three-point hull forces constant sectional curvature on a connected smooth Riemannian manifold of dimension at least three. The cubic paper proves this from a weaker local hypothesis. [Preprint](https://arxiv.org/html/2103.15189v1#S1) · [Journal](https://doi.org/10.1515/crelle-2021-0058) · [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/lean/CubicHullConjectures.lean#L282)
- **Petrunin’s CAT(0) question (2009).** Compact sets in complete CAT(0) spaces with a global lower Alexandrov curvature bound have compact closed convex hulls. The general case has counterexamples. [Question](https://mathoverflow.net/questions/6627/convex-hull-in-cat0) · [Lean](https://github.com/fabricefoy/math/blob/7e7632158d506e9cb1910bf78dd2704966ed1342/lean/InterpolationDepthCompactness.lean#L193) · [Counterexample](https://arxiv.org/abs/2609.06455v2)
- **Petrunin’s nested-hull question (2024).** In a smooth finite-dimensional Hadamard manifold, the closure of the ordinary geodesic convex hull of a finite set lies in the interior of the ordinary hull of any neighborhood of that set. [Question](https://mathoverflow.net/questions/463476/nested-convex-hulls-in-hadamard-manifold) · [Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/lean/NestedHullsCompactCurvature.lean#L207)

The [paper catalogue](CONTENTS.md) includes work on reconstructing curvature from proper times and on KKM principles for products, subhulls, and Nash equilibria.

## Build the Lean formalizations

[![Lean CI on main](https://github.com/fabricefoy/math/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/fabricefoy/math/actions/workflows/lean.yml?query=branch%3Amain)

Install [Lean via elan](https://lean-lang.org/install/). From the repository root, run:

```sh
cd lean
lake build
```

The project pins Lean 4.19.0. See the [build instructions](lean/BUILD.md) for macOS linker settings. The [theorem-to-Lean index](THEOREM-LEAN-INDEX.md) maps paper results to checked declarations and describes their scope.

The [version manifest](preprints/VERSION-MANIFEST.md) lists the release files for the first three papers and the Chen–Teo certificate.

## Author

[Fabrice A. Foy](https://orcid.org/0000-0002-2694-9877) is a Chicago- and Paris-based mathematician, machine learning researcher, and quantitative portfolio manager. His work spans differential geometry, functional analysis, formal verification in Lean, and statistical learning. His mathematics centers on Riemannian geometry, including three-point geodesic hulls, constant sectional curvature rigidity, and Einstein manifolds, plus convex analysis and KKM spaces. His applied research covers representation geometry, neuro-symbolic reasoning, high-dimensional factor modeling, and stochastic optimization. He holds two mathematics MSc degrees (Université Bordeaux I and Université Blaise Pascal), an MSc in Data Science (Illinois Tech), and an MBA (Stuart School of Business).

## Licenses

The Lean code is licensed under [Apache 2.0](LICENSE-APACHE.txt). The released PDFs and the first-batch TeX sources are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The bundled Chen–Teo Python scripts and third-party dependencies retain their own licenses.
