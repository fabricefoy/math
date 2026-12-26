# Geodesic hulls, curvature, and KKM theory

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/banner-dark.svg">
  <img alt="An abstract family of curved geodesics" src="assets/banner-light.svg">
</picture>

> **Wir müssen wissen. Wir werden wissen.**\
> *We must know. We will know.*\
> — David Hilbert, [Königsberg radio address, 1930](https://www.cs.auckland.ac.nz/~cristian/talks/more/incompl_talk/HilbertRadio.pdf)

Research preprints and Lean 4 formalizations on geodesic convexity, curvature and rigidity, hull approximation, and KKM principles.

[Questions answered](#questions-answered) · [Featured papers](#featured-papers) · [Geodesic hulls](#geodesic-hulls-and-rigidity) · [Curvature reconstruction](#curvature-reconstruction) · [KKM theory](#kkm-theory) · [Verify the proofs](#verify-the-proofs)

## Questions answered

### Innami’s three-point question (1983, p. 86).

Yes: on a connected smooth Riemannian manifold of dimension at least three, local two-stage stabilization of every sufficiently small ordinary three-point hull forces constant sectional curvature.

[Original question](https://www.jstage.jst.go.jp/article/jmath1948/35/1/35_1_85/_pdf/-char/en#page=2) · [Cubic](https://doi.org/10.5281/zenodo.25507680) · [Independent proof](https://doi.org/10.5281/zenodo.25507429) (Theorem 2, Corollary 3) · [Cubic Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/lean/CubicHullConjectures.lean#L291)

---

### Bowditch’s linear volume question (1994, §4).

In a complete simply connected $d$-manifold with $-\kappa^2\le\sec\le-1$, the closed hull of $N$ finite or ideal points has volume in the manifold at most $C(d,\kappa)N$. Bowditch proved the constant-curvature case in the appendix.

[Original](https://bhbowditch.com/papers/bhb-convexhulls.pdf#page=19) · [Volume bound](https://doi.org/10.5281/zenodo.25597584) · [Lean](https://github.com/fabricefoy/math/blob/831ac470f0df7089dbdb276c766618d1f4ef668d/THEOREM-LEAN-INDEX.md#convex-hulls-in-pinched-negative-curvature)

---

### Petrunin’s CAT(0) question and Kuperberg’s tree-depth proposal (2009).

In a complete CAT(0) space with a global lower Alexandrov curvature bound, compact sets have compact closed convex hulls. For generator diameter $D$ and lower bound $-K$, the Hausdorff error after $m$ stages is at most

  $`C_\kappa\,\frac{D}{\sqrt{m+1}},`$

  where $\kappa\ge KD^2$. Without the lower bound, the compactness question has counterexamples.

[Petrunin](https://mathoverflow.net/questions/6627/convex-hull-in-cat0) · [Kuperberg](https://mathoverflow.net/a/7974) · [Geodesic interpolation depth and stability of convex hulls](https://doi.org/10.5281/zenodo.25654042) · [Lean](https://github.com/fabricefoy/math/blob/fc07053afdf6cd3decdc011793a7e73ba7faafb2/THEOREM-LEAN-INDEX.md#geodesic-interpolation-depth-and-stability-of-convex-hulls) · [Counterexample](https://arxiv.org/abs/2609.06455v2)

---

### Park’s KKM product question (2010, after Lemma 3.5).

Two compact two-dimensional KKM spaces, each with three labels and compact monotone hulls, can have a rectangular product failing both principles. Products also gives power thresholds and success patterns. Nash gives jointly continuous, own-action-quasiconcave games with no pure equilibrium on the full product, though every proper subproduct is KKM and every proper game restriction has a pure equilibrium for each fixed outside profile.

[Park](https://link.springer.com/article/10.1155/2010/234706#Sec3) · [Products](https://doi.org/10.5281/zenodo.25597776) · [Products Lean](https://github.com/fabricefoy/math/blob/f55a61f075aac9eb26fdc20f17d08a94df541654/THEOREM-LEAN-INDEX.md#kkm-products) · [Nash](https://doi.org/10.5281/zenodo.25573431) · [Nash Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/lean/FoldedAnnulusNashKKM.lean#L268)

---

### Lytchak–Petrunin Conjecture 1.3 (2021 preprint, 2022 journal).

Compactness of every ordinary three-point hull forces constant sectional curvature on a connected smooth Riemannian manifold of dimension at least three. The cubic result needs only local anchored closedness.

[Original conjecture](https://arxiv.org/html/2103.15189v1#S1) · [Journal](https://doi.org/10.1515/crelle-2021-0058) · [Cubic](https://doi.org/10.5281/zenodo.25507680) · [Lean](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/lean/CubicHullConjectures.lean#L282)

---

### Petrunin’s nested-hull question (2024).

In a smooth finite-dimensional Hadamard manifold, the closure of the ordinary hull of a finite set lies in the interior of the ordinary hull of any neighborhood of that set.

[Original question](https://mathoverflow.net/questions/463476/nested-convex-hulls-in-hadamard-manifold) · [Nested hulls](https://doi.org/10.5281/zenodo.25572931) · [Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/lean/NestedHullsCompactCurvature.lean#L207)

## Featured papers

<a href="preprints/cubic/three-point-hull-cubic-proof.pdf"><img src="assets/three-point-hull-cubic-proof.jpg" width="400" alt="A cubic test for nonclosed three-point hulls"></a> <a href="preprints/bowditch-linear-hull-volume/bowditch-linear-hull-volume.pdf"><img src="assets/bowditch-linear-hull-volume.jpg" width="400" alt="Convex hulls in pinched negative curvature"></a>

---

<a href="preprints/depth-stability/depth-stability.pdf"><img src="assets/geodesic-interpolation-depth.jpg" width="400" alt="Geodesic interpolation depth and stability of convex hulls"></a> <a href="preprints/kkm-products/kkm-products.pdf"><img src="assets/kkm-products.jpg" width="400" alt="Successful subproducts and failing powers in KKM spaces"></a>

[Browse all 14 papers](#all-papers) · [Full catalogue](CONTENTS.md)

## All papers

### Geodesic hulls and rigidity

<table>
  <thead>
    <tr><th>Paper</th><th>Links</th></tr>
  </thead>
  <tbody>
    <tr>
      <td><strong>A cubic test for nonclosed three-point hulls</strong><br>A transverse curvature test produces arbitrarily small nonclosed hulls and yields rigidity from compact three-point hulls.</td>
      <td>
        <a href="preprints/cubic/three-point-hull-cubic-proof.pdf">PDF</a><br>
        <a href="preprints/cubic/three-point-hull-cubic-proof.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25507680">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md#affine-and-cubic-rigidity">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Three-point geodesic hulls and constant sectional curvature</strong><br>Gives a separate three-dimensional rigidity proof and classifies compact three-point hulls in the complex hyperbolic plane and in small strongly convex balls in the complex projective plane.</td>
      <td>
        <a href="preprints/curvature/nonclosed-three-point-hulls-review.pdf">PDF</a><br>
        <a href="preprints/curvature/nonclosed-three-point-hulls-review.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25507429">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md#three-point-geodesic-hulls-and-constant-sectional-curvature">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds</strong><br>Constructs nonclosed three-point hulls with compact closure in Gibbons–Hawking, Euclidean Kerr, and Chen–Teo metrics.</td>
      <td>
        <a href="preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.pdf">PDF</a><br>
        <a href="preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25507719">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Three-dimensional Finsler hulls and reversible sprays</strong><br>Characterizes local projective flatness in dimension three by compactness of sufficiently small anchored three-point hulls.</td>
      <td>
        <a href="preprints/three-dimensional-finsler-hulls/three-dimensional-finsler-hulls.pdf">PDF</a><br>
        <a href="preprints/three-dimensional-finsler-hulls/three-dimensional-finsler-hulls.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25544335">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/7e7632158d506e9cb1910bf78dd2704966ed1342/THEOREM-LEAN-INDEX.md#three-dimensional-finsler-hulls">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Nonclosed three-point hulls under matrix power means</strong><br>The same three positive-definite matrices generate a nonclosed hull with compact closure for every power strictly between −1 and 1.</td>
      <td>
        <a href="preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.pdf">PDF</a><br>
        <a href="preprints/matrix-power-mean-hulls/matrix-power-mean-hulls.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25548992">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/0c9acecdbc12c0e579c0ba703c2d5b98a3bfed57/THEOREM-LEAN-INDEX.md#matrix-power-mean-hulls">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Midpoint maximum principles and projective flatness</strong><br>A linear maximum bound on small three-point hulls characterizes local projective flatness and, in the connected Riemannian case, constant sectional curvature.</td>
      <td>
        <a href="preprints/midpoint-maximum-principle/midpoint-maximum-principle.pdf">PDF</a><br>
        <a href="preprints/midpoint-maximum-principle/midpoint-maximum-principle.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25549042">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/0c9acecdbc12c0e579c0ba703c2d5b98a3bfed57/THEOREM-LEAN-INDEX.md#midpoint-maximum-principles">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Nested ordinary convex hulls in Hadamard manifolds</strong><br>A quantitative neighborhood of the closure of a finite ordinary hull lies in the ordinary hull of the larger neighborhood in a Hadamard manifold.</td>
      <td>
        <a href="preprints/nested-hulls-hadamard/nested-hulls-hadamard.pdf">PDF</a><br>
        <a href="preprints/nested-hulls-hadamard/nested-hulls-hadamard.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25572931">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/THEOREM-LEAN-INDEX.md#nested-ordinary-convex-hulls-in-hadamard-manifolds">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Short three-point hulls in Lorentzian dimension four</strong><br>Six fixed planes detect curvature modulo the space-form line in dimension four, and at an Einstein point with nonzero Weyl curvature any three distinct future null rays contain a pair producing a nonclosed local hull with compact closure.</td>
      <td>
        <a href="preprints/lorentzian-three-point-hulls/lorentzian-three-point-hulls.pdf">PDF</a><br>
        <a href="preprints/lorentzian-three-point-hulls/lorentzian-three-point-hulls.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25581281">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/c48490a282ca46adb9ff32828cddef54f2de3e9e/THEOREM-LEAN-INDEX.md#lorentzian-three-point-hulls">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Convex hulls in pinched negative curvature</strong><br>Answers Bowditch’s question by bounding hull volume linearly in the number of finite or ideal generators, with a constant depending only on dimension and curvature pinching.</td>
      <td>
        <a href="preprints/bowditch-linear-hull-volume/bowditch-linear-hull-volume.pdf">PDF</a><br>
        <a href="preprints/bowditch-linear-hull-volume/bowditch-linear-hull-volume.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25597584">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/831ac470f0df7089dbdb276c766618d1f4ef668d/THEOREM-LEAN-INDEX.md#convex-hulls-in-pinched-negative-curvature">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Geodesic interpolation depth and stability of convex hulls</strong><br>For compact sets in complete CAT(0) spaces with curvature bounded below, the closed convex hull is compact. The sharp error bound after <em>m</em> rounds of interpolation scales as 1/√<em>m</em> in every dimension.</td>
      <td>
        <a href="preprints/depth-stability/depth-stability.pdf">PDF</a><br>
        <a href="preprints/depth-stability/depth-stability.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25654042">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/fc07053afdf6cd3decdc011793a7e73ba7faafb2/THEOREM-LEAN-INDEX.md#geodesic-interpolation-depth-and-stability-of-convex-hulls">Lean</a>
      </td>
    </tr>
    <tr>
      <td><strong>Supercubic lower bounds for geodesic interpolation with arbitrary reuse</strong><br>Constructs examples in dimension three where approximating a point to within ε requires more than any fixed multiple of 1/ε³ geodesic joins, even with just three starting points and unlimited reuse.</td>
      <td>
        <a href="preprints/reusable-gates/reusable-gates.pdf">PDF</a><br>
        <a href="preprints/reusable-gates/reusable-gates.tex">TeX</a><br>
        <a href="https://doi.org/10.5281/zenodo.25653929">DOI</a><br>
        <a href="https://github.com/fabricefoy/math/blob/fc07053afdf6cd3decdc011793a7e73ba7faafb2/THEOREM-LEAN-INDEX.md#supercubic-lower-bounds-for-geodesic-interpolation-with-arbitrary-reuse">Lean</a>
      </td>
    </tr>
  </tbody>
</table>

### Curvature reconstruction

| Paper | Links |
| --- | --- |
| **Curvature from eleven events**<br>Recovers the curvature tensor from squared proper times of eleven local events, exhibits ten-event ambiguity on an open dense chronological set, and gives a warped curvature-derivative example. | [PDF](preprints/curvature-from-eleven-events/curvature-from-eleven-events.pdf)<br>[TeX](preprints/curvature-from-eleven-events/curvature-from-eleven-events.tex)<br>[DOI](https://doi.org/10.5281/zenodo.25581327)<br>[Lean](https://github.com/fabricefoy/math/blob/c48490a282ca46adb9ff32828cddef54f2de3e9e/THEOREM-LEAN-INDEX.md#curvature-from-eleven-events) |

### KKM theory

Products answers Park’s closure question; Nash tests the equilibrium hypothesis. For nonempty subhulls, the closed-valued criterion is density of the saturated hull for every finite label set; the open-valued criterion is equality with the convex hull.

| Paper | Links |
| --- | --- |
| **Successful subproducts and failing powers in KKM spaces**<br>Answers Park's rectangular product question in the negative and realizes every finite simplicial complex as a pattern of successful subproducts. | [PDF](preprints/kkm-products/kkm-products.pdf)<br>[TeX](preprints/kkm-products/kkm-products.tex)<br>[DOI](https://doi.org/10.5281/zenodo.25597776)<br>[Lean](https://github.com/fabricefoy/math/blob/f55a61f075aac9eb26fdc20f17d08a94df541654/THEOREM-LEAN-INDEX.md#kkm-products) |
| **The KKM principles for subsets of finite convex hulls**<br>Classifies the open and closed KKM principles for subhulls and gives a punctured triangle example with normal hull values. | [PDF](preprints/kkm-subhulls/kkm-subhulls.pdf)<br>[TeX](preprints/kkm-subhulls/kkm-subhulls.tex)<br>[DOI](https://doi.org/10.5281/zenodo.25597850)<br>[Lean](https://github.com/fabricefoy/math/blob/f55a61f075aac9eb26fdc20f17d08a94df541654/THEOREM-LEAN-INDEX.md#kkm-principles-for-subsets-of-finite-convex-hulls) |
| **Sharpness of the product KKM hypothesis for pure Nash equilibria**<br>A continuous cyclic game has an equilibrium on every proper restriction and both KKM principles on every proper subproduct, while the full game has no pure equilibrium. | [PDF](preprints/kkm-nash/kkm-nash.pdf)<br>[TeX](preprints/kkm-nash/kkm-nash.tex)<br>[DOI](https://doi.org/10.5281/zenodo.25573431)<br>[Lean](https://github.com/fabricefoy/math/blob/eea20283d582e4095af450f342a20ab5898a1c99/THEOREM-LEAN-INDEX.md#kkm-nash) |

## Verify the proofs

[![Lean CI on main](https://github.com/fabricefoy/math/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/fabricefoy/math/actions/workflows/lean.yml?query=branch%3Amain) · [Theorem-to-Lean index](THEOREM-LEAN-INDEX.md) · [Build instructions](lean/BUILD.md) · [Version manifest](preprints/VERSION-MANIFEST.md)

Install [Lean via elan](https://lean-lang.org/install/). From the repository root:

```sh
cd lean
lake build
```

The project pins Lean 4.19.0. The index identifies checked declarations and their scope; the build does not certify every sentence of every manuscript. The version manifest lists the release files for the first three papers and the Chen–Teo certificate.

## About the author

[Fabrice A. Foy](https://orcid.org/0000-0002-2694-9877) is a Chicago- and Paris-based mathematician, machine learning researcher, and quantitative portfolio manager. His work spans differential geometry, functional analysis, formal verification in Lean, and statistical learning. His mathematics centers on Riemannian geometry, including three-point geodesic hulls, constant sectional curvature rigidity, and Einstein manifolds, plus convex analysis and KKM spaces. His applied research covers representation geometry, neuro-symbolic reasoning, high-dimensional factor modeling, and stochastic optimization. He holds two mathematics MSc degrees (Université Bordeaux I and Université Blaise Pascal), an MSc in Data Science (Illinois Tech), and an MBA (Stuart School of Business).

## Licenses

The Lean code is licensed under [Apache 2.0](LICENSE-APACHE.txt). The released PDFs and the first-batch TeX sources are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The bundled Chen–Teo Python scripts and third-party dependencies retain their own licenses.
