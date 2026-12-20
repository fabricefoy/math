# Geodesic hulls, curvature, and KKM theory

Research preprints and Lean 4 formalizations by [Fabrice A. Foy](https://github.com/fabricefoy).

The geometry papers ask what the geodesics between three points can tell us about the curvature of a space. Joining pairs of points repeatedly can produce a hull that omits points of its closure. The papers use this phenomenon to characterize constant sectional curvature and to construct examples in Ricci-flat metrics. Other work in the [paper catalogue](CONTENTS.md) covers geodesic approximation, curvature reconstruction from proper times, and KKM principles for products, subhulls, and Nash equilibria.

## Three-point hulls

1. **A cubic test for nonclosed three-point hulls.** A transverse curvature condition gives arbitrarily small triples with nonclosed hulls. The resulting rigidity theorem proves Lytchak and Petrunin's conjecture on compact three-point hulls and answers Innami's 1983 question about stabilization after two interpolation stages. ([PDF](preprints/cubic/three-point-hull-cubic-proof.pdf), [TeX](preprints/cubic/three-point-hull-cubic-proof.tex))
2. **Three-point geodesic hulls and constant sectional curvature.** The paper gives a separate proof of the three-dimensional rigidity theorem. It also classifies compact three-point hulls in the complex hyperbolic plane and in small strongly convex balls in the complex projective plane. ([PDF](preprints/curvature/nonclosed-three-point-hulls-review.pdf), [TeX](preprints/curvature/nonclosed-three-point-hulls-review.tex))
3. **Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds.** Explicit Gibbons–Hawking, Euclidean Kerr, and Chen–Teo examples show that Ricci-flat metrics can have triples whose ordinary hulls are nonclosed with compact closure. The paper also proves a local approximation theorem at fixed Einstein constant in dimension four. ([PDF](preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.pdf), [TeX](preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.tex))

The [first-batch manifest](preprints/VERSION-MANIFEST.md) identifies the exact paper versions and explains how to reproduce the Chen–Teo certificate.

## Lean formalizations

Use the [theorem-to-Lean index](THEOREM-LEAN-INDEX.md) to find the declaration for a particular result and see the hypotheses and conclusions it covers. To build the shared project, install the pinned Lean 4.19.0 toolchain and run:

```sh
cd KKM/lean
lake build
```

See the [build instructions](KKM/lean/BUILD.md) for the macOS linker settings.

## Licenses

The Lean code is licensed under [Apache 2.0](LICENSE-APACHE.txt). The three papers, including their TeX sources, are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). The bundled Chen–Teo Python scripts retain their original licensing status. Third-party dependencies retain their own licenses.
