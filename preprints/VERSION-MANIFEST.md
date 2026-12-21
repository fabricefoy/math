# First batch r9 version manifest

Fabrice A. Foy.

| Paper | Source | PDF | Pages | Zenodo version DOI |
| --- | --- | --- | ---: | --- |
| A cubic test for nonclosed three-point hulls | [TeX](cubic/three-point-hull-cubic-proof.tex) | [PDF](cubic/three-point-hull-cubic-proof.pdf) | 13 | [10.5281/zenodo.25507680](https://doi.org/10.5281/zenodo.25507680) |
| Three-point geodesic hulls and constant sectional curvature | [TeX](curvature/nonclosed-three-point-hulls-review.tex) | [PDF](curvature/nonclosed-three-point-hulls-review.pdf) | 27 | [10.5281/zenodo.25507429](https://doi.org/10.5281/zenodo.25507429) |
| Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds | [TeX](gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | [PDF](gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | 44 | [10.5281/zenodo.25507719](https://doi.org/10.5281/zenodo.25507719) |

The **Formal verification** section in each paper identifies the results verified end to end in Lean 4.19.0 and links to their [theorem-to-Lean index](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md) at the exact Lean source commit. Gemini 4 Neon approved the paragraph in all three papers through Antigravity.

The cubic paper cites Gibbons–Hawking Propositions 17–18 (pp. 33–35). The curvature companion cites cubic Corollary 2 (p. 2). Gibbons–Hawking cites the curvature companion's Theorem 20 (p. 17). Each bibliography links to the cited paper's r9 version DOI.

[SHA256SUMS](SHA256SUMS) records the exact source and PDF files and both Chen–Teo scripts. Keep [chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) and [chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) together. The [r8 manifest](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/preprints/VERSION-MANIFEST.md) records the prior version.
