# First batch r8 version manifest

Fabrice A. Foy.

## Papers and exact reviews

| Paper | Revision | TeX | PDF | Pages | AGO sign-off |
| --- | --- | --- | --- | ---: | --- |
| A cubic test for nonclosed three-point hulls | r5 + approved disclosure | [TeX](cubic/three-point-hull-cubic-proof.tex) | [PDF](cubic/three-point-hull-cubic-proof.pdf) | 13 | Neon accepted the exact pair |
| Three-point geodesic hulls and constant sectional curvature | r6 + approved disclosure | [TeX](curvature/nonclosed-three-point-hulls-review.tex) | [PDF](curvature/nonclosed-three-point-hulls-review.pdf) | 27 | Neon accepted the exact pair |
| Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds | r6 + approved disclosure | [TeX](gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | [PDF](gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | 44 | Neon accepted the exact pair |

This batch applies the author-approved AI disclosures to the three r7 manuscripts. Neon accepted the exact rebuilt TeX and PDFs through AGO and AGY.

The cubic paper cites Gibbons–Hawking Propositions 17–18 (pp. 33–35). The curvature companion cites cubic Corollary 2 (p. 2). Gibbons–Hawking cites the curvature companion’s Theorem 20 (p. 17). Those locators also match the PDFs in this packet. The printed citations retain the Zenodo DOIs of the cited versions.

## Lean coverage and links

All three PDFs link to [the public code at the pinned commit](https://github.com/fabricefoy/math/tree/3f85c9f91d1da38f72d78ca1c4bd2a75d26ebe24). The cubic note at p. 9 and the curvature companion note at p. 5 link to the relevant sections of the [theorem-to-Lean index](https://github.com/fabricefoy/math/blob/3f85c9f91d1da38f72d78ca1c4bd2a75d26ebe24/THEOREM-LEAN-INDEX.md). Gibbons–Hawking p. 1 links directly to the checked explicit example. The curvature companion p. 7 links directly to the checked connected Innami corollary.

| Formal result | Manuscript note | Lean declaration |
| --- | --- | --- |
| Isosceles product theorem | Curvature p. 23 | [`isosceles_ordinary_product_hull`](../lean/HyperbolicProductOrdinary.lean#L37) |
| Exact matrix corollary | Curvature p. 23 | [`nonclosed_geometricMean_hull`](../lean/GeometricMeanIsoscelesExample.lean#L182) |
| Fixed-constant Einstein approximation | Gibbons–Hawking p. 30 | [`einstein_germ_approximation_ordinary_hulls`](../lean/EinsteinFourDensityOrdinary.lean#L20) |

The three declarations above were checked in Lean 4.19.0. The [theorem-to-Lean index](../THEOREM-LEAN-INDEX.md) records the scope of the checked results and the arguments given in the manuscripts.

## Chen–Teo certificate

Keep [chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) and [chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) together. With Python 3 and SymPy installed, run `python3 -B chen_teo_plane.py` from that directory. Both scripts match the prior release manifest byte for byte. The prior replay with SymPy 1.14.0 verified all six charts. Its regenerated Lean certificate had SHA-256 `120cb38295e53d9262a5541063dcd08b3a162fc425fee0803eb869e41e28de93`.

## File checksums

The following eight hashes also appear in [SHA256SUMS](SHA256SUMS).

| File | SHA-256 |
| --- | --- |
| [cubic/three-point-hull-cubic-proof.tex](cubic/three-point-hull-cubic-proof.tex) | `7214578aacf9df5d209cf017fcf474ba9ea06a6c5e077d112cad000cb0df1b79` |
| [cubic/three-point-hull-cubic-proof.pdf](cubic/three-point-hull-cubic-proof.pdf) | `4f95cdec2d9d4b91e07ca573a67b3e82005af321f13d10c1ef9df8d86da9afc4` |
| [curvature/nonclosed-three-point-hulls-review.tex](curvature/nonclosed-three-point-hulls-review.tex) | `1e39fa641a4e5b02f2f74ea2a9161bd1f858423afbae83ce6862ac38841d386b` |
| [curvature/nonclosed-three-point-hulls-review.pdf](curvature/nonclosed-three-point-hulls-review.pdf) | `cd57870b706bbda5afa070f24f2df842f129c9107ff0b939eeb9e90115808c8e` |
| [gibbons-hawking/gibbons-hawking-three-point-hulls.tex](gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | `bc969b72c2cf222e607a55b68d48349689e39b58abf871f304fcd08d70f18f9d` |
| [gibbons-hawking/gibbons-hawking-three-point-hulls.pdf](gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | `0de195c7465e46d01a2052ecd4e5d2df1ff5f7d2a6fced290ad990e11859bda1` |
| [gibbons-hawking/chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) | `e446a456a03ff7b227f6772f7df8d75e0880262b237ab204268f4e0a3a8dbceb` |
| [gibbons-hawking/chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) | `f5a355ceb79e35c8e17dc3c397dd79fd7f43d368c9417da27616639573df9a21` |
