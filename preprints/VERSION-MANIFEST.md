# First batch version manifest

Version: first-batch-2026-12-19-r3. Author: Fabrice A. Foy.

## Papers

| Order | Paper | TeX | PDF | Pages |
| --- | --- | --- | --- | ---: |
| 1 | A cubic test for nonclosed three-point hulls | [TeX](cubic/three-point-hull-cubic-proof.tex) | [PDF](cubic/three-point-hull-cubic-proof.pdf) | 13 |
| 2 | Three-point geodesic hulls and constant sectional curvature | [TeX](curvature/nonclosed-three-point-hulls-review.tex) | [PDF](curvature/nonclosed-three-point-hulls-review.pdf) | 26 |
| 3 | Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds | [TeX](gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | [PDF](gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | 44 |

The three papers form one release batch. The cubic paper cites Gibbons–Hawking Propositions 17 and 18 (pp. 33–35). The curvature companion cites cubic Corollary 2 (p. 2). Gibbons–Hawking cites the curvature companion’s Theorem 20 (p. 17). These locators refer to the versions listed here.

## Chen–Teo certificate

Keep [chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) and [chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) in the same directory. With Python 3 and SymPy installed, run:

```sh
cd gibbons-hawking
python3 -B chen_teo_plane.py
```

The prior local replay used SymPy 1.14.0. It verified all six charts and regenerated the same Lean certificate as the project source. The regenerated certificate has SHA-256 `120cb38295e53d9262a5541063dcd08b3a162fc425fee0803eb869e41e28de93`.

## File checksums

Gemini 4 Neon edited the three papers through AGO and AGY and accepted the exact TeX and PDF pairs listed below. The PDFs were built with two pdfLaTeX passes.

| File | SHA-256 |
| --- | --- |
| [three-point-hull-cubic-proof.tex](cubic/three-point-hull-cubic-proof.tex) | `fd13192fe1ab92e4f12c71d38b22c011536307b98e75e53dd5633f3766521a6d` |
| [three-point-hull-cubic-proof.pdf](cubic/three-point-hull-cubic-proof.pdf) | `093fb02c258827f9199d29ea4eb5e40b7cfaf73a663605e2b71ef901501c5194` |
| [nonclosed-three-point-hulls-review.tex](curvature/nonclosed-three-point-hulls-review.tex) | `5938c759db73e4006a9bd12e9ddc5f936b399da3ad8691cf335b6078b6887f50` |
| [nonclosed-three-point-hulls-review.pdf](curvature/nonclosed-three-point-hulls-review.pdf) | `5db075809f04993d332cf155ad88aed48fcedb23f329552eb7c2245a48ca8bc4` |
| [gibbons-hawking-three-point-hulls.tex](gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | `f2b5e8e187a872b775fd008100fff41cc5dd43ebba9783f7b17592868c4af67f` |
| [gibbons-hawking-three-point-hulls.pdf](gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | `c4690fff85955262ae5693552b18ddc6932d2d4c27434176aa453ae21f62e78b` |
| [chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) | `e446a456a03ff7b227f6772f7df8d75e0880262b237ab204268f4e0a3a8dbceb` |
| [chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) | `f5a355ceb79e35c8e17dc3c397dd79fd7f43d368c9417da27616639573df9a21` |
