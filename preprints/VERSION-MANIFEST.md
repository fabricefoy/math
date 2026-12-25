# First batch r9 archive and current repository files

Fabrice A. Foy.

The table links to the original r9 deposit files at the pre-edit repository commit. The current repository copies add visible proof links and commit hashes; they are not byte-identical to the archived files. The [original checksum list](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/SHA256SUMS) preserves the r9 release hashes. [SHA256SUMS](SHA256SUMS) checks the current repository files.

| Paper | Source | PDF | Pages | Zenodo version DOI |
| --- | --- | --- | ---: | --- |
| A cubic test for nonclosed three-point hulls | [TeX](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/cubic/three-point-hull-cubic-proof.tex) | [PDF](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/cubic/three-point-hull-cubic-proof.pdf) | 13 | [10.5281/zenodo.25507680](https://doi.org/10.5281/zenodo.25507680) |
| Three-point geodesic hulls and constant sectional curvature | [TeX](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/curvature/nonclosed-three-point-hulls-review.tex) | [PDF](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/curvature/nonclosed-three-point-hulls-review.pdf) | 27 | [10.5281/zenodo.25507429](https://doi.org/10.5281/zenodo.25507429) |
| Nonclosed three-point geodesic hulls in Ricci-flat four-manifolds | [TeX](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.tex) | [PDF](https://github.com/fabricefoy/math/blob/0e372ae20adb31544eaec69536d2ab0fbd729271/preprints/gibbons-hawking/gibbons-hawking-three-point-hulls.pdf) | 44 | [10.5281/zenodo.25507719](https://doi.org/10.5281/zenodo.25507719) |

The **Formal verification** section in each archived r9 paper identifies the results verified end to end in Lean 4.19.0 and links to their [theorem-to-Lean index](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/THEOREM-LEAN-INDEX.md) at the exact Lean source commit. Gemini 4 Neon approved the paragraph in all three papers through Antigravity.

The cubic paper cites Gibbons–Hawking Propositions 17–18 (pp. 33–35). The curvature companion cites cubic Corollary 2 (p. 2). Gibbons–Hawking cites the curvature companion's Theorem 20 (p. 17). Each bibliography links to the cited paper's r9 version DOI.

The current checksum list also includes both Chen–Teo scripts, which are unchanged. Keep [chen_teo_jet.py](gibbons-hawking/chen_teo_jet.py) and [chen_teo_plane.py](gibbons-hawking/chen_teo_plane.py) together. The [r8 manifest](https://github.com/fabricefoy/math/blob/c9364f39724a2b18ca3c96a13754aaf4c39e2e7f/preprints/VERSION-MANIFEST.md) records the prior version.
