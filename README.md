# Fixed-Profile Soliton Resolution Fails for the 5D Energy-Critical Heat Equation: A Bounded Solution Changes Shape Forever

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/XVTTN.VMQVP  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25737133  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25737132

## Abstract

We construct a solution of the five-dimensional focusing energy-critical heat equation that exists for all positive times, stays bounded, and never settles to one shape. Its trajectory is precompact in the homogeneous energy space, and its strong omega limit is an arc of sign-changing stationary states, no two of which agree up to translation, scaling, orthogonal transformation and sign. In particular, no finite list of fixed profiles with asymptotically separated parameters gives soliton resolution along the full time axis. All limiting states belong to a single conformal orbit. The initial data lie in the homogeneous energy space but not in $L^2$. The energy of their slowly decaying tail tends to zero under the free heat flow, and yet this tail drives a persistent motion along that orbit. We identify the vector field generating the motion by testing on growing balls and absorb the remaining error by a change of coordinates.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_critical_heat_changing_shapes/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

Theorem 1.1 is proved using only Lean's three standard axioms, conditional on one cited stationary elliptic result of Chen, Holmer, and Shen (`arXiv:2611.17243v2`), passed as an explicit typed hypothesis. See [`lean/README.md`](lean/README.md) for the statement map and reproduction instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_critical_heat_changing_shapes/

## Contents

- `paper/critical_heat_changing_shapes_v1.pdf`: the paper (v1, 9 pages).
- `paper/critical_heat_changing_shapes_v1.tex`: its LaTeX source.
- `lean/`: verified Lean 4 formalization (`lean/README.md`).
- `LICENSE`, `NOTICE`, `third_party/Apache-2.0.txt`: licensing terms and attribution for retained earlier Apache-2.0 material.
- `timestamps/`: independent RFC 3161 and OpenTimestamps cryptographic proofs.
- `SHA256SUMS`: checksums of the repository files.

## License

- The paper (`paper/`) and new Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier material adapted from revision `eb1bc6d4b967d387638a846080bb514a2ed51434` listed in [`NOTICE`](NOTICE) retains its Apache License, Version 2.0 (full text in [`third_party/Apache-2.0.txt`](third_party/Apache-2.0.txt)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_heat_changing_shapes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_heat_changing_shapes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:41:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical_heat_changing_shapes/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical_heat_changing_shapes/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (128 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 08:40:18 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 08:40 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
