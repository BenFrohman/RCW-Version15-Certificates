# RCW-Version15-Certificates

[![Kernel certificate](https://github.com/BenFrohman/RCW-Version15-Certificates/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/RCW-Version15-Certificates/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/RCW-Version15-Certificates/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/RCW-Version15-Certificates/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.22713135.svg)](https://doi.org/10.5281/zenodo.22713135)

Lean 4 code for the Version 1.5 residual package of *Further constraints on simultaneous totient and divisor-sum jumps of length 12: the form $n = p^2 q$* (concept DOI [10.5281/zenodo.22713135](https://doi.org/10.5281/zenodo.22713135)).

## What the Lean code states

- `RCW/R2TwistFibers.lean`: the consecutive-square squeeze in R2 (`R2_positive_fiber_no_square`, `R2_negative_fiber_no_square`).
- `RCW/EllipticTorsion.lean`: for $y^2 = x^3 - x^2 - 12$ there is no integer $x$ when $y \in \{0,1,2,4,8,16\}$ (`no_point_y0` … `no_point_y16`).

Scope: the Galois group $\mathrm{Gal}(R_{10}/\mathbb{Q}) \cong S_{10}$, the discriminant factorization and the non-isotriviality of $E_d$ are paper-level statements. They are **not** Lean theorems in this repository. The trivial-torsion reading of the window check uses the classical Nagell–Lutz theorem, which is not formalized here. The exact list of kernel-checked theorems and their axioms is the `axioms.txt` file in the latest Kernel certificate run.

`publication/v1.5/` holds the Zenodo deposit materials for that version.

## How to reproduce

One command, from a clone (needs [elan](https://github.com/leanprover/elan); it installs `leanprover/lean4:v4.14.0` from `lean-toolchain`):

```bash
lake exe cache get && lake build
```

The dependency lock file is `lake-manifest.json`. It was produced by Lake itself in the **Lake manifest** CI workflow, not written by hand.

## What CI checks

- **Kernel certificate** (`.github/workflows/kernel-certificate.yml`): installs the pinned toolchain with elan, records the toolchain and the sha256 of `lake-manifest.json`, runs `lake build`, scans every tracked `.lean` file and the full build log for `sorry`/`admit`/`native_decide`/`axiom` (no skip lists), runs `#print axioms` (`collectAxioms`) on every theorem, and replays every module through Lean's external kernel checker. The raw logs are uploaded as the `kernel-certificate` artifact of each run. Only that official CI artifact counts as a certificate.
- **Lean header** (`.github/workflows/lean-header.yml`): every Lean file starts with the copyright block (`scripts/lean_header.py --check .`).
- **Lake manifest** (`.github/workflows/lake-manifest.yml`): regenerates the lock file with `lake update` when the lakefile or toolchain changes.

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.
