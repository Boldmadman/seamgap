# seamgap

Two independent research lines by **Boldmadman**, kept in one repository.

| Directory | Line | What is inside |
|---|---|---|
| [`seam/`](seam/) | Seamless radix systems — algebraic criterion and gap measure | Paper (source + PDF), 28 Lean 4 source files (27 pure core + 1 Mathlib, zero `sorry`), Coq/Agda/Z3 cross-verification, audit receipts |
| [`gap/`](gap/) | Finite-size and deconfinement scaling in the Z₃ clock (= q = 3 Potts) model | Pre-registered Monte Carlo runs, analysis and reconciliation records, partial data, one Lean 4 skeleton |

The two lines share no theorems. `seam/` is a formal-mathematics package
about digit sets; `gap/` is a numerical statistical-mechanics record about
lattice critical points. They are shipped together only to keep one public
home for this body of work.

## Status

- `seam/`: main theorems machine-verified in Lean 4 (Lean core only, no
  Mathlib, axioms limited to `propext`, `Quot.sound`; the Mathlib bridge file
  additionally uses `Classical.choice`), cross-checked in Coq 8.18.0, Agda
  2.6.3 and Z3. The corresponding paper is included as
  `seam/paper/seamless-radix-criterion.pdf` (LaTeX source alongside). The
  paper is **not** on arXiv.
- `gap/`: numerical results with pre-registered gates. All runs are recorded
  as pass / blocked / superseded; nothing is silently dropped. See
  [`gap/README.md`](gap/README.md) for the verdict table.

## Quick start

```bash
# seam line: build all pure-core Lean files and print axiom dependencies
cd seam && ./verify.sh

# gap line: syntax check of the Python analysis code + Lean skeleton
cd gap && ./verify.sh
```

## Layout

```
seam/
  T0pi_*.lean            28 Lean 4 files (27 pure core + 1 Mathlib file T0pi_gap.lean)
  verify.sh              one-shot compile + #print axioms audit
  crossverifier/         Coq / Agda re-proofs, Z3 parameter scans
  audit/                 compile receipts, kernel-replay receipts (paranoid, lean4lean, nanoda)
  paper/                 seamless-radix-criterion.tex / .pdf
gap/
  *.py                   simulation, analysis and validation scripts
  *_prereg_*.md          pre-registration (written before the runs)
  *_reconciliation.md    verdict records
  *_result.json          analysed results
  Z3Clock.lean           Lean 4 skeleton of the Z/3 clock group
  data/partial/          raw partial outputs (numbers only)
  verify.sh              light checks
```

## License

Dual-licensed under your choice of either the MIT License
([`LICENSE-MIT`](LICENSE-MIT)) or the Apache License 2.0
([`LICENSE-APACHE`](LICENSE-APACHE)). SPDX: `MIT OR Apache-2.0`.
