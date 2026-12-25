# Seamless radix systems — algebraic criterion, gap measure, defect classification

Author: **Boldmadman**

Lean 4 formalization accompanying the paper

> *A Machine-Verified Elementary Proof of the Seamlessness Criterion for
> Non-Standard Radix Systems: Gap Measure, Deficient Digit Sets, and Defect
> Classification* — `paper/seamless-radix-criterion.tex` / `.pdf`

## What is claimed, and what is not

The seamlessness criterion itself is **known**: in the standard digit-system
setting it is the interval half of the dichotomy of
Frank–Mazáč–Mei–Staynova–Yang (arXiv:2612.11349, Theorem 1.1), with the
interval half classical (Bandt 1991; Gröchenig–Haas 1994; Vince 2000). The
contribution of this package is an **elementary re-proof and its machine
verification**: the proof proceeds by interval nesting and real linear
arithmetic alone, without the IFS attractor uniqueness used in the
tile-theoretic argument, which is what makes it amenable to formalization.

What the Lean files cover:

- the seamlessness criterion (base *b*, arithmetic-progression digit set) for
  general *b* ≥ 2 and the base-3 uniqueness case;
- the gap measure formula *g*(*s*) = |*s*² − 2|/(6*s*) and exact seamless
  covering iff *s* = √2 (Mathlib bridge file `T0pi_gap.lean`);
- deficient consecutive digit sets *D* = {0, 1, …, *m*}: the finite exact
  max-gap law maxgap(*Sₙ*) = (1 − *T*ₙ₋₁)/*β* and the limit law
  (*β* − 1 − *m*)/(*β*(*β* − 1)), with monotone convergence from above;
- defect-vector classification: realizable over ℤ iff Σδ = 0 and δᵢ ≡ δⱼ
  (mod *b* − 1); over ℚ Σδ = 0 suffices; exactly *b* − 2 exact seams force an
  arithmetic progression, and the threshold is sharp;
- a permanent-gap criterion for the Erdős–Joó–Komornik spectrum
  (`T0pi_permanent_gap_probe.lean`);
- a family of algebraic "probe" files on the plastic number *β* (β³ = β + 1)
  — exchange/borrow chains, counter grammar, forbidden factors, quartic/cubic
  class structure, seed-collision shifts, ℤ[β] having no zero divisors, and
  general-*a* borrow-chain lemmas.

## Verification status

- Toolchain: **Lean 4.36.0**, pure core (no Mathlib) for 27 of the 28 source
  files; `T0pi_gap.lean` needs Mathlib (verified with mathlib4 @ 98f373553 on
  Lean 4.37.0-rc1). `verify.sh` compiles 26 of them plus the Mathlib file;
  `T0pi_limit_eps.lean` compiles standalone under the same toolchain
  (`lean T0pi_limit_eps.lean`).
- Axioms: every pure-core theorem depends only on `propext` and/or
  `Quot.sound`, with one exception: `T0piBridge.seam_weak_iff` (the
  sum-squeeze bridge lemma in `T0pi_bridge.lean`) additionally uses
  `Classical.choice`. The main criterion theorems do not depend on it:
  `third_digit_unique` uses only `propext`, and `cover_iff_two`,
  `seam_iff_arith`, `arith_seamless`, `third_digit_seam`,
  `T0piBridge.seam_iff_arith_uncond` use only `propext` and `Quot.sound`.
  The single Mathlib file, `T0pi_gap.lean` (gap-formula corollary), uses
  `Classical.choice` for the real-number layer via Mathlib's standard
  lemmas; no criterion file imports it. **Zero `sorry`, zero custom axioms,
  no `native_decide`.**
- Independent kernel replay receipts for the pure-core modules are in
  `audit/v2_receipts/` (Lean paranoid kernel, lean4lean kernel, nanoda
  kernel — each "accepts the solution"). The replay driver is
  `audit/run_v2_batch.sh`; the large exported proof terms
  (`audit/v2_exports/`, ~130 MB) are not shipped.
- Cross-verification in `crossverifier/`: Coq 8.18.0 re-proofs, an Agda
  2.6.3 safe-mode re-proof, Z3 bounded parameter scans, and exact-rational
  max-gap checks (`verify_maxgap.py`). What is covered where is listed in
  the table below.

### Cross-verification coverage

"Cross-checked" means: independent re-formalizations in Coq and Agda of the
named statements only (not translations of the Lean proof terms), bounded SMT
scans in Z3 over finite digit boxes (not universal proofs), and exact-rational
numeric checks. Statements not listed as cross-verified rest on the Lean
proof alone.

| Statement (Lean names) | Lean 4 | Coq 8.18 | Agda 2.6.3 | Z3 (bounded scan) | Other |
|---|---|---|---|---|---|
| Criterion, general *b* (`seam_iff_arith`, both directions) | ✓ | one direction only: `seam_iff_arith_one_direction` (corollary of `nogap_arith`) | one direction: `seam-iff-cor` (corollary of `nogap`) | *b* = 2..6, digits in [−3, 9]: both directions unsat | — |
| Base-3 uniqueness (`third_digit_unique`, `cover_iff_two`) | ✓ | — | — | *b* = 3, *v* ∈ [−10, 20]: only *v* = 2 seamless | — |
| One-sided theorems (`nogap_arith`, `nooverlap_arith`, `exact_seams_trans`) | ✓ | ✓, zero axioms (closed under the global context) | ✓, `--safe`, no postulates | *b* = 2..6, box [−3, 9]; rational-digit variant also scanned | — |
| Defect classification, *b* − 2 threshold (`defect_classify_Z`, `defect_realize_Q`, `b_minus_2_forces_arith`, `two_defects_realize`) | ✓ | ✓, zero axioms | — | defect scans (*b* = 3..5), ℤ/ℚ separating witnesses, seam-subset forcing (*b* = 3..6) | — |
| Max-gap finite and limit laws (`gap_le`, `gap_attain`, limit law) | ✓ | — | — | — | exact-rational check `verify_maxgap.py` (48 checks, 0 fails) |
| Permanent-gap criterion (`permanent_gap`, `two_mem`) | ✓ | — | — | — | — |
| Gap-formula corollary (`gap_total_formula`, `gap_zero_iff`, `seamless_iff_sqrt2`, `seam_cond_iff`; Mathlib file) | ✓ | — | — | — | rational cross-check in `seamless_validator.py` |
| Plastic-number probe family (18 files) | ✓ | — | — | — | — |

## Files

Main criterion files:

- `T0pi_IIIa.lean` — base-3 uniqueness (*b* = 3, *v* = 2).
- `T0pi_general_b.lean` — general theorem for any base *b* ≥ 2.
- `T0pi_bridge.lean` — sum-squeeze bridge (`SeamWeak` ↔ `Seamless`) and the
  unconditional arithmetic criterion.
- `T0pi_degenerate.lean` — degenerate cases (*b* = 1, *b* = 2, constant digit
  sets, decreasing progressions).
- `T0pi_one_sided_probe.lean` — one-sided theorems: no-gap alone, or
  no-overlap alone, each forces an arithmetic progression; exact-seam
  transitivity.
- `T0pi_defect_classification_probe.lean` — defect-vector classification and
  the *b* − 2 sharp threshold.
- `T0pi_redundancy_seam_probe.lean` — deficient consecutive digit sets:
  `gap_le`, `gap_attain`, limit law with monotone convergence.
- `T0pi_permanent_gap_probe.lean` — permanent-gap criterion for the
  Erdős–Joó–Komornik spectrum: layer spectra *D_N*, the stability lemma
  *D_m* ∩ [0, β^{N+1}) = *D_N* ∩ [0, β^{N+1}), a permanent gap at β = 3/2,
  and the β = 2 witness.
- `T0pi_gap.lean` — gap formula *g*(*s*) = |*s*² − 2|/(6*s*), uniqueness
  *s* = √2 (Mathlib).
- `T0pi_limit_eps.lean` — ε-form of the limit law.

Plastic-number (*β³ = β + 1*) probe files, in reading order:

- `T0pi_counter_grammar_probe.lean` — mode sequence = binary +1 counter
  trajectory.
- `T0pi_forbidden_factor_probe.lean` — forbidden-factor characterization
  00001/11110, append rule, tribonacci + 1 counts.
- `T0pi_swap_chain_probe.lean` — exchange formalization and closed-form borrow
  chains.
- `T0pi_plastic_closed_form_probe.lean` — closed-form ℤ[β] skeleton, endpoint
  dynamics, width β⁻³, 44 digit witnesses.
- `T0pi_quartic_cubic_class_probe.lean` — quartic/cubic class structure
  (cubic ℤ[β] arithmetic, five witness words with gap β⁻¹, rewrite directions
  A/E/D, *c*₂ − *c*₁ = β² shift, quartic *t*ₘₐₓ = β⁻⁶ + β⁻⁷).
- `T0pi_F_core_interference_probe.lean` — F-core digital characterization,
  interference gap β⁻³, F13 witness with exhaustive no-c3/no-c5 checks.
- `T0pi_pure_core_algebra_probe.lean` — pure-core limit package: `cmul`
  commutativity, β⁷ injectivity, ∀-s interference, general-width digit
  decomposition, algebraic bridge.
- `T0pi_seed_collision_shift_probe.lean` — seed chain
  *r*ₙ = β²*r*ₙ₋₂ − 2, collision identity β⁷*h*″ = β⁵*h*′ − β², window
  translation invariance.
- `T0pi_c_group_closed_form_probe.lean` — C-group certificate closed forms.
- `T0pi_b1_composite_probe.lean` — B1 composite closure, image-intersection
  criteria.
- `T0pi_d3_residual_probe.lean` — D3 residual identity, classification up to
  an explicit β⁻⁵ shift.
- `T0pi_c5_recurrence_probe.lean` — C-5 eighth-order recurrence and its
  characteristic factorization.
- `T0pi_zbeta_no_zero_divisor_probe.lean` — ℤ[β] has no zero divisors
  (mod-2 reduction to 𝔽₈ + infinite descent), cancellation, norm anisotropy.
- `T0pi_swap_chain_a2_probe.lean`, `..._a3_...`, `..._a4_...` — borrow-chain
  continuations for *a* = 2, 3, 4 (8/16/32 chains, 10/22/60 completions as
  exact integer identities, N-independence).
- `T0pi_borrow_general_a_pilot.lean`, `T0pi_borrow_general_a_lemma.lean` —
  general-*a* borrow-chain layer spectrum, pruning necessity, top-pair forcing.

Scripts and records:

- `verify.sh` — compiles the pure-core files in order and prints the axiom
  dependencies of the main theorems; attempts `T0pi_gap.lean` and reports
  SKIP if Mathlib is not on `LEAN_PATH`.
- `seamless_validator.py`, `verify_maxgap.py` — numeric / exact-rational
  cross-checks of the seam criterion and the max-gap law.
- `audit/` — `AUDIT.md` (revision-2 audit notes), pre-registration,
  per-round compile receipts, kernel replay receipts, batch driver.
- `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` — Lake project
  description (Lean 4.36.0); not required for the `lean`-by-file workflow.

## Build

Any recent Lean 4 toolchain works (verified on **Lean 4.36.0**). No Mathlib is
needed for the pure-core files:

```bash
cd seam
./verify.sh
```

or file by file:

```bash
lean T0pi_IIIa.lean        # no output = compiles clean
lean T0pi_general_b.lean
```

Expected axiom audit for the core theorems:

```
'third_digit_unique' depends on axioms: [propext]
'cover_iff_two'      depends on axioms: [propext, Quot.sound]
'seam_iff_arith'     depends on axioms: [propext, Quot.sound]
'arith_seamless'     depends on axioms: [propext, Quot.sound]
'third_digit_seam'   depends on axioms: [propext, Quot.sound]
```

## Main results (summary table)

| Statement | File | Content |
|---|---|---|
| `third_digit_unique` / `cover_iff_two` | `T0pi_IIIa.lean` | base 3, digit set {0, 1, *v*}: seamless covering of [0, *v*/2] forces *v* = 2 |
| `seam_iff_arith` | `T0pi_general_b.lean` | any base *b* ≥ 2: seamless ⟺ digit set is an arithmetic progression |
| `arith_seamless` | `T0pi_general_b.lean` | sanity: arithmetic digit sets are seamless |
| `third_digit_seam` | `T0pi_general_b.lean` | *b* = 3 bridge to `T0pi_IIIa.lean` |
| `nogap_arith` / `nooverlap_arith` | `T0pi_one_sided_probe.lean` | one-sided no-gap (resp. no-overlap) alone forces an arithmetic progression |
| `exact_seams_trans` | `T0pi_one_sided_probe.lean` | if all but one seam is exact, the last seam is exact too |
| `defect_classify_Z` | `T0pi_defect_classification_probe.lean` | defect vector realizable over ℤ ⟺ Σδ = 0 and pairwise congruent mod (*b* − 1) |
| `defect_realize_Q` | `T0pi_defect_classification_probe.lean` | over ℚ, Σδ = 0 suffices |
| `b_minus_2_forces_arith` / `two_defects_realize` | `T0pi_defect_classification_probe.lean` | exactly *b* − 2 exact seams force an AP; any two seams can be the only inexact ones (sharp) |
| `gap_le` / `gap_attain` | `T0pi_redundancy_seam_probe.lean` | deficient consecutive digit sets: max-gap of *Sₙ* equals (1 − *T*ₙ₋₁)/*β* (bound + attainment); limit law (*β* − 1 − *m*)/(*β*(*β* − 1)) |
| `gap_total_formula` / `gap_zero_iff` / `seamless_iff_sqrt2` / `seam_cond_iff` | `T0pi_gap.lean` | gap formula *g*(*s*) = |*s*² − 2|/(6*s*); seamless iff *s* = √2 |
| `permanent_gap` / `two_mem` | `T0pi_permanent_gap_probe.lean` | permanent-gap criterion for the Erdős–Joó–Komornik spectrum; β = 2 witness |

## Known limitations

- The scale-law statement for the Z₃ clock finite-size scaling in `gap/` is
  **not** formalized here; only the finite group skeleton is.
- `T0pi_gap.lean` requires Mathlib; `verify.sh` skips it when Mathlib is not
  resolvable and prints an explicit SKIP line.
- The general-*a* borrow-chain program (`a` ≥ 2) is partially formalized:
  the *a* = 2, 3, 4 continuations are complete as finite computations; the
  general-*a* layer spectrum and top-pair forcing are proved, the full
  induction is not.
- Proof-term exports of the kernel replay are not included (size); the
  receipts are.

## License

MIT OR Apache-2.0 — see `../LICENSE-MIT` and `../LICENSE-APACHE`.
