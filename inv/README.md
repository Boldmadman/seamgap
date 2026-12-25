# τ0π five invariants — Lean 4 formalization

Author: **Boldmadman**

Machine-checked statements of the τ0π invariants: a three-state algebra on
{0, τ, π} with addition mod 3, the closure / invertibility / change-of-base
identities, the IV-2 jump-rule stability package, the VI-1 duality theorem,
and the D.1 / D.3–D.4 / V-b kernels.

Lean 4.36.0, **zero `sorry`**, zero custom axioms, no `native_decide`.
The four pure-core files need no Mathlib; `T0pi_sweep_p2.lean` is the
real-number layer and requires Mathlib.

## Files

| File | Theorems | Content |
|---|---|---|
| `T0pi_invariants.lean` | 11 | III-a restated inline (base-3 uniqueness, `v = 2`); **I-1** closure of `tadd` on ℤ and of `oplus` on {0, τ, π}; **II-1** unique inverse, order-3 cyclic group (`tau_order_three`); **V-a** change-of-base identity `H₃ = H₂ / log₂3` carried in ℚ (log values abstract) |
| `T0pi_iv2.lean` | 13 | **IV-2** jump rule `k = clamp(round(64 / PPL), 2, 16)`: boundedness, monotonicity, upper/lower saturation, the duality `k · PPL ≈ 64` (`kmap_dual`), and the chain `dual_chain` |
| `T0pi_dual.lean` | 31 | **VI-1** duality: for **any** bijection σ, the conjugate dual `a ⊕_σ b = σ⁻¹(σ(a) ⊕ σ(b))` is an abelian group of exponent 3 with the mod-3 reading; τ is the unique order-3 element up to naming (`conj_tau_id_iff`); associativity of naive / input duals forces σ to be a translation (`naive_translation_of_assoc`, `in_translation_of_assoc`); explicit witnesses that involutive σ break associativity |
| `T0pi_sweep_p1.lean` | 15 | **P1 kernels** over ℚ: D.1 count existence/uniqueness, monotonicity and `O(1)` tightness; D.3–D.4 algebraic shadow of the arccos criterion (branch uniqueness, sign flip); V-b relabelling invariance of the weighted sum (`semMeasure_relabel`) |
| `T0pi_sweep_p2.lean` | 8 | **P2 real layer** (Mathlib): unit-circle existence, `cos ∘ arccos = id`, arccos range and antitonicity, real-valued count, Finset relabelling invariance |

## Status of the invariants

- **I-1** closure — proved (`tadd_closed`, `oplus_rep`).
- **II-1** invertibility and order 3 — proved (`inv_exists_unique`, `tau_order_three`).
- **III-a** base-3 uniqueness `v = 2` — proved, restated inline so the file is
  self-contained (the standalone version is in `../seam/T0pi_IIIa.lean`).
- **III-b** model-independent uniqueness — **refuted** by a counterexample
  (balanced ternary {−1, 0, +1}), so it is not formalized; the counterexample
  is the record.
- **IV-1** stability conjecture — **not supported** by the numerical test of
  2026-11-24 (empirical counterexample on a specific model, not a formal
  construction); it is therefore not in Lean. An abstract counterexample
  (hole-free alphabet + contraction step + divergent distribution) would
  reopen the formal question.
- **IV-2** jump-rule stability — proved (`T0pi_iv2.lean`).
- **V-a** change of base — proved in ℚ with abstract log values
  (`entropy_change_of_base`).
- **V-b** semantic information conservation — finite relabelling form proved
  (`semMeasure_relabel`, `semMeasure_relabel_real`); a general semantic
  measure is not available, so the general statement stays informal.
- **VI-1** duality — proved for arbitrary bijections (`T0pi_dual.lean`).

## Axioms

Every theorem depends only on Lean's standard axioms
`propext`, `Quot.sound` and (where the rational / real arithmetic is
involved) `Classical.choice`; no `sorryAx`, no custom axioms. The
concrete status per file:

- `T0pi_dual.lean`: 26 of the 31 theorems are axiom-free; the other 5
  (including `VI_1_conjugate_duality`) use `propext` only.
- `T0pi_invariants.lean`: `third_digit_unique` uses `propext`,
  `cover_iff_two` uses `propext` + `Quot.sound`; the ℚ-arithmetic theorems
  (`tadd_closed`, `entropy_change_of_base`) additionally use
  `Classical.choice`.
- `T0pi_iv2.lean`, `T0pi_sweep_p1.lean`: `propext`, `Classical.choice`,
  `Quot.sound` (via the ℚ arithmetic).
- `T0pi_sweep_p2.lean`: Mathlib file; `Classical.choice` enters through the
  Mathlib real-number layer.

## Verify

```bash
cd inv
./verify.sh          # compiles the 4 pure-core files, prints axioms; skips p2 without Mathlib
```

or file by file:

```bash
lean T0pi_invariants.lean
lean T0pi_iv2.lean
lean T0pi_dual.lean
lean T0pi_sweep_p1.lean
```

`T0pi_sweep_p2.lean` was checked with mathlib4 @ 98f373553 on Lean
4.37.0-rc1 (`LEAN_PATH` pointing at the build libs).

## License

Same as the repository: MIT OR Apache-2.0 (see `../LICENSE-MIT`,
`../LICENSE-APACHE`).
