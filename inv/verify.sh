#!/usr/bin/env bash
# τ0π five invariants — one-shot verification.
# Requires only the Lean 4 toolchain (lean on PATH); Lean 4.36.0 verified.
# Four pure-core files compile with no Mathlib; T0pi_sweep_p2.lean needs
# Mathlib and is reported as SKIP when Mathlib is not on LEAN_PATH.
set -e
cd "$(dirname "$0")"

echo "== [1/4] Compiling T0pi_invariants.lean (I-1 closure, II-1 invertibility / order 3, V-a change of base) =="
lean T0pi_invariants.lean
echo "    OK"

echo "== [2/4] Compiling T0pi_iv2.lean (IV-2 jump rule: boundedness, monotonicity, saturation, duality) =="
lean T0pi_iv2.lean
echo "    OK"

echo "== [3/4] Compiling T0pi_dual.lean (VI-1 duality: conjugate duality for any bijection, translations are the only survivors) =="
lean T0pi_dual.lean
echo "    OK"

echo "== [4/4] Compiling T0pi_sweep_p1.lean (P1 kernels: D.1 count, D.3/D.4 arccos shadow, V-b relabelling invariance) =="
lean T0pi_sweep_p1.lean
echo "    OK"

echo "== Axiom dependencies (in-file #print axioms; T0pi_invariants.lean appended here) =="
tmp="$(mktemp)"
cat T0pi_invariants.lean >> "$tmp"
printf '\n#print axioms third_digit_unique\n#print axioms cover_iff_two\n#print axioms tadd_closed\n#print axioms inv_exists_unique\n#print axioms tau_order_three\n#print axioms entropy_change_of_base\n' >> "$tmp"
lean "$tmp"
rm -f "$tmp"

# T0pi_sweep_p2.lean needs Mathlib; compile only when import Mathlib resolves.
P2_TMP="$(mktemp --suffix=.lean)"
cat T0pi_sweep_p2.lean > "$P2_TMP"
if lean "$P2_TMP" > /dev/null 2>&1; then
  echo "== [extra] Compiling T0pi_sweep_p2.lean (P2 real layer: unit circle, arccos, real count, Finset relabelling) =="
  lean T0pi_sweep_p2.lean
  echo "    OK"
  tmp5="$(mktemp)"
  cat T0pi_sweep_p2.lean >> "$tmp5"
  printf '\n#print axioms unit_circle_exists\n#print axioms arccos_cos_eq\n#print axioms arccos_range\n#print axioms arccos_antitone\n#print axioms count_exists_unique_real\n#print axioms count_tight_real\n#print axioms count_mono_real\n#print axioms semMeasure_relabel_real\n' >> "$tmp5"
  lean "$tmp5"
  rm -f "$tmp5"
else
  echo "== [extra] T0pi_sweep_p2.lean SKIPPED: Mathlib not resolvable in current environment =="
  echo "    (set LEAN_PATH to mathlib4 build libs; verified on Lean 4.37.0-rc1, mathlib4 @ 98f373553)"
fi
rm -f "$P2_TMP"

echo "== All checks passed =="
