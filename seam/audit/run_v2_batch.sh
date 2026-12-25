#!/bin/bash
# v2 口径批量重放：逐模块 leanexport + lake check --paranoid
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export PATH=$ELAN_HOME/bin:$PATH

export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/.lake/build/lib/lean"

REPO=$(cd "$(dirname "$0")/.." && pwd)
cd "$REPO" || exit 1
mkdir -p audit/v2_exports audit/v2_receipts
rm -f /tmp/v2_results.txt

MODULES="T0pi_F_core_interference_probe T0pi_IIIa T0pi_b1_composite_probe T0pi_borrow_general_a_lemma T0pi_borrow_general_a_pilot T0pi_bridge T0pi_c5_recurrence_probe T0pi_c_group_closed_form_probe T0pi_counter_grammar_probe T0pi_d3_residual_probe T0pi_defect_classification_probe T0pi_degenerate T0pi_forbidden_factor_probe T0pi_general_b T0pi_limit_eps T0pi_one_sided_probe T0pi_permanent_gap_probe T0pi_plastic_closed_form_probe T0pi_pure_core_algebra_probe T0pi_quartic_cubic_class_probe T0pi_redundancy_seam_probe T0pi_seed_collision_shift_probe T0pi_swap_chain_a2_probe T0pi_swap_chain_a3_probe T0pi_swap_chain_a4_probe T0pi_swap_chain_probe T0pi_zbeta_no_zero_divisor_probe"

for m in $MODULES; do
  f="$REPO/$m.lean"
  decls=$(grep -oE "^(def|theorem|abbrev|instance|class|structure|inductive|opaque) [a-zA-Z_][a-zA-Z0-9_']*" "$f" | awk '{print $2}')
  n=$(echo "$decls" | grep -c . )
  echo "=== $m (decls=$n) $(date +%H:%M:%S) ==="
  leanexport "$m" -- $decls > "audit/v2_exports/$m.ndjson" 2> "audit/v2_exports/$m.export.err"
  el=$(wc -l < "audit/v2_exports/$m.ndjson")
  if lake check --from-export "audit/v2_exports/$m.ndjson" --paranoid --inadvisably-no-sandbox > "audit/v2_receipts/$m.txt" 2>&1; then
    st=PASS
  else
    st=FAIL
  fi
  ax=$(grep -o "Uses axioms:.*" "audit/v2_receipts/$m.txt" | head -1)
  echo "$m $st export_lines=$el decls=$n $ax" >> /tmp/v2_results.txt
done
echo "ALL_DONE"
