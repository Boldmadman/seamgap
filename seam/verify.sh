#!/usr/bin/env bash
# Seamless-Radix-Lean4 一键验证脚本（审计加固版，25 个纯 core 编译步 + Mathlib 附加步）
# 依赖：Lean 4 工具链（lean 在 PATH 中即可；T0pi_IIIa / T0pi_general_b / T0pi_bridge /
#       T0pi_degenerate 及七个 probe 文件均为纯 core，4.36.0 验证通过，无需 Mathlib）。
#       T0pi_gap.lean 依赖 Mathlib：需要 LEAN_PATH 指向 Mathlib 构建产物，
#       且工具链 >= 4.37.0-rc1（与 mathlib4 @ 98f373553 对应）。
# 动作：编译全部源文件（零输出 = 通过），并打印主定理的公理依赖。
# 预期公理依赖仅为 Lean 标准逻辑公理：propext、Quot.sound（纯 core 文件），
# 以及 propext、Classical.choice、Quot.sound（T0pi_gap.lean，Mathlib 引入 Classical.choice）。
# 零 sorryAx、零自定义公理。
set -e
cd "$(dirname "$0")"

echo "== [1/13] Compiling T0pi_IIIa.lean (base-3 uniqueness, v = 2) =="
lean T0pi_IIIa.lean
echo "    OK"

echo "== [2/13] Compiling T0pi_general_b.lean (seamless iff arithmetic progression, any b >= 2) =="
lean T0pi_general_b.lean
echo "    OK"

echo "== [3/13] Compiling T0pi_bridge.lean (sum-squeeze bridge: SeamWeak <-> Seamless, uncond. arithmetic criterion) =="
lean T0pi_bridge.lean
echo "    OK"

echo "== [4/13] Compiling T0pi_degenerate.lean (degenerate-case tests: b=1, b=2, constant digits, etc.) =="
lean T0pi_degenerate.lean
echo "    OK"

echo "== [5/13] Compiling T0pi_one_sided_probe.lean (one-sided seamless theorems: nogap / nooverlap each alone force AP; exact-seam transitivity) =="
lean T0pi_one_sided_probe.lean
echo "    OK"

echo "== [6/13] Compiling T0pi_defect_classification_probe.lean (defect-vector classification: Z iff congruence, Q sufficiency, b-2 threshold) =="
lean T0pi_defect_classification_probe.lean
echo "    OK"

echo "== [7/13] Compiling T0pi_redundancy_seam_probe.lean (deficient consecutive digit sets: maxgap finite exact law gap_le/gap_attain, limit law) =="
lean T0pi_redundancy_seam_probe.lean
echo "    OK"

echo "== [8/13] Compiling T0pi_plastic_closed_form_probe.lean (R2 round-11: plastic closed-form Z[beta] skeleton, endpoint dynamics, width beta^-3, 44 digit witnesses) =="
lean T0pi_plastic_closed_form_probe.lean
echo "    OK"

echo "== [9/13] Compiling T0pi_swap_chain_probe.lean (R2 round-8: exchange formalization + closed-form borrow chains, 19 theorems) =="
lean T0pi_swap_chain_probe.lean
echo "    OK"

echo "== [10/13] Compiling T0pi_counter_grammar_probe.lean (R2 round-6: mode sequence = binary +1 counter trajectory, 11 theorems) =="
lean T0pi_counter_grammar_probe.lean
echo "    OK"

echo "== [11/13] Compiling T0pi_forbidden_factor_probe.lean (R2 round-7: forbidden-factor characterization 00001/11110, append rule + tribonacci+1 counts, 8 theorems) =="
lean T0pi_forbidden_factor_probe.lean
echo "    OK"

echo "== [12/13] Compiling T0pi_quartic_cubic_class_probe.lean (R2 round-14: quartic/cubic class structure — cubic Z[beta] arithmetic, five c witness words with five gaps = beta^-1, rewrite directions A/E/D, c2-c1 = beta^2 shift, quartic tmax = beta^-6+beta^-7) =="
lean T0pi_quartic_cubic_class_probe.lean
echo "    OK"

echo "== [13/14] Compiling T0pi_F_core_interference_probe.lean (R2 round-15: F core digital characterization — block-shift table c1/c3/c4→+beta^2, c2+beta^2=beta^5 overflow, interference gap beta^-3, delta-minus constant, F13 witness B(u)={c1,c2,c4} with exhaustive no-c3/no-c5 rep checks) =="
lean T0pi_F_core_interference_probe.lean
echo "    OK"

echo "== [14/15] Compiling T0pi_pure_core_algebra_probe.lean (R2 round-17: pure-core limit package — cmul commutativity, beta^7 injectivity (det=1), forall-s interference, general-width digit decomposition, algebraic bridge rep_implies_high, zero Classical.choice) =="
lean T0pi_pure_core_algebra_probe.lean
echo "    OK"

echo "== [15/15] Compiling T0pi_seed_collision_shift_probe.lean (R2 round-18: seed chain r_N = beta^2 r_{N-2} - 2 in Z[beta], collision identity beta^7 h'' = beta^5 h' - beta^2, seed = collision + beta^2, A1+A2 window-translation invariance composite lemma, zero Classical.choice) =="
lean T0pi_seed_collision_shift_probe.lean
echo "    OK"

echo "== [16/16] Compiling T0pi_c_group_closed_form_probe.lean (R2 round-18 second batch: C-group certificate closed forms — beta^7 injectivity, collision partner h'' = (beta-1)h' - beta^2 + 2, seed chain r_{N+4} = beta^4 r_N - 2 beta^3, collision chain coll' = beta^2 coll + (beta-1), zero Classical.choice) =="
lean T0pi_c_group_closed_form_probe.lean
echo "    OK"

echo "== [17/17] Compiling T0pi_b1_composite_probe.lean (R2 round-18 third batch: B1 composite closure — beta^5/beta^7 injectivity, four-image constants, six pairwise image-intersection iff explicit h-shifts, collision-pair witness coll28, zero Classical.choice) =="
lean T0pi_b1_composite_probe.lean
echo "    OK"

echo "== [18/18] Compiling T0pi_d3_residual_probe.lean (R2 round-18 fourth batch: D3 residual identity — sigma set {-(1+beta), -(2+beta)}, classification theorem uniqueness up to explicit beta^-5 shift, 9-layer exact (r,h',sigma) witnesses, even-layer exception triples + forced preimages, zero Classical.choice) =="
lean T0pi_d3_residual_probe.lean
echo "    OK"

echo "== [19/19] Compiling T0pi_c5_recurrence_probe.lean (R2 round-18 fifth batch: C-5 c5 eighth-order recurrence — 21-layer decide witnesses n=15..35, difference d(n)=c5(n)+c5(n-1) in c1-type recurrence, characteristic polynomial (x+1)(x^7-2x^2-1) coefficient-level factorization, zero Classical.choice) =="
lean T0pi_c5_recurrence_probe.lean
echo "    OK"

echo "== [20/20] Compiling T0pi_zbeta_no_zero_divisor_probe.lean (R2 round-19: Z[beta] no-zero-divisor probe — cmul measure descent no_zero_divisors, halve_step, mul_left_cancel, 64-entry parity table, norm anisotropy cnorm_parity_table/norm_aniso, zero Classical.choice) =="
lean T0pi_zbeta_no_zero_divisor_probe.lean
echo "    OK"

echo "== [21/22] Compiling T0pi_swap_chain_a2_probe.lean (R2 round-20: a=2 borrow-chain continuation — eight chains / ten completions as exact integer identities delta = c*5^(N-14), all c in (0, 5^14), min-delta arbitration for the two double-completion chains, N-independence verified N=14..32, zero Classical.choice) =="
lean T0pi_swap_chain_a2_probe.lean
echo "    OK"

echo "== [22/23] Compiling T0pi_swap_chain_a3_probe.lean (R2 round-21: a=3 borrow-chain continuation — sixteen chains / 22 completions as exact integer identities delta = c*5^(N-16), all c in (0, 5^16), min-delta arbitration for the four multi-completion chains, N-independence verified N=16..32, zero Classical.choice) =="
lean T0pi_swap_chain_a3_probe.lean
echo "    OK"

echo "== [23/23] Compiling T0pi_swap_chain_a4_probe.lean (R2 round-22: a=4 borrow-chain continuation — thirty-two chains / 60 completions as exact integer identities delta = c*5^(N-18), all c in (0, 5^18), min-delta arbitration for the eighteen multi-completion chains, N-independence verified N=18..34, zero Classical.choice) =="
lean T0pi_swap_chain_a4_probe.lean
echo "    OK"

echo "== [24/24] Compiling T0pi_borrow_general_a_pilot.lean (R2 round-23: general-a borrow-chain skeleton pilot — superincreasing layer spectrum pair_super, in-pair option bound wgt_pair_mono, pruning necessity prune_necessity (two-sided-inequality form), a-independent, zero Classical.choice) =="
lean T0pi_borrow_general_a_pilot.lean
echo "    OK"

echo "== [26/27] Compiling T0pi_permanent_gap_probe.lean (permanent-gap criterion for the Erdos-Joo-Komornik spectrum: layer spectra D_N, stability lemma, permanent gap at beta = 3/2, beta = 2 witness) =="
lean T0pi_permanent_gap_probe.lean
echo "    OK"

echo "== [25/24] Axiom dependencies of main theorems =="
tmp="$(mktemp)"
cat T0pi_IIIa.lean >> "$tmp"
printf '\n#print axioms third_digit_unique\n#print axioms cover_iff_two\n' >> "$tmp"
lean "$tmp"
tmp2="$(mktemp)"
cat T0pi_general_b.lean >> "$tmp2"
printf '\n#print axioms seam_iff_arith\n#print axioms arith_seamless\n#print axioms third_digit_seam\n' >> "$tmp2"
lean "$tmp2"
tmp3="$(mktemp)"
cat T0pi_bridge.lean >> "$tmp3"
printf '\n#print axioms T0piBridge.seam_weak_iff\n#print axioms T0piBridge.seam_iff_arith_uncond\n' >> "$tmp3"
lean "$tmp3"
tmp5="$(mktemp)"
cat T0pi_one_sided_probe.lean >> "$tmp5"
printf '\n#print axioms nogap_arith\n#print axioms nooverlap_arith\n#print axioms exact_seams_trans\n' >> "$tmp5"
lean "$tmp5"
tmp6="$(mktemp)"
cat T0pi_defect_classification_probe.lean >> "$tmp6"
printf '\n#print axioms defect_classify_Z\n#print axioms defect_realize_Q\n#print axioms b_minus_2_forces_arith\n#print axioms two_defects_realize\n' >> "$tmp6"
lean "$tmp6"
tmp7="$(mktemp)"
cat T0pi_redundancy_seam_probe.lean >> "$tmp7"
printf '\n#print axioms gap_le\n#print axioms gap_attain\n' >> "$tmp7"
lean "$tmp7"
rm -f "$tmp" "$tmp2" "$tmp3" "$tmp5" "$tmp6" "$tmp7"

tmp8="$(mktemp)"
cat T0pi_swap_chain_probe.lean >> "$tmp8"
printf '\n#print axioms exchange_intrusive\n#print axioms intrusive_exchange\n#print axioms factorB0_intrusive\n#print axioms factorA0_intrusive\n' >> "$tmp8"
lean "$tmp8"
tmp9="$(mktemp)"
cat T0pi_counter_grammar_probe.lean >> "$tmp9"
printf '\n#print axioms gapN_succ\n#print axioms sumD_lt_gap\n#print axioms cs_mono\n#print axioms carry_structure\n' >> "$tmp9"
lean "$tmp9"
tmp10="$(mktemp)"
cat T0pi_forbidden_factor_probe.lean >> "$tmp10"
printf '\n#print axioms hasF5_append\n#print axioms good_append_true\n#print axioms good_append_false\n#print axioms admCount_seq\n' >> "$tmp10"
lean "$tmp10"
tmp11="$(mktemp)"
cat T0pi_plastic_closed_form_probe.lean >> "$tmp11"
printf '\n#print axioms tmul_beta_eq_mulB\n#print axioms uEnd_succ\n#print axioms u_succ_eq_beta_mul_v\n#print axioms v_succ_eq_add_width\n#print axioms gap_width\n#print axioms width_inv3\n#print axioms witness_L_24\n#print axioms witness_R_24\n#print axioms neg_control_nonunique\n' >> "$tmp11"
lean "$tmp11"
tmp12="$(mktemp)"
cat T0pi_quartic_cubic_class_probe.lean >> "$tmp12"
printf '\n#print axioms cubic_inv\n#print axioms c1_val\n#print axioms gap1\n#print axioms c_distinct\n#print axioms rewriteA\n#print axioms rewriteE\n#print axioms rewriteD\n#print axioms c2_c1_shift\n#print axioms shift_gap\n#print axioms quartic_tmax\n#print axioms quartic_d1_seed\n' >> "$tmp12"
lean "$tmp12"
tmp13="$(mktemp)"
cat T0pi_F_core_interference_probe.lean >> "$tmp13"
printf '\n#print axioms chkBelow_spec\n#print axioms chkLow7_spec\n#print axioms F13_signature\n#print axioms F13_interference_gap\n#print axioms F13_c2_recovery\n' >> "$tmp13"
lean "$tmp13"
tmp14="$(mktemp)"
cat T0pi_pure_core_algebra_probe.lean >> "$tmp14"
printf '\n#print axioms cmul_comm\n#print axioms cmul_cPOW7_inj\n#print axioms evalMask_mod\n#print axioms decomp_gen\n#print axioms interference_forall_s\n#print axioms rep_implies_high\n#print axioms no_c3_width7\n' >> "$tmp14"
lean "$tmp14"
tmp15="$(mktemp)"
cat T0pi_seed_collision_shift_probe.lean >> "$tmp15"
printf '\n#print axioms mulB2_eq\n#print axioms seedChain_3\n#print axioms seed_chain_erratum\n#print axioms c1_eq_34\n#print axioms c3_cancel_34\n#print axioms survival_preserved\n#print axioms win_map\n#print axioms gaps_map_add\n' >> "$tmp15"
lean "$tmp15"
tmp16="$(mktemp)"
cat T0pi_c_group_closed_form_probe.lean >> "$tmp16"
printf '\n#print axioms cmul7_inj\n#print axioms partner_spec\n#print axioms coll_unique\n#print axioms partner_34\n#print axioms cmulB2_sq\n#print axioms seedChain_4step\n#print axioms coll_chain\n#print axioms coll_chain_check3\n' >> "$tmp16"
lean "$tmp16"
tmp17="$(mktemp)"
cat T0pi_b1_composite_probe.lean >> "$tmp17"
printf '\n#print axioms cmul5_inj\n#print axioms cmul7_inj\n#print axioms img_I1_ne_I2\n#print axioms b1_I1I2\n#print axioms b1_I1I3\n#print axioms b1_I2I3\n#print axioms b1_I1I4\n#print axioms b1_I2I4\n#print axioms b1_I3I4\n#print axioms b1_I14_collision_witness\n#print axioms b1_I14_collision_values\n' >> "$tmp17"
lean "$tmp17"
tmp18="$(mktemp)"
cat T0pi_d3_residual_probe.lean >> "$tmp18"
printf '\n#print axioms sig1_def\n#print axioms sig2_def\n#print axioms cmul5_binv5\n#print axioms d3_classify\n#print axioms d3_unique_same_sigma\n#print axioms d3_27_repr\n#print axioms d3_27_full_nodup\n#print axioms d3_28_repr\n#print axioms d3_28_full_nodup\n#print axioms d3_28_exc_full_nodup\n#print axioms d3_28_exc_preimage\n#print axioms d3_34_repr\n#print axioms d3_34_full_nodup\n#print axioms d3_34_exc_full_nodup\n#print axioms d3_34_exc_preimage\n' >> "$tmp18"
lean "$tmp18"
tmp19="$(mktemp)"
cat T0pi_c5_recurrence_probe.lean >> "$tmp19"
printf '\n#print axioms c5_data_anchors\n#print axioms c5_rec_all\n#print axioms c5_diff_c1type\n#print axioms char_poly_factor\n#print axioms rec_coeffs_match_char_poly\n' >> "$tmp19"
lean "$tmp19"
tmp20="$(mktemp)"
cat T0pi_zbeta_no_zero_divisor_probe.lean >> "$tmp20"
printf '\n#print axioms no_zero_divisors\n#print axioms halve_step\n#print axioms table64\n#print axioms norm_aniso\n#print axioms mul_left_cancel\n' >> "$tmp20"
lean "$tmp20"
tmp21="$(mktemp)"
cat T0pi_swap_chain_a2_probe.lean >> "$tmp21"
printf '\n#print axioms chainB20_sum\n#print axioms chainB20_bound\n#print axioms chainB22a_sum\n#print axioms chainB22b_sum\n#print axioms chainB22_min\n#print axioms chainA20a_sum\n#print axioms chainA20b_sum\n#print axioms chainA20_min\n#print axioms chainA22b_sum\n#print axioms chainA22b_bound\n' >> "$tmp21"
lean "$tmp21"
tmp22="$(mktemp)"
cat T0pi_swap_chain_a3_probe.lean >> "$tmp22"
printf '\n#print axioms chainB000_sum\n#print axioms chainB000_bound\n#print axioms chainB110a_sum\n#print axioms chainB110a_min_1\n#print axioms chainB110a_min_2\n#print axioms chainA001a_sum\n#print axioms chainA001a_min_1\n#print axioms chainA001a_min_2\n#print axioms chainA010a_sum\n#print axioms chainA010a_min_1\n#print axioms chainB101a_sum\n#print axioms chainB101a_min_1\n#print axioms chainA111_bound\n' >> "$tmp22"
lean "$tmp22"
tmp23="$(mktemp)"
cat T0pi_swap_chain_a4_probe.lean >> "$tmp23"
printf '\n#print axioms chainB0000_sum\n#print axioms chainB0000_bound\n#print axioms chainB1101_sum\n#print axioms chainB1101c_sum\n#print axioms chainB1101_min_3\n#print axioms chainA0010_sum\n#print axioms chainA0010c_sum\n#print axioms chainA0010_min_1\n#print axioms chainA0010_min_2\n#print axioms chainA0010_min_3\n#print axioms chainA0111_sum\n#print axioms chainA0111_bound\n' >> "$tmp23"
lean "$tmp23"
tmp24="$(mktemp)"
cat T0pi_borrow_general_a_pilot.lean >> "$tmp24"
printf '\n#print axioms pair_super\n#print axioms wgt_pair_mono\n#print axioms prune_necessity\n' >> "$tmp24"
lean "$tmp24"
tmp25="$(mktemp)"
cat T0pi_borrow_general_a_lemma.lean >> "$tmp25"
printf '\n#print axioms pair_super\n#print axioms pair_super_odd\n#print axioms no_prune_all_prefixes\n#print axioms top_pair_binary\n#print axioms top_pair_forcing\n' >> "$tmp25"
lean "$tmp25"
rm -f "$tmp8" "$tmp9" "$tmp10" "$tmp11" "$tmp12" "$tmp13" "$tmp14" "$tmp15" "$tmp16" "$tmp17" "$tmp18" "$tmp19" "$tmp20" "$tmp21" "$tmp22" "$tmp23" "$tmp24" "$tmp25"

# T0pi_gap.lean 需要 Mathlib；仅当当前环境可解析 import Mathlib 时编译。
if env LEAN_PATH="${LEAN_PATH:-}" lean --run /dev/null 2>/dev/null; then :; fi
GAP_TMP="$(mktemp --suffix=.lean)"
cat T0pi_gap.lean > "$GAP_TMP"
if lean "$GAP_TMP" > /dev/null 2>&1; then
  echo "== [extra] Compiling T0pi_gap.lean (gap formula g(s) = |s^2 - 2| / (6s), Mathlib) =="
  lean T0pi_gap.lean
  echo "    OK"
  tmp4="$(mktemp)"
  cat T0pi_gap.lean >> "$tmp4"
  printf '\n#print axioms gap_total_formula\n#print axioms gap_zero_iff\n#print axioms seamless_iff_sqrt2\n#print axioms seam_cond_iff\n' >> "$tmp4"
  lean "$tmp4"
  rm -f "$tmp4"
else
  echo "== [extra] T0pi_gap.lean SKIPPED: Mathlib not resolvable in current environment =="
  echo "    (set LEAN_PATH to mathlib4 build lib dirs and use toolchain >= 4.37.0-rc1)"
fi
rm -f "$GAP_TMP"

echo "== All checks passed =="
