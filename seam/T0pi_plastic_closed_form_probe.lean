/-! ### 探针四：plastic 闭式的 ℤ[β] 代数骨架（R2 第十轮 Lean 化）

对应 plastic_closed_form.py：plastic 数 β（x³−x−1 实根，β³=β+1）下层 N 的
唯一最大 gap 恰为 (β^{N+1}−β², β^{N+1}−β)，宽度 β²−β = β^{−3}（由 β⁵−β⁴=1）。

本探针在 ℤ[β] 三元组算术（β³=β+1 规约）内形式化代数骨架：
1. Triple = (c0,c1,c2) 表示 c0+c1β+c2β²；tadd/tsub 分量式，tmul 按 β³=β+1 规约；
2. mulB：乘 β 的分量式（β·(c0+c1β+c2β²) = c2+(c0+c2)β+c1β²）；
3. POW n = β^n；uEnd N = β^{N+1}−β²，vEnd N = β^{N+1}−β；
4. 端点动力学：u_{N+1} = β·v_N（数字左移），v_{N+1} = u_{N+1} + (β²−β)，
   gap 宽度恒为 β²−β；
5. 宽度 = β^{−3}：β³·(β²−β) = 1；β⁵−β⁴ = 1；
6. 44 条端点数字见证（N=3..24，小端数字词 evalW = 子集和恒等式），
   逐一 decide 验证 L=β^{N+1}−β² 与 R=β^{N+1}−β 均为 {β^0..β^N} 子集和；
7. 阴性对照：β³ = β+1 的表示不唯一（[00010] 与 [11000] 同值），
   故最大 gap 端点须取 lex-max 规范词，唯一性陈述不在本骨架内。

解析侧（区间空性、tmax 数值）依赖 mpf + Pisot 刚性下界，留在 Python 原型，
Lean 只做 ℤ[β] 精确代数。 -/

/-! ### 一、ℤ[β] 三元组算术 -/

/-- ℤ[β] 三元组：(c0, c1, c2) 表示 c0 + c1·β + c2·β²，其中 β³ = β+1。 -/
abbrev Triple := Int × Int × Int

/-- 分量式加法。 -/
def tadd (a b : Triple) : Triple := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- 分量式减法。 -/
def tsub (a b : Triple) : Triple := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

/-- 乘法按 β³ = β+1、β⁴ = β+β² 规约：
c0 = a0b0+a1b2+a2b1；c1 = a0b1+a1b0+a1b2+a2b1+a2b2；c2 = a0b2+a1b1+a2b0+a2b2。 -/
def tmul (a b : Triple) : Triple :=
  (a.1 * b.1 + a.2.1 * b.2.2 + a.2.2 * b.2.1,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.1 * b.2.2 + a.2.2 * b.2.1 + a.2.2 * b.2.2,
   a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1 + a.2.2 * b.2.2)

def ONE : Triple := (1, 0, 0)
def ZERO : Triple := (0, 0, 0)
def BETA : Triple := (0, 1, 0)

/-- 乘 β：β·(c0+c1β+c2β²) = c2 + (c0+c2)β + c1β²。 -/
def mulB (x : Triple) : Triple := (x.2.2, x.1 + x.2.2, x.2.1)

/-- β 的幂：POW n = β^n。 -/
def POW : Nat → Triple
  | 0 => ONE
  | n+1 => mulB (POW n)

/-- 层 N 最大 gap 左端点：β^{N+1} − β²。 -/
def uEnd (N : Nat) : Triple := tsub (POW (N+1)) (POW 2)

/-- 层 N 最大 gap 右端点：β^{N+1} − β。 -/
def vEnd (N : Nat) : Triple := tsub (POW (N+1)) (POW 1)

/-- 数字词求值：表头为 β^0 系数（小端），d::t ⇒ d + β·(evalW t)。 -/
def evalW : List Bool → Triple
  | [] => ZERO
  | d :: t => tadd (if d then ONE else ZERO) (mulB (evalW t))

/-! ### 二、代数骨架定理 -/

/-- 乘 β 的分量式与 tmul 一致。 -/
theorem tmul_beta_eq_mulB (x : Triple) : tmul BETA x = mulB x := by
  obtain ⟨a0, a1, a2⟩ := x
  simp [tmul, mulB, BETA] <;> omega

/-- mulB 与 tsub 交换（分量式线性）。 -/
theorem mulB_sub (x y : Triple) : mulB (tsub x y) = tsub (mulB x) (mulB y) := by
  obtain ⟨x0, x1, x2⟩ := x
  obtain ⟨y0, y1, y2⟩ := y
  simp [mulB, tsub] <;> omega

theorem pow_one_eq_beta : POW 1 = BETA := by decide

theorem pow_two_eq : POW 2 = (0, 0, 1) := by decide

/-- u 端点递推：β^{N+2}−β² = β·(β^{N+1}−β)。 -/
theorem uEnd_succ (N : Nat) :
    tsub (POW (N+2)) (POW 2) = mulB (tsub (POW (N+1)) (POW 1)) := by
  rw [mulB_sub, pow_one_eq_beta, pow_two_eq]
  rfl

/-- 动力学一：u_{N+1} = β·v_N（数字词左移一位）。 -/
theorem u_succ_eq_beta_mul_v (N : Nat) : uEnd (N+1) = mulB (vEnd N) :=
  uEnd_succ N

/-- 三元组相等判据：三个分量分别相等。 -/
theorem triple_ext {a b : Triple}
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) (h3 : a.2.2 = b.2.2) : a = b := by
  cases a with
  | mk x r => cases r with
    | mk y z => cases b with
      | mk x' r' => cases r' with
        | mk y' z' =>
          simp only [Prod.mk.injEq] at h1 h2 h3 ⊢
          exact ⟨h1, h2, h3⟩

/-- 动力学二：v_{N+1} = u_{N+1} + (β²−β)。 -/
theorem v_succ_eq_add_width (N : Nat) :
    vEnd (N+1) = tadd (uEnd (N+1)) (tsub (POW 2) BETA) := by
  apply triple_ext <;>
    simp [vEnd, uEnd, tadd, tsub, BETA, pow_one_eq_beta, pow_two_eq] <;> omega

/-- 动力学合并：v_{N+1} = β·v_N + (β²−β)。 -/
theorem v_succ_combined (N : Nat) :
    vEnd (N+1) = tadd (mulB (vEnd N)) (tsub (POW 2) BETA) := by
  rw [← u_succ_eq_beta_mul_v]
  exact v_succ_eq_add_width N

/-- gap 宽度恒等式：v_N − u_N = β²−β（= β^{−3}，见 width_inv3）。 -/
theorem gap_width (N : Nat) : tsub (vEnd N) (uEnd N) = tsub (POW 2) BETA := by
  apply triple_ext <;>
    simp [vEnd, uEnd, tsub, BETA, pow_one_eq_beta, pow_two_eq] <;> omega

/-- β⁵ − β⁴ = 1（plastic 数基本恒等式）。 -/
theorem pow_five_sub_four : tsub (POW 5) (POW 4) = ONE := by decide

/-- 宽度 = β^{−3}：β³·(β²−β) = 1。 -/
theorem width_inv3 : tmul (POW 3) (tsub (POW 2) BETA) = ONE := by decide

/-! ### 三、端点数字见证（N = 3..24，小端数字词） -/

theorem witness_L_3 : evalW [false, true, false, false] = uEnd 3 := by decide
theorem witness_R_3 : evalW [false, false, true, false] = vEnd 3 := by decide
theorem witness_L_4 : evalW [true, true, false, false, false] = uEnd 4 := by decide
theorem witness_R_4 : evalW [true, false, true, false, false] = vEnd 4 := by decide
theorem witness_L_5 : evalW [false, true, false, true, false, false] = uEnd 5 := by decide
theorem witness_R_5 : evalW [true, true, true, false, false, false] = vEnd 5 := by decide
theorem witness_L_6 : evalW [false, true, true, true, false, false, false] = uEnd 6 := by decide
theorem witness_R_6 : evalW [true, false, true, false, true, false, false] = vEnd 6 := by decide
theorem witness_L_7 : evalW [true, true, false, true, true, false, false, false] = uEnd 7 := by decide
theorem witness_R_7 : evalW [true, false, true, true, true, false, false, false] = vEnd 7 := by decide
theorem witness_L_8 : evalW [false, true, false, true, true, true, false, false, false] = uEnd 8 := by decide
theorem witness_R_8 : evalW [true, true, true, false, true, true, false, false, false] = vEnd 8 := by decide
theorem witness_L_9 : evalW [true, true, true, true, true, false, true, false, false, false] = uEnd 9 := by decide
theorem witness_R_9 : evalW [true, false, true, false, true, true, true, false, false, false] = vEnd 9 := by decide
theorem witness_L_10 : evalW [true, true, false, true, true, false, true, true, false, false, false] = uEnd 10 := by decide
theorem witness_R_10 : evalW [true, true, true, true, true, true, false, true, false, false, false] = vEnd 10 := by decide
theorem witness_L_11 : evalW [false, true, true, true, true, true, true, false, true, false, false, false] = uEnd 11 := by decide
theorem witness_R_11 : evalW [true, true, true, false, true, true, false, true, true, false, false, false] = vEnd 11 := by decide
theorem witness_L_12 : evalW [true, true, false, true, true, true, true, true, false, true, false, false, false] = uEnd 12 := by decide
theorem witness_R_12 : evalW [true, false, true, true, true, true, true, true, false, true, false, false, false] = vEnd 12 := by decide
theorem witness_L_13 : evalW [false, true, false, true, true, true, true, true, true, false, true, false, false, false] = uEnd 13 := by decide
theorem witness_R_13 : evalW [true, true, true, false, true, true, true, true, true, false, true, false, false, false] = vEnd 13 := by decide
theorem witness_L_14 : evalW [true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 14 := by decide
theorem witness_R_14 : evalW [true, false, true, false, true, true, true, true, true, true, false, true, false, false, false] = vEnd 14 := by decide
theorem witness_L_15 : evalW [true, true, false, true, true, false, true, true, true, true, true, false, true, false, false, false] = uEnd 15 := by decide
theorem witness_R_15 : evalW [true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 15 := by decide
theorem witness_L_16 : evalW [false, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 16 := by decide
theorem witness_R_16 : evalW [true, true, true, false, true, true, false, true, true, true, true, true, false, true, false, false, false] = vEnd 16 := by decide
theorem witness_L_17 : evalW [true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 17 := by decide
theorem witness_R_17 : evalW [true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 17 := by decide
theorem witness_L_18 : evalW [false, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 18 := by decide
theorem witness_R_18 : evalW [true, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 18 := by decide
theorem witness_L_19 : evalW [true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 19 := by decide
theorem witness_R_19 : evalW [true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 19 := by decide
theorem witness_L_20 : evalW [true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 20 := by decide
theorem witness_R_20 : evalW [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 20 := by decide
theorem witness_L_21 : evalW [false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 21 := by decide
theorem witness_R_21 : evalW [true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 21 := by decide
theorem witness_L_22 : evalW [true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 22 := by decide
theorem witness_R_22 : evalW [true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 22 := by decide
theorem witness_L_23 : evalW [false, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 23 := by decide
theorem witness_R_23 : evalW [true, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 23 := by decide
theorem witness_L_24 : evalW [true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = uEnd 24 := by decide
theorem witness_R_24 : evalW [true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, false, true, false, false, false] = vEnd 24 := by decide

/-! ### 四、阴性对照 -/

/-- β³ = β+1 的表示不唯一：[00010]（=β³）与 [11000]（=1+β）同值但词不同。
故最大 gap 端点的数字词须取 lex-max 规范词，唯一性不在本骨架内断言。 -/
theorem neg_control_nonunique :
    evalW [false, false, false, true, false] = evalW [true, true, false, false, false]
      ∧ ([false, false, false, true, false] ≠ [true, true, false, false, false]) := by
  refine ⟨rfl, by decide⟩

/-! ### 五、公理审计 -/

#print axioms tmul_beta_eq_mulB
#print axioms mulB_sub
#print axioms pow_one_eq_beta
#print axioms pow_two_eq
#print axioms uEnd_succ
#print axioms u_succ_eq_beta_mul_v
#print axioms triple_ext
#print axioms v_succ_eq_add_width
#print axioms v_succ_combined
#print axioms gap_width
#print axioms pow_five_sub_four
#print axioms width_inv3
#print axioms witness_L_3
#print axioms witness_R_3
#print axioms witness_L_4
#print axioms witness_R_4
#print axioms witness_L_5
#print axioms witness_R_5
#print axioms witness_L_6
#print axioms witness_R_6
#print axioms witness_L_7
#print axioms witness_R_7
#print axioms witness_L_8
#print axioms witness_R_8
#print axioms witness_L_9
#print axioms witness_R_9
#print axioms witness_L_10
#print axioms witness_R_10
#print axioms witness_L_11
#print axioms witness_R_11
#print axioms witness_L_12
#print axioms witness_R_12
#print axioms witness_L_13
#print axioms witness_R_13
#print axioms witness_L_14
#print axioms witness_R_14
#print axioms witness_L_15
#print axioms witness_R_15
#print axioms witness_L_16
#print axioms witness_R_16
#print axioms witness_L_17
#print axioms witness_R_17
#print axioms witness_L_18
#print axioms witness_R_18
#print axioms witness_L_19
#print axioms witness_R_19
#print axioms witness_L_20
#print axioms witness_R_20
#print axioms witness_L_21
#print axioms witness_R_21
#print axioms witness_L_22
#print axioms witness_R_22
#print axioms witness_L_23
#print axioms witness_R_23
#print axioms witness_L_24
#print axioms witness_R_24
#print axioms neg_control_nonunique
