/-!
# 探针七：F 核心数字级刻画与干扰机制 ℤ[β] 定形（R2 第十五轮）

对应 cubic_round15_probe.py / round15_verify.py（N=13..27 精确三元组口径）：

## 已定形的结构事实

1. **块平移表**（+β² 作用于五个低位块，块值级）：
   c2 − c1 = β²、c4 − c3 = β²、c5 − c4 = β²——c1/c3/c4 的直接平移合法；
2. **c2 直接平移溢出**：c2 + β² = β⁵。β⁵ 是合法 0/1 块（掩码 32 见证），
   但不属于五个 c 块（五条不等式）——c2 分支的像落在五 c 之外，
   实际 c2 块经高位词平移恢复：β⁷·β⁻⁵ = β²（β⁻⁵ = β²−2）；
3. **干扰差值为固定 ℤ[β] 常数**：
   δ₊：c3 − c2 − β² = 1+β−β² = β⁻³（β³·(1,1,−1) = 1）——
   干扰元素 w = c3 + β⁷·s₁ 与 u = c2 + β⁷·s₁ 共享同一高层词 s₁，
   差值与 s₁ 无关（纯块级机制）；
   δ₋：2β⁻¹ − 1 = 2(β²−β) − 1 = (−1,−2,2)（候选 β⁻² 未出现的代数侧事实）；
4. **F 元素见证（N=13，u ≈ 153.136654405）**：三个 14 位掩码
   mF1 = 4867、mF2 = 3463、mF4 = 4762 同值，低位块恰为 c1/c2/c4；
   且**不存在**低位块为 c3（掩码 19）或 c5（掩码 66）的表示——
   由 chkLow7 对全部 2^14 掩码中相应 128 个逐一判定，
   即 B(u) = {c1,c2,c4} 在表示层面完全定形；
5. **F13 干扰实例化**：w = c3 + β⁷·s₁ 本身是 0/1 词（掩码 3475），
   w − (u+β²) = β⁻³；u+β² 的 c2 块经 s₁ + β⁻⁵ 恢复、c4 块直接平移为 c5。

## 方法说明

evalMask w m 把掩码 m 的二进制位（低位在前）当作 0/1 数字对 β^0..β^{w−1}
求值；chkBelow / chkLow7 提供带规格引理的穷举判定器，使「不存在表示」
成为真正的 ∀ 命题而非注释。解析侧（排序、区间、逐层数据）留在 Python
原型；本探针只做 ℤ[β] 精确代数，纯 core（预期公理面 [propext, Quot.sound]）。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（β³ = β²+1） -/

/-- cubic ℤ[β] 三元组：(a, b, c) 表示 a + b·β + c·β²，β³ = β²+1。 -/
abbrev CTriple := Int × Int × Int

def cadd (x y : CTriple) : CTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def csub (x y : CTriple) : CTriple :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

/-- 乘法按 β³ = β²+1、β⁴ = β²+β+1 规约。 -/
def cmul (x y : CTriple) : CTriple :=
  (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
     + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2)

/-- 乘 β：β·(a+bβ+cβ²) = c + aβ + (b+c)β²。 -/
def cmulB (x : CTriple) : CTriple := (x.2.2, x.1, x.2.1 + x.2.2)

def C0 : CTriple := (0, 0, 0)
def C1 : CTriple := (1, 0, 0)

/-- β 的幂。 -/
def cPOW : Nat → CTriple
  | 0 => C1
  | n+1 => cmulB (cPOW n)

/-! ### 二、掩码求值与穷举判定器 -/

/-- evalMask w m：m 的二进制位（低位在前）作为 0/1 数字对 β^0..β^{w−1} 求值。 -/
def evalMask : Nat → Nat → CTriple
  | 0, _ => C0
  | n+1, m => cadd (if m % 2 = 1 then C1 else C0) (cmulB (evalMask n (m / 2)))

/-- 穷举检查掩码 0..cnt−1 的求值均 ≠ v（带规格引理）。 -/
def chkBelow : Nat → Nat → CTriple → Bool
  | 0, _, _ => true
  | cnt+1, w, v => chkBelow cnt w v && !(decide (evalMask w cnt = v))

theorem chkBelow_spec : ∀ cnt w v, chkBelow cnt w v = true →
    ∀ m, m < cnt → evalMask w m ≠ v := by
  intro cnt
  induction cnt with
  | zero =>
    intro w v _ m hm
    exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    intro w v h m hm
    have hsplit : chkBelow k w v = true ∧ decide (evalMask w k = v) = false := by
      simpa [chkBelow] using h
    have hlt : m < k ∨ m = k := by omega
    rcases hlt with hlt | heq
    · exact ih w v hsplit.1 m hlt
    · subst heq
      exact of_decide_eq_false hsplit.2

/-- 穷查低位块为 lo 的掩码 lo, lo+128, …, lo+128·(cnt−1)（宽度 w）求值均 ≠ v。 -/
def chkLow7 : Nat → Nat → Nat → CTriple → Bool
  | 0, _, _, _ => true
  | cnt+1, lo, w, v =>
      chkLow7 cnt lo w v && !(decide (evalMask w (lo + 128 * cnt) = v))

theorem chkLow7_spec : ∀ cnt lo w v, chkLow7 cnt lo w v = true →
    ∀ j, j < cnt → evalMask w (lo + 128 * j) ≠ v := by
  intro cnt
  induction cnt with
  | zero =>
    intro lo w v _ j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro lo w v h j hj
    have hsplit : chkLow7 k lo w v = true
        ∧ decide (evalMask w (lo + 128 * k) = v) = false := by
      simpa [chkLow7] using h
    have hlt : j < k ∨ j = k := by omega
    rcases hlt with hlt | heq
    · exact ih lo w v hsplit.1 j hlt
    · subst heq
      exact of_decide_eq_false hsplit.2

/-! ### 三、五个低位块 c 与词求值 -/

/-- 数字词求值：小端，d::t ⇒ d + β·evalW t。 -/
def cEvalW : List Bool → CTriple
  | [] => C0
  | d :: t => cadd (if d then C1 else C0) (cmulB (cEvalW t))

def c1w : List Bool := [true, true, false, false, false, false, false]
def c2w : List Bool := [true, true, true, false, false, false, false]
def c3w : List Bool := [true, true, false, false, true, false, false]
def c4w : List Bool := [false, true, false, true, true, false, false]
def c5w : List Bool := [false, true, false, false, false, false, true]

theorem c1_val : cEvalW c1w = cadd C1 (cPOW 1) := by decide
theorem c2_val : cEvalW c2w = cPOW 4 := by decide
theorem c3_val : cEvalW c3w = cadd (cadd C1 (cPOW 1)) (cPOW 4) := by decide
theorem c4_val : cEvalW c4w = cadd (cadd (cPOW 1) (cPOW 3)) (cPOW 4) := by decide
theorem c5_val : cEvalW c5w = cadd (cPOW 1) (cPOW 6) := by decide

/-- 五个 c 的掩码：c1→3、c2→7、c3→19、c4→26、c5→66。 -/
theorem mask_c1 : evalMask 7 3 = cEvalW c1w := by decide
theorem mask_c2 : evalMask 7 7 = cEvalW c2w := by decide
theorem mask_c3 : evalMask 7 19 = cEvalW c3w := by decide
theorem mask_c4 : evalMask 7 26 = cEvalW c4w := by decide
theorem mask_c5 : evalMask 7 66 = cEvalW c5w := by decide

/-! ### 四、块平移表与 c2 溢出 -/

/-- c2 − c1 = β²：c1 直接平移合法。 -/
theorem shift_c1_c2 : csub (cEvalW c2w) (cEvalW c1w) = cPOW 2 := by decide

/-- c4 − c3 = β²：c3 直接平移合法。 -/
theorem shift_c3_c4 : csub (cEvalW c4w) (cEvalW c3w) = cPOW 2 := by decide

/-- c5 − c4 = β²：c4 直接平移合法。 -/
theorem shift_c4_c5 : csub (cEvalW c5w) (cEvalW c4w) = cPOW 2 := by decide

/-- c2 直接平移：c2 + β² = β⁵（β⁵ = β⁴+β²）。 -/
theorem c2_shift_beta5 : cadd (cPOW 4) (cPOW 2) = cPOW 5 := by decide

/-- β⁵ 是合法 0/1 块（掩码 32 = 位 5）。 -/
theorem beta5_mask_witness : evalMask 7 32 = cPOW 5 := by decide

/-- 但 β⁵ 不属于五个 c 块：c2 分支的直接平移像落在五 c 之外。 -/
theorem beta5_not_five :
    cPOW 5 ≠ cEvalW c1w ∧ cPOW 5 ≠ cEvalW c2w ∧ cPOW 5 ≠ cEvalW c3w ∧
    cPOW 5 ≠ cEvalW c4w ∧ cPOW 5 ≠ cEvalW c5w := by decide

/-- c2 块经高位词平移恢复：β⁷·β⁻⁵ = β²（β⁻⁵ = β²−2）。 -/
theorem inv5_recovery :
    cmul (cPOW 7) (csub (cPOW 2) (2, 0, 0)) = cPOW 2 := by decide

/-! ### 五、干扰差值为固定 ℤ[β] 常数 -/

/-- δ₊ 的块级来源：c3 − c2 − β² = 1+β−β²（与高层词无关）。 -/
theorem interference_gap :
    csub (cEvalW c3w) (cadd (cEvalW c2w) (cPOW 2)) = (1, 1, -1) := by decide

/-- 该常数即 β⁻³：β³·(1+β−β²) = 1。 -/
theorem gap_is_inv3 : cmul (cPOW 3) (1, 1, -1) = C1 := by decide

/-- δ₋ 的固定常数：2β⁻¹ − 1 = 2(β²−β) − 1 = (−1,−2,2)。 -/
theorem delta_minus_const :
    csub (cadd (csub (cPOW 2) (cPOW 1)) (csub (cPOW 2) (cPOW 1))) C1
      = (-1, -2, 2) := by decide

/-! ### 六、F 元素见证（N=13，u ≈ 153.136654405） -/

/-- N=13 F 元素的三条 14 位表示掩码（低位块分别为 c1/c2/c4）。 -/
def mF1 : Nat := 4867
def mF2 : Nat := 3463
def mF4 : Nat := 4762

/-- 三条表示同值。 -/
theorem F13_same_value :
    evalMask 14 mF1 = evalMask 14 mF2 ∧ evalMask 14 mF2 = evalMask 14 mF4 := by
  decide

/-- 低位块恰为 c1/c2/c4。 -/
theorem F13_low7 :
    evalMask 7 (mF1 % 128) = cEvalW c1w
    ∧ evalMask 7 (mF2 % 128) = cEvalW c2w
    ∧ evalMask 7 (mF4 % 128) = cEvalW c4w := by decide

/-- 分解见证：14 位掩码 = 低位块 + β⁷·高位词。 -/
theorem F13_decomp :
    evalMask 14 mF1
      = cadd (evalMask 7 (mF1 % 128)) (cmul (cPOW 7) (evalMask 7 (mF1 / 128))) := by
  decide

set_option maxRecDepth 5000 in
/-- 不存在低位块为 c3（掩码 19）的表示：全部 128 个候选逐一判定。 -/
theorem F13_no_c3_rep : ∀ m, m < 2 ^ 14 → m % 128 = 19 →
    evalMask 14 m ≠ evalMask 14 mF1 := by
  intro m hm h19
  have hk : m / 128 < 128 := by omega
  have heq : m = 19 + 128 * (m / 128) := by omega
  rw [heq]
  exact chkLow7_spec 128 19 14 (evalMask 14 mF1) (by decide) (m / 128) hk

set_option maxRecDepth 5000 in
/-- 不存在低位块为 c5（掩码 66）的表示。 -/
theorem F13_no_c5_rep : ∀ m, m < 2 ^ 14 → m % 128 = 66 →
    evalMask 14 m ≠ evalMask 14 mF1 := by
  intro m hm h66
  have hk : m / 128 < 128 := by omega
  have heq : m = 66 + 128 * (m / 128) := by omega
  rw [heq]
  exact chkLow7_spec 128 66 14 (evalMask 14 mF1) (by decide) (m / 128) hk

/-- F13 签名总装：B(u) = {c1, c2, c4} 在表示层面完全定形。 -/
theorem F13_signature :
    evalMask 14 mF1 = evalMask 14 mF2
    ∧ evalMask 14 mF2 = evalMask 14 mF4
    ∧ evalMask 7 (mF1 % 128) = cEvalW c1w
    ∧ evalMask 7 (mF2 % 128) = cEvalW c2w
    ∧ evalMask 7 (mF4 % 128) = cEvalW c4w
    ∧ (∀ m, m < 2 ^ 14 → m % 128 = 19 → evalMask 14 m ≠ evalMask 14 mF1)
    ∧ (∀ m, m < 2 ^ 14 → m % 128 = 66 → evalMask 14 m ≠ evalMask 14 mF1) := by
  refine ⟨F13_same_value.1, F13_same_value.2, F13_low7.1, F13_low7.2.1,
    F13_low7.2.2, F13_no_c3_rep, F13_no_c5_rep⟩

/-! ### 七、F13 干扰机制实例化 -/

/-- 干扰元素 w = c3 + β⁷·s₁ 本身是 0/1 词（掩码 3475 = 19 + 128·27）。 -/
theorem F13_interference_mask :
    evalMask 14 3475
      = cadd (cEvalW c3w) (cmul (cPOW 7) (evalMask 7 (mF2 / 128))) := by
  decide

/-- 干扰差值实例化：w − (u+β²) = β⁻³，与高层词 s₁ 无关（纯块级）。 -/
theorem F13_interference_gap :
    csub (cadd (cEvalW c3w) (cmul (cPOW 7) (evalMask 7 (mF2 / 128))))
         (cadd (evalMask 14 mF2) (cPOW 2))
      = (1, 1, -1) := by
  decide

/-- u+β² 的 c2 块经高位词 s₁ + β⁻⁵ 恢复（h-差 = β⁻⁵ = β²−2）。 -/
theorem F13_c2_recovery :
    cadd (evalMask 14 mF2) (cPOW 2)
      = cadd (cEvalW c2w)
          (cmul (cPOW 7)
            (cadd (evalMask 7 (mF2 / 128)) (csub (cPOW 2) (2, 0, 0)))) := by
  decide

/-- u+β² 的 c4 块直接平移为 c5（同一高层词 s₄）。 -/
theorem F13_c4_shift :
    cadd (evalMask 14 mF4) (cPOW 2)
      = cadd (cEvalW c5w) (cmul (cPOW 7) (evalMask 7 (mF4 / 128))) := by
  decide

/-! ### 八、公理审计 -/

#print axioms chkBelow_spec
#print axioms chkLow7_spec
#print axioms shift_c1_c2
#print axioms shift_c3_c4
#print axioms shift_c4_c5
#print axioms c2_shift_beta5
#print axioms beta5_mask_witness
#print axioms beta5_not_five
#print axioms inv5_recovery
#print axioms interference_gap
#print axioms gap_is_inv3
#print axioms delta_minus_const
#print axioms F13_same_value
#print axioms F13_low7
#print axioms F13_decomp
#print axioms F13_no_c3_rep
#print axioms F13_no_c5_rep
#print axioms F13_signature
#print axioms F13_interference_mask
#print axioms F13_interference_gap
#print axioms F13_c2_recovery
#print axioms F13_c4_shift
