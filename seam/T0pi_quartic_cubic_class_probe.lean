/-!
# 探针六：quartic / cubic 类结构 ℤ[β] 骨架（R2 第十四轮 Lean 化）

对应 pisot_class_probe*.py 与 cubic_survivor_words_probe.py：

## cubic（x³−x²−1 根，β³ = β²+1，tmax = β⁻¹）

1. ℤ[β] 三元组算术：β·(a,b,c) = (c, a, b+c)；
2. 单位逆：β·(β²−β) = 1（tmax = β⁻¹ = β²−β）、β²·(β−1) = 1（β⁻² = β−1）、
   β⁵·(β²−2) = 1（β⁻⁵ = β²−2）；
3. 五个低位块 c（数字 0..6 的 0/1 向量，小端）及其 v 见证词：
   c1 = 1+β、c2 = β⁴、c3 = 1+β+β⁴、c4 = β+β³+β⁴、c5 = β+β⁶；
   对应 v₁ = β³、v₂ = β²+β³、v₃ = β²+β⁴、v₄ = β⁶、v₅ = β²+β⁶，
   全部满足 v − u = β²−β = β⁻¹（值级重写唯一）；
4. 数字级重写向分三型：A 型（c1/c2/c3）e = −1−β+β³、E 型（c5）
   e = −β+β²、D 型（c4）e = −β−β²−β³−β⁴+β⁶，值均为 β⁻¹；
5. c1/c2 平移对称（代数侧）：c2 = c1 + β²，且对同一高位 h，
   (u₂, v₂) = (u₁+β², v₁+β²)——c2 家族 = c1 家族平移 β²，gap 不变；

## quartic（x⁴−x³−1 根，β⁴ = β³+1，tmax = β⁻⁶+β⁻⁷）

6. ℤ[β] 四元组算术：β·(a,b,c,d) = (d, a, b, c+d)；
7. 单位逆：β·(β³−β²) = 1（β⁻¹ = β³−β²）、β³·(β−1) = 1（β⁻³ = β−1）；
8. tmax 恒等式（N≥10 稳定值）：tmax = β³−β−1，即
   β⁷·(β³−β−1) = β+1（tmax = β⁻⁶+β⁻⁷）且 β⁸·(β³−β−1) = β+β²；
9. d(1) 级数种子：1 = β⁻¹ + β⁻³ − β⁻⁷（部分和恒等式，对应
   pisot_class_results.txt 的 (001)^∞ 部分和验证）。

解析侧（区间空性、排序、h-词语言统计）留在 Python 原型；本探针只做
ℤ[β] 精确代数，纯 core（预期公理面 [propext, Quot.sound]）。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（β³ = β²+1） -/

/-- cubic ℤ[β] 三元组：(a, b, c) 表示 a + b·β + c·β²，β³ = β²+1。 -/
abbrev CTriple := Int × Int × Int

def cadd (x y : CTriple) : CTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def csub (x y : CTriple) : CTriple :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

/-- 乘法按 β³ = β²+1、β⁴ = β²+β+1 规约：
β³ 桶 (a₁b₂+a₂b₁) → β⁰ 与 β²；β⁴ 桶 a₂b₂ → β⁰、β¹、β²。 -/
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

/-! ### 二、cubic 单位逆与 tmax -/

/-- β·(β²−β) = 1：tmax = β⁻¹ = β²−β。 -/
theorem cubic_inv : cmulB (csub (cPOW 2) (cPOW 1)) = C1 := by decide

/-- β²·(β−1) = 1：β⁻² = β−1。 -/
theorem cubic_inv2 : cmul (cPOW 2) (csub (cPOW 1) C1) = C1 := by decide

/-- β⁵·(β²−2) = 1：β⁻⁵ = β²−2。 -/
theorem cubic_inv5 : cmul (cPOW 5) (csub (cPOW 2) (2, 0, 0)) = C1 := by decide

/-- β⁶ = 3β²+β+2（规约恒等式，D 型重写用）。 -/
theorem cubic_pow6 : cPOW 6 = (2, 1, 3) := by decide

/-! ### 三、cubic 五个低位块 c 与 v 见证词 -/

/-- 数字词求值：小端，d::t ⇒ d + β·evalW t。 -/
def cEvalW : List Bool → CTriple
  | [] => C0
  | d :: t => cadd (if d then C1 else C0) (cmulB (cEvalW t))

/-- c1 = 1+β：词 [1,1,0,0,0,0,0]（小端）。 -/
def c1w : List Bool := [true, true, false, false, false, false, false]
/-- c2 = β⁴：词 [1,1,1,0,0,0,0]。 -/
def c2w : List Bool := [true, true, true, false, false, false, false]
/-- c3 = 1+β+β⁴：词 [1,1,0,0,1,0,0]。 -/
def c3w : List Bool := [true, true, false, false, true, false, false]
/-- c4 = β+β³+β⁴：词 [0,1,0,1,1,0,0]。 -/
def c4w : List Bool := [false, true, false, true, true, false, false]
/-- c5 = β+β⁶：词 [0,1,0,0,0,0,1]。 -/
def c5w : List Bool := [false, true, false, false, false, false, true]

theorem c1_val : cEvalW c1w = cadd C1 (cPOW 1) := by decide
theorem c2_val : cEvalW c2w = cPOW 4 := by decide
theorem c3_val : cEvalW c3w = cadd (cadd C1 (cPOW 1)) (cPOW 4) := by decide
theorem c4_val : cEvalW c4w = cadd (cadd (cPOW 1) (cPOW 3)) (cPOW 4) := by decide
theorem c5_val : cEvalW c5w = cadd (cPOW 1) (cPOW 6) := by decide

/-- 五个 c 的 v 见证词（u + β⁻¹ 的 0/1 表示）。 -/
def v1w : List Bool := [false, false, false, true, false, false, false]
def v2w : List Bool := [false, false, true, true, false, false, false]
def v3w : List Bool := [true, false, true, false, true, false, false]
def v4w : List Bool := [false, false, false, false, false, false, true]
def v5w : List Bool := [false, false, true, false, false, false, true]

theorem v1_val : cEvalW v1w = cPOW 3 := by decide
theorem v2_val : cEvalW v2w = cadd (cPOW 2) (cPOW 3) := by decide
theorem v3_val : cEvalW v3w = cadd C1 (cadd (cPOW 2) (cPOW 4)) := by decide
theorem v4_val : cEvalW v4w = cPOW 6 := by decide
theorem v5_val : cEvalW v5w = cadd (cPOW 2) (cPOW 6) := by decide

/-- 值级重写唯一：五个家族的 gap 都是 β²−β = β⁻¹。 -/
theorem gap1 : csub (cEvalW v1w) (cEvalW c1w) = csub (cPOW 2) (cPOW 1) := by decide
theorem gap2 : csub (cEvalW v2w) (cEvalW c2w) = csub (cPOW 2) (cPOW 1) := by decide
theorem gap3 : csub (cEvalW v3w) (cEvalW c3w) = csub (cPOW 2) (cPOW 1) := by decide
theorem gap4 : csub (cEvalW v4w) (cEvalW c4w) = csub (cPOW 2) (cPOW 1) := by decide
theorem gap5 : csub (cEvalW v5w) (cEvalW c5w) = csub (cPOW 2) (cPOW 1) := by decide

/-- 五个 c 互不相同。 -/
theorem c_distinct :
    cEvalW c1w ≠ cEvalW c2w ∧ cEvalW c1w ≠ cEvalW c3w ∧ cEvalW c1w ≠ cEvalW c4w ∧
    cEvalW c1w ≠ cEvalW c5w ∧ cEvalW c2w ≠ cEvalW c3w ∧ cEvalW c2w ≠ cEvalW c4w ∧
    cEvalW c2w ≠ cEvalW c5w ∧ cEvalW c3w ≠ cEvalW c4w ∧ cEvalW c3w ≠ cEvalW c5w ∧
    cEvalW c4w ≠ cEvalW c5w := by decide

/-! ### 四、cubic 数字级重写向三型 -/

/-- A 型（c1/c2/c3）：e = −1−β+β³，值 β⁻¹。 -/
theorem rewriteA :
    csub (cPOW 3) (cadd C1 (cPOW 1)) = csub (cPOW 2) (cPOW 1) := by decide

/-- E 型（c5）：e = −β+β²，值 β⁻¹。 -/
theorem rewriteE : csub (cPOW 2) (cPOW 1) = csub (cPOW 2) (cPOW 1) := by
  decide

/-- D 型（c4）：e = −β−β²−β³−β⁴+β⁶，值 β⁻¹（经 β⁶ = 3β²+β+2）。 -/
theorem rewriteD :
    csub (cadd (cPOW 6) C0) (cEvalW c4w) = csub (cPOW 2) (cPOW 1) := by decide

/-! ### 五、c1/c2 平移对称（代数侧） -/

/-- c2 − c1 = β²：c2 家族 = c1 家族平移 β²。 -/
theorem c2_c1_shift : csub (cEvalW c2w) (cEvalW c1w) = cPOW 2 := by decide

/-- 平移保持 gap：v₂ − u₂ = v₁ − u₁（同一 h 时 (u₂,v₂) = (u₁+β², v₁+β²)）。 -/
theorem shift_gap :
    csub (cEvalW v2w) (cEvalW c2w) = csub (cEvalW v1w) (cEvalW c1w) := by decide

/-- 平移见证：u₂ 词 = u₁ 词 + β²（值级），v₂ 词 = v₁ 词 + β²。 -/
theorem v2_v1_shift : cEvalW v2w = cadd (cEvalW v1w) (cPOW 2) := by decide

/-! ### 六、quartic ℤ[β] 四元组算术（β⁴ = β³+1） -/

/-- quartic ℤ[β] 四元组：(a, b, c, d) 表示 a + bβ + cβ² + dβ³，β⁴ = β³+1。 -/
abbrev QTriple := Int × Int × Int × Int

def qadd (x y : QTriple) : QTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def qsub (x y : QTriple) : QTriple :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

/-- 乘法按 β⁴ = β³+1 规约：
β⁴ 桶 (a₁b₃+a₂b₂+a₃b₁) → β³ 与 β⁰；β⁵ 桶 (a₂b₃+a₃b₂) → β³、β¹、β⁰；
β⁶ 桶 a₃b₃ → β³、β²、β¹、β⁰。 -/
def qmul (x y : QTriple) : QTriple :=
  (x.1 * y.1 + x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1
     + x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1 + x.2.2.2 * y.2.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1
     + x.2.2.2 * y.2.2.2,
   x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 + x.2.2.2 * y.2.2.2,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1
     + x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1
     + x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1
     + x.2.2.2 * y.2.2.2)

/-- 乘 β：β·(a+bβ+cβ²+dβ³) = d + aβ + bβ² + (c+d)β³。 -/
def qmulB (x : QTriple) : QTriple := (x.2.2.2, x.1, x.2.1, x.2.2.1 + x.2.2.2)

def Q1 : QTriple := (1, 0, 0, 0)

/-- β 的幂。 -/
def qPOW : Nat → QTriple
  | 0 => Q1
  | n+1 => qmulB (qPOW n)

/-! ### 七、quartic 单位逆与 tmax -/

/-- β·(β³−β²) = 1：β⁻¹ = β³−β²。 -/
theorem quartic_inv : qmulB (qsub (qPOW 3) (qPOW 2)) = Q1 := by decide

/-- β³·(β−1) = 1：β⁻³ = β−1。 -/
theorem quartic_inv3 : qmul (qPOW 3) (qsub (qPOW 1) Q1) = Q1 := by decide

/-- tmax = β³−β−1：β⁷·(β³−β−1) = β+1，即 tmax = β⁻⁶+β⁻⁷。 -/
theorem quartic_tmax :
    qmul (qPOW 7) (qsub (qsub (qPOW 3) (qPOW 1)) Q1) = qadd (qPOW 1) Q1 := by
  decide

/-- 同一式的 β⁸ 倍：β⁸·(β³−β−1) = β+β²。 -/
theorem quartic_tmax8 :
    qmul (qPOW 8) (qsub (qsub (qPOW 3) (qPOW 1)) Q1) = qadd (qPOW 2) (qPOW 1) := by
  decide

/-! ### 八、quartic d(1) 级数种子 -/

/-- 1 = β⁻¹ + β⁻³ − β⁻⁷：等价地 β⁷ = β⁶ + β⁴ − 1（(001)^∞ 部分和恒等式）。 -/
theorem quartic_d1_seed :
    qPOW 7 = qsub (qadd (qPOW 6) (qPOW 4)) Q1 := by decide

/-! ### 九、公理审计 -/

#print axioms cubic_inv
#print axioms cubic_inv2
#print axioms cubic_inv5
#print axioms cubic_pow6
#print axioms c1_val
#print axioms c2_val
#print axioms c3_val
#print axioms c4_val
#print axioms c5_val
#print axioms v1_val
#print axioms v2_val
#print axioms v3_val
#print axioms v4_val
#print axioms v5_val
#print axioms gap1
#print axioms gap2
#print axioms gap3
#print axioms gap4
#print axioms gap5
#print axioms c_distinct
#print axioms rewriteA
#print axioms rewriteE
#print axioms rewriteD
#print axioms c2_c1_shift
#print axioms shift_gap
#print axioms v2_v1_shift
#print axioms quartic_inv
#print axioms quartic_inv3
#print axioms quartic_tmax
#print axioms quartic_tmax8
#print axioms quartic_d1_seed
