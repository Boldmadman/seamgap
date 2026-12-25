/-!
# T0pi 种子链、碰撞恒等式与平移不变性引理探针（R2 第十八轮 Lean 化，与 A1+A2 同批）

纯 core Lean 4.36，无 Mathlib，零 sorry。
数据来源：c1_receipts_six.txt（CERT-C1/C2/C3，N=27..35 全层 ✅）与
c1_certificate_decomposition.md（A1+A2 复合形态）。

数学内容（cubic ℤ[β]，β³ = β²+1，(a,b,c) = a+bβ+cβ²）：

1. C2 种子链（ℤ[β] 精确等式，勘误后形式 r_N = β²·r_{N−2} − 2）：
   - 一般定理 mulB2_eq：β²·(a,b,c) = (b+c, c, a+b+c)，即 cmul (cPOW 2)；
   - 三层具体链：r30 = β²r28 − 2、r32 = β²r30 − 2、r34 = β²r32 − 2；
   - 勘误见证：漏常数项的旧记载 r30 = β²r28 为假（seed_chain_erratum）。
2. C1 碰撞身份：β⁷h″ = β⁵h′ − β²（N=28/30/32/34 四偶数层）；
   碰撞元 = β + β⁵h′；结构事实 h″(N) = h′(N−2)。
3. C3 相消恒等式：种子 = 碰撞 + β²（h 级精确）。
4. A1+A2 复合引理（抽象平移不变性，纯 core 可表达）：
   - csub_cadd：差平移不变；
   - gaps_map_add：gap 模式平移不变；
   - win_map：平移谱上的窗口 = 窗口的平移（判据等变假设下）；
   - survival_preserved：判据 = g ∘ gaps ∘ window 时，
     提升点判据值 = 原点判据值——即「判据窗口有界（A1 局部性）+
     提升只平移窗口（A2）⇒ 幸存保持」。
5. A2 提升常数 ℤ[β] 见证：u 级 val(c3) = 2+2β+β²；
   四像 h 空间常数 I1=β、I2=1+β、I3=β²+β−1、I4=β+β²。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（复用仓库既有约定） -/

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

/-- 乘 β²：β²·(a+bβ+cβ²) = (b+c) + cβ + (a+b+c)β²。 -/
def cmulB2 (x : CTriple) : CTriple :=
  (x.2.1 + x.2.2, x.2.2, x.1 + x.2.1 + x.2.2)

def C1e : CTriple := (1, 0, 0)

/-- β 的幂。 -/
def cPOW : Nat → CTriple
  | 0 => C1e
  | n+1 => cmulB (cPOW n)

theorem pow2 : cPOW 2 = (0, 0, 1) := by decide
theorem pow5 : cPOW 5 = (1, 1, 2) := by decide
theorem pow7 : cPOW 7 = (3, 2, 4) := by decide

/-- 三元组相等的外延性（分量相等 ⟹ 整体相等）。 -/
theorem tri_ext {x y : CTriple}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) : x = y := by
  cases x with
  | mk a b => cases b with
    | mk b c => cases y with
      | mk d e => cases e with
        | mk e f =>
          have e1 : a = d := h1
          have e2 : b = e := h2
          have e3 : c = f := h3
          simp only [e1, e2, e3]

/-- 一般定理：cmulB2 与 cmul (cPOW 2) 一致（β² 乘法公式）。 -/
theorem mulB2_eq (x : CTriple) : cmulB2 x = cmul (cPOW 2) x := by
  cases x with
  | mk a b => cases b with
    | mk b c => simp [cmulB2, cmul, pow2]

/-! ### 二、C2 种子链：r_N = β²·r_{N−2} − 2（ℤ[β] 精确） -/

/-- 种子三元组（CERT-C3，N=28/30/32/34）。 -/
def seed28 : CTriple := (759, 519, 1114)
def seed30 : CTriple := (1631, 1114, 2392)
def seed32 : CTriple := (3504, 2392, 5137)
def seed34 : CTriple := (7527, 5137, 11033)

/-- 种子链递推（两步 β² 缩放减 2）。 -/
def seedChain : Nat → CTriple
  | 0 => seed28
  | n+1 => csub (cmulB2 (seedChain n)) (2, 0, 0)

theorem seedChain_1 : seedChain 1 = seed30 := by decide
theorem seedChain_2 : seedChain 2 = seed32 := by decide
theorem seedChain_3 : seedChain 3 = seed34 := by decide

/-- 勘误见证：漏掉常数项 −2 的旧记载 r_N = β²·r_{N−2} 为假。 -/
theorem seed_chain_erratum : seed30 ≠ cmulB2 seed28 := by decide

/-! ### 三、C1 碰撞身份与 C3 相消恒等式 -/

/-- 碰撞方程的 (h′, h″) 解（CERT-C1，N=28/30/32/34）。 -/
def h28a : CTriple := (113, 77, 164)
def h28b : CTriple := (53, 36, 76)
def h30a : CTriple := (242, 165, 353)
def h30b : CTriple := (113, 77, 164)
def h32a : CTriple := (519, 354, 759)
def h32b : CTriple := (242, 165, 353)
def h34a : CTriple := (1114, 760, 1631)
def h34b : CTriple := (519, 354, 759)

/-- 碰撞元素三元组（CERT-C1）。 -/
def coll28 : CTriple := (759, 519, 1113)
def coll30 : CTriple := (1631, 1114, 2391)
def coll32 : CTriple := (3504, 2392, 5136)
def coll34 : CTriple := (7527, 5137, 11032)

/-- C1：β⁷h″ = β⁵h′ − β²（N=28）。 -/
theorem c1_eq_28 : cmul (cPOW 7) h28b = csub (cmul (cPOW 5) h28a) (cPOW 2) := by decide
/-- C1：β⁷h″ = β⁵h′ − β²（N=30）。 -/
theorem c1_eq_30 : cmul (cPOW 7) h30b = csub (cmul (cPOW 5) h30a) (cPOW 2) := by decide
/-- C1：β⁷h″ = β⁵h′ − β²（N=32）。 -/
theorem c1_eq_32 : cmul (cPOW 7) h32b = csub (cmul (cPOW 5) h32a) (cPOW 2) := by decide
/-- C1：β⁷h″ = β⁵h′ − β²（N=34）。 -/
theorem c1_eq_34 : cmul (cPOW 7) h34b = csub (cmul (cPOW 5) h34a) (cPOW 2) := by decide

/-- 碰撞元 = β + β⁵h′（定义性恒等式，N=28）。 -/
theorem coll_def_28 : coll28 = cadd (cPOW 1) (cmul (cPOW 5) h28a) := by decide
/-- 碰撞元 = β + β⁵h′（N=30）。 -/
theorem coll_def_30 : coll30 = cadd (cPOW 1) (cmul (cPOW 5) h30a) := by decide
/-- 碰撞元 = β + β⁵h′（N=32）。 -/
theorem coll_def_32 : coll32 = cadd (cPOW 1) (cmul (cPOW 5) h32a) := by decide
/-- 碰撞元 = β + β⁵h′（N=34）。 -/
theorem coll_def_34 : coll34 = cadd (cPOW 1) (cmul (cPOW 5) h34a) := by decide

/-- C3：种子 = 碰撞 + β²（h 级精确，N=28）。 -/
theorem c3_cancel_28 : seed28 = cadd coll28 (cPOW 2) := by decide
/-- C3：种子 = 碰撞 + β²（N=30）。 -/
theorem c3_cancel_30 : seed30 = cadd coll30 (cPOW 2) := by decide
/-- C3：种子 = 碰撞 + β²（N=32）。 -/
theorem c3_cancel_32 : seed32 = cadd coll32 (cPOW 2) := by decide
/-- C3：种子 = 碰撞 + β²（N=34）。 -/
theorem c3_cancel_34 : seed34 = cadd coll34 (cPOW 2) := by decide

/-- 结构事实：h″(N) = h′(N−2)（碰撞元自身也成 β² 链）。 -/
theorem h_chain_30 : h30b = h28a := by rfl
theorem h_chain_32 : h32b = h30a := by rfl
theorem h_chain_34 : h34b = h32a := by rfl

/-! ### 四、A1+A2 复合引理：窗口平移等变 + gap 模式不变 ⇒ 幸存保持 -/

/-- 窗口：谱 S 中与 x 满足窗口条件 w 的元素
（A1 局部性：判据只经窗口访问谱，挡块查询距 h ≤ C < 2）。 -/
def win (S : List CTriple) (w : CTriple → CTriple → Bool) (x : CTriple) : List CTriple :=
  S.filter (w x)

/-- 相邻差（gap 模式）：判据经 A1 局部性只依赖窗口的 gap 模式。 -/
def gaps : List CTriple → List CTriple
  | [] => []
  | [_] => []
  | a :: b :: rest => csub b a :: gaps (b :: rest)

/-- 差平移不变：csub (b+σ) (a+σ) = csub b a。 -/
theorem csub_cadd (a b σ : CTriple) : csub (cadd b σ) (cadd a σ) = csub b a := by
  apply tri_ext
  . exact Int.add_sub_add_right _ _ _
  . exact Int.add_sub_add_right _ _ _
  . exact Int.add_sub_add_right _ _ _

/-- gap 模式平移不变。 -/
theorem gaps_map_add : ∀ (l : List CTriple) (σ : CTriple),
    gaps (l.map (fun s => cadd s σ)) = gaps l := by
  intro l σ
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      show csub (cadd b σ) (cadd a σ) :: gaps ((b :: tl).map (fun s => cadd s σ))
          = csub b a :: gaps (b :: tl)
      rw [csub_cadd, ih]

/-- 窗口平移等变：平移谱上提升点的窗口 = 原窗口的平移
（h 即 A2：提升在窗口尺度上只平移）。 -/
theorem win_map (S : List CTriple) (w : CTriple → CTriple → Bool) (σ x : CTriple)
    (h : ∀ s, w (cadd x σ) (cadd s σ) = w x s) :
    win (S.map (fun s => cadd s σ)) w (cadd x σ)
      = (win S w x).map (fun s => cadd s σ) := by
  induction S with
  | nil => rfl
  | cons s rest ih =>
    have ih' : List.filter (w (cadd x σ)) (List.map (fun t => cadd t σ) rest)
        = List.map (fun t => cadd t σ) (List.filter (w x) rest) := ih
    simp only [win, List.map_cons, List.filter_cons, h s]
    cases hw : w x s with
    | true => simp [ih']
    | false => simp [ih']

/-- 复合证书（A1+A2 ⇒ 幸存保持）：判据 = g ∘ gaps ∘ window 时，
    提升谱上的判据值 = 原谱判据值。
    g ∘ gaps ∘ window 形即 A1（判据局部、只读窗口 gap 模式）；
    hshift 即 A2（提升在窗口尺度上为平移）。 -/
theorem survival_preserved (g : List CTriple → Bool)
    (S : List CTriple) (w : CTriple → CTriple → Bool) (σ x : CTriple)
    (h : ∀ s, w (cadd x σ) (cadd s σ) = w x s) :
    g (gaps (win (S.map (fun s => cadd s σ)) w (cadd x σ)))
      = g (gaps (win S w x)) := by
  rw [win_map S w σ x h, gaps_map_add]

/-! ### 五、A2 提升常数的 ℤ[β] 见证 -/

/-- u 级 5-提升常数 val(c3) = 2+2β+β² = 1+β+β⁴（c3w 见证词值）。 -/
theorem lift_c3 : (2, 2, 1) = cadd (cadd C1e (cPOW 1)) (cPOW 4) := by decide

/-- 四像 h 空间常数：I1 = β。 -/
theorem img_const_I1 : (0, 1, 0) = cPOW 1 := by rfl
/-- 四像 h 空间常数：I2 = 1+β。 -/
theorem img_const_I2 : (1, 1, 0) = cadd C1e (cPOW 1) := by rfl
/-- 四像 h 空间常数：I3 = β²+β−1（F 元素第二像换常数）。 -/
theorem img_const_I3 : (-1, 1, 1) = csub (cadd (cPOW 2) (cPOW 1)) C1e := by decide
/-- 四像 h 空间常数：I4 = β+β²。 -/
theorem img_const_I4 : (0, 1, 1) = cadd (cPOW 1) (cPOW 2) := by rfl

/-! ### 六、公理审计 -/

#print axioms mulB2_eq
#print axioms seedChain_3
#print axioms seed_chain_erratum
#print axioms c1_eq_34
#print axioms c3_cancel_34
#print axioms survival_preserved
#print axioms win_map
#print axioms gaps_map_add
