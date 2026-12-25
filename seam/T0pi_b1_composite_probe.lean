/-!
# T0pi B1 复合收尾探针（R2 第十八轮 Lean 化第三批）

纯 core Lean 4.36，无 Mathlib，零 sorry。
数据来源：c1_certificate_decomposition.md 证书 B1 + c1_receipts_six.txt（CERT-B1/C1）。

B1 证书：I1∩I2=∅——两像常数 (0,1,0) ≠ (1,1,0) 且 β⁷ 单射（第十七轮 det=1 已 Lean）
⇒ 值互异。本批把复合论证一般定理化：

四像（c1 四分解，补记六）：
  I1 = β + β⁵·H1_{N−5}          常数 (0,1,0)
  I2 = (1+β) + β⁵·(H1∖F)        常数 (1,1,0)
  I3 = (β²+β−1) + β⁵·F          常数 (−1,1,1)
  I4 = (β+β²) + β⁷·H1_{N−7}     常数 (0,1,1)

复合收尾：六对像的交全部归约为**显式 h-平移**（⟺ 双向，分量线性）：
  I1∩I2 ⟺ h1 − h2 = β⁻⁵ = (−2,0,1)
  I1∩I3 ⟺ h1 − h3 = (3,1,−2)          （β⁻⁵(β²−1)）
  I2∩I3 ⟺ h2 − h3 = β⁻¹⁰ = (5,1,−3)
  I1∩I4 ⟺ h1 − β²h4 = β⁻³ = (1,1,−1)
  I2∩I4 ⟺ h2 − β²h4 = (3,1,−2)
  I3∩I4 ⟺ h3 − β²h4 = β⁻⁵ = (−2,0,1)
即：像值相等 ⟺ h-对恰为该显式平移——不交性归约为 h-集上平移对不出现
（集合层事实归 B3/Python 回执接口）。碰撞对见证：h28a − β²·h28b = (1,1,−1)
（CERT-C1，N=28），且 β+β⁵·h28a = (β+β²)+β⁷·h28b = coll28 精确命中。

方法注：延续补记之十三/十四的 choice 规避模式——积等式分量提取用
congrArg + simp only [defs] at 展开 + omega；常量三元组先 decide 重写归约；
omega 目标须为 Int 等式，分量目标用 tri_ext 重组。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（复用仓库既有约定） -/

abbrev CTriple := Int × Int × Int

def cadd (x y : CTriple) : CTriple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def csub (x y : CTriple) : CTriple :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def cmul (x y : CTriple) : CTriple :=
  (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
     + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2)

def cmulB (x : CTriple) : CTriple := (x.2.2, x.1, x.2.1 + x.2.2)

/-- 乘 β²：β²·(a+bβ+cβ²) = (b+c) + cβ + (a+b+c)β²。 -/
def cmulB2 (x : CTriple) : CTriple :=
  (x.2.1 + x.2.2, x.2.2, x.1 + x.2.1 + x.2.2)

def C1e : CTriple := (1, 0, 0)

def cPOW : Nat → CTriple
  | 0 => C1e
  | n+1 => cmulB (cPOW n)

theorem pow1 : cPOW 1 = (0, 1, 0) := by decide
theorem pow2 : cPOW 2 = (0, 0, 1) := by decide
theorem pow5 : cPOW 5 = (1, 1, 2) := by decide
theorem pow7 : cPOW 7 = (3, 2, 4) := by decide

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

/-! ### 二、单射配料：β⁵ 与 β⁷ 乘法单射（det=1，证书 B1 引用配料） -/

/-- 乘 β⁵ 在 ℤ[β] 上单射（M₅=[[1,2,3],[1,1,2],[2,3,4]] det=1）。 -/
theorem cmul5_inj (x y : CTriple) : cmul (cPOW 5) x = cmul (cPOW 5) y → x = y := by
  intro h
  cases x with
  | mk a b => cases b with
    | mk b c => cases y with
      | mk a' b' => cases b' with
        | mk b' c' =>
          have e1 : (cmul (cPOW 5) (a, (b, c))).1
              = (cmul (cPOW 5) (a', (b', c'))).1 := congrArg (fun t => t.1) h
          have e2 : (cmul (cPOW 5) (a, (b, c))).2.1
              = (cmul (cPOW 5) (a', (b', c'))).2.1 := congrArg (fun t => t.2.1) h
          have e3 : (cmul (cPOW 5) (a, (b, c))).2.2
              = (cmul (cPOW 5) (a', (b', c'))).2.2 := congrArg (fun t => t.2.2) h
          simp only [cmul, pow5] at e1 e2 e3
          have ha : a = a' := by omega
          have hb : b = b' := by omega
          have hc : c = c' := by omega
          exact tri_ext ha hb hc

/-- 乘 β⁷ 在 ℤ[β] 上单射（M₇=[[3,4,6],[2,3,4],[4,6,9]] det=1）。 -/
theorem cmul7_inj (x y : CTriple) : cmul (cPOW 7) x = cmul (cPOW 7) y → x = y := by
  intro h
  cases x with
  | mk a b => cases b with
    | mk b c => cases y with
      | mk a' b' => cases b' with
        | mk b' c' =>
          have e1 : (cmul (cPOW 7) (a, (b, c))).1
              = (cmul (cPOW 7) (a', (b', c'))).1 := congrArg (fun t => t.1) h
          have e2 : (cmul (cPOW 7) (a, (b, c))).2.1
              = (cmul (cPOW 7) (a', (b', c'))).2.1 := congrArg (fun t => t.2.1) h
          have e3 : (cmul (cPOW 7) (a, (b, c))).2.2
              = (cmul (cPOW 7) (a', (b', c'))).2.2 := congrArg (fun t => t.2.2) h
          simp only [cmul, pow7] at e1 e2 e3
          have ha : a = a' := by omega
          have hb : b = b' := by omega
          have hc : c = c' := by omega
          exact tri_ext ha hb hc

/-! ### 三、像常数（CERT-A3 / img_const_I1..I4） -/

/-- I1 常数 = β。 -/
theorem img_I1 : cPOW 1 = (0, 1, 0) := pow1
/-- I2 常数 = 1+β。 -/
theorem img_I2 : cadd C1e (cPOW 1) = (1, 1, 0) := by decide
/-- I3 常数 = β²+β−1。 -/
theorem img_I3 : csub (cadd (cPOW 2) (cPOW 1)) C1e = (-1, 1, 1) := by decide
/-- I4 常数 = β+β²。 -/
theorem img_I4 : cadd (cPOW 1) (cPOW 2) = (0, 1, 1) := by decide

/-- 两像常数互异（I1 vs I2，证书 B1 的常数配料）。 -/
theorem img_I1_ne_I2 : (0, 1, 0) ≠ (1, 1, 0) := by decide

/-! ### 四、B1 复合：六对像的交 ⟺ 显式 h-平移 -/

/-- **B1 复合（I1∩I2）**：β+β⁵h1 = (1+β)+β⁵h2 ⟺ h1 − h2 = β⁻⁵ = (−2,0,1)。 -/
theorem b1_I1I2 (h1 h2 : CTriple) :
    cadd (cPOW 1) (cmul (cPOW 5) h1)
      = cadd (cadd C1e (cPOW 1)) (cmul (cPOW 5) h2)
    ↔ csub h1 h2 = (-2, 0, 1) := by
  constructor
  . intro heq
    rw [img_I2, pow1, pow5] at heq
    have e1 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).1
        = (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.1
        = (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.2
        = (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub]; omega
    . simp only [csub]; omega
    . simp only [csub]; omega
  . intro hshift
    have s1 : h1.1 - h2.1 = -2 := congrArg (fun t => t.1) hshift
    have s2 : h1.2.1 - h2.2.1 = 0 := congrArg (fun t => t.2.1) hshift
    have s3 : h1.2.2 - h2.2.2 = 1 := congrArg (fun t => t.2.2) hshift
    rw [img_I2, pow1, pow5]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-- **B1 复合（I1∩I3）**：β+β⁵h1 = (β²+β−1)+β⁵h3 ⟺ h1 − h3 = (3,1,−2)。 -/
theorem b1_I1I3 (h1 h3 : CTriple) :
    cadd (cPOW 1) (cmul (cPOW 5) h1)
      = cadd (csub (cadd (cPOW 2) (cPOW 1)) C1e) (cmul (cPOW 5) h3)
    ↔ csub h1 h3 = (3, 1, -2) := by
  constructor
  . intro heq
    rw [img_I3, pow1, pow5] at heq
    have e1 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).1
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.1
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.2
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub]; omega
    . simp only [csub]; omega
    . simp only [csub]; omega
  . intro hshift
    have s1 : h1.1 - h3.1 = 3 := congrArg (fun t => t.1) hshift
    have s2 : h1.2.1 - h3.2.1 = 1 := congrArg (fun t => t.2.1) hshift
    have s3 : h1.2.2 - h3.2.2 = -2 := congrArg (fun t => t.2.2) hshift
    rw [img_I3, pow1, pow5]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-- **B1 复合（I2∩I3）**：(1+β)+β⁵h2 = (β²+β−1)+β⁵h3 ⟺ h2 − h3 = β⁻¹⁰ = (5,1,−3)。 -/
theorem b1_I2I3 (h2 h3 : CTriple) :
    cadd (cadd C1e (cPOW 1)) (cmul (cPOW 5) h2)
      = cadd (csub (cadd (cPOW 2) (cPOW 1)) C1e) (cmul (cPOW 5) h3)
    ↔ csub h2 h3 = (5, 1, -3) := by
  constructor
  . intro heq
    rw [img_I2, img_I3, pow5] at heq
    have e1 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).1
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.1
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.2
        = (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub]; omega
    . simp only [csub]; omega
    . simp only [csub]; omega
  . intro hshift
    have s1 : h2.1 - h3.1 = 5 := congrArg (fun t => t.1) hshift
    have s2 : h2.2.1 - h3.2.1 = 1 := congrArg (fun t => t.2.1) hshift
    have s3 : h2.2.2 - h3.2.2 = -3 := congrArg (fun t => t.2.2) hshift
    rw [img_I2, img_I3, pow5]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-- **B1 复合（I1∩I4）**：β+β⁵h1 = (β+β²)+β⁷h4 ⟺ h1 − β²h4 = β⁻³ = (1,1,−1)
    （碰撞对满足此式，见 b1_I14_collision_witness）。 -/
theorem b1_I1I4 (h1 h4 : CTriple) :
    cadd (cPOW 1) (cmul (cPOW 5) h1)
      = cadd (cadd (cPOW 1) (cPOW 2)) (cmul (cPOW 7) h4)
    ↔ csub h1 (cmulB2 h4) = (1, 1, -1) := by
  constructor
  . intro heq
    rw [img_I4, pow1, pow5, pow7] at heq
    have e1 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (0, 1, 0) (cmul (1, 1, 2) h1)).2.2
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
  . intro hshift
    have s1 : h1.1 - (h4.2.1 + h4.2.2) = 1 := congrArg (fun t => t.1) hshift
    have s2 : h1.2.1 - h4.2.2 = 1 := congrArg (fun t => t.2.1) hshift
    have s3 : h1.2.2 - (h4.1 + h4.2.1 + h4.2.2) = -1 := congrArg (fun t => t.2.2) hshift
    rw [img_I4, pow1, pow5, pow7]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-- **B1 复合（I2∩I4）**：(1+β)+β⁵h2 = (β+β²)+β⁷h4 ⟺ h2 − β²h4 = (3,1,−2)。 -/
theorem b1_I2I4 (h2 h4 : CTriple) :
    cadd (cadd C1e (cPOW 1)) (cmul (cPOW 5) h2)
      = cadd (cadd (cPOW 1) (cPOW 2)) (cmul (cPOW 7) h4)
    ↔ csub h2 (cmulB2 h4) = (3, 1, -2) := by
  constructor
  . intro heq
    rw [img_I2, img_I4, pow5, pow7] at heq
    have e1 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (1, 1, 0) (cmul (1, 1, 2) h2)).2.2
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
  . intro hshift
    have s1 : h2.1 - (h4.2.1 + h4.2.2) = 3 := congrArg (fun t => t.1) hshift
    have s2 : h2.2.1 - h4.2.2 = 1 := congrArg (fun t => t.2.1) hshift
    have s3 : h2.2.2 - (h4.1 + h4.2.1 + h4.2.2) = -2 := congrArg (fun t => t.2.2) hshift
    rw [img_I2, img_I4, pow5, pow7]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-- **B1 复合（I3∩I4）**：(β²+β−1)+β⁵h3 = (β+β²)+β⁷h4 ⟺ h3 − β²h4 = β⁻⁵ = (−2,0,1)。 -/
theorem b1_I3I4 (h3 h4 : CTriple) :
    cadd (csub (cadd (cPOW 2) (cPOW 1)) C1e) (cmul (cPOW 5) h3)
      = cadd (cadd (cPOW 1) (cPOW 2)) (cmul (cPOW 7) h4)
    ↔ csub h3 (cmulB2 h4) = (-2, 0, 1) := by
  constructor
  . intro heq
    rw [img_I3, img_I4, pow5, pow7] at heq
    have e1 : (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).1 := congrArg (fun t => t.1) heq
    have e2 : (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.1
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.1 := congrArg (fun t => t.2.1) heq
    have e3 : (cadd (-1, 1, 1) (cmul (1, 1, 2) h3)).2.2
        = (cadd (0, 1, 1) (cmul (3, 2, 4) h4)).2.2 := congrArg (fun t => t.2.2) heq
    simp only [cadd, cmul] at e1 e2 e3
    apply tri_ext
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
    . simp only [csub, cmulB2]; omega
  . intro hshift
    have s1 : h3.1 - (h4.2.1 + h4.2.2) = -2 := congrArg (fun t => t.1) hshift
    have s2 : h3.2.1 - h4.2.2 = 0 := congrArg (fun t => t.2.1) hshift
    have s3 : h3.2.2 - (h4.1 + h4.2.1 + h4.2.2) = 1 := congrArg (fun t => t.2.2) hshift
    rw [img_I3, img_I4, pow5, pow7]
    apply tri_ext
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega
    . simp only [cadd, cmul]; omega

/-! ### 五、碰撞对见证（CERT-C1，N=28） -/

/-- 碰撞方程的 (h′, h″) 解（CERT-C1）。 -/
def h28a : CTriple := (113, 77, 164)
def h28b : CTriple := (53, 36, 76)

/-- 碰撞对满足 I1∩I4 复合的显式平移：h′ − β²·h″ = β⁻³ = (1,1,−1)。 -/
theorem b1_I14_collision_witness : csub h28a (cmulB2 h28b) = (1, 1, -1) := by decide

/-- 碰撞对两像值精确相等：β+β⁵·h′ = (β+β²)+β⁷·h″ = coll28 = (759,519,1113)。 -/
theorem b1_I14_collision_values :
    cadd (cPOW 1) (cmul (cPOW 5) h28a)
      = cadd (cadd (cPOW 1) (cPOW 2)) (cmul (cPOW 7) h28b) := by decide

/-! ### 六、公理审计 -/

#print axioms cmul5_inj
#print axioms cmul7_inj
#print axioms img_I1_ne_I2
#print axioms b1_I1I2
#print axioms b1_I1I3
#print axioms b1_I2I3
#print axioms b1_I1I4
#print axioms b1_I2I4
#print axioms b1_I3I4
#print axioms b1_I14_collision_witness
#print axioms b1_I14_collision_values
