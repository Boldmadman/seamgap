/-!
# T0pi C 组证书定形探针（R2 第十八轮 Lean 化第二批）

纯 core Lean 4.36，无 Mathlib，零 sorry。
数据来源：c1_receipts_six.txt（CERT-C1/C2/C3）+ c1_certificate_decomposition.md。
上一批（T0pi_seed_collision_shift_probe.lean）落账了具体等式；本批补一般闭式：

1. C1 定形：
   - cmul7_inj：乘 β⁷ 在 ℤ[β] 上单射（M=[[3,4,6],[2,3,4],[4,6,9]] det=1，分量 omega）；
   - partner 闭式：碰撞方程 β⁷h″ = β⁵h′ − β² 的解显式为
     **h″ = (β−1)·h′ − β² + 2**（partner_spec 一般恒等式，全部分量线性）；
   - coll_unique：解唯一（单射 + 闭式复合）；
   - 四层具体见证 partner_28/30/32/34（与 Python 提取三元组逐一吻合）。
2. C2 定形：种子链四步闭式 **r_{N+4} = β⁴·r_N − 2β³**
   （cmulB2 线性 + cmulB2_sq 平方公式 + seedChain_4step）。
3. C1+C2+C3 联合定形：碰撞链闭式 **coll_{N} = β²·coll_{N−2} + (β−1)**
   （coll_chain：由种子链与相消恒等式推出，β⁴−β²−2 = β−1）。

方法注：全程规避 `simp only [Prod.mk.injEq]`（会引入 Classical.choice），
改用 cases + have 分量 defeq 标注 / tri_ext + show+omega；
常量三元组（cPOW k、csub (cPOW 1) C1e、cmulB2 (2,0,0)）先经 decide 重写归约，
避免 omega 撞上未归约投影或非线性项。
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
theorem pow4 : cPOW 4 = (1, 1, 1) := by decide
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

/-! ### 二、C1 定形：β⁷ 单射 + 碰撞伙伴显式闭式 -/

/-- 乘 β⁷ 在 ℤ[β] 上单射（det=1：三分量线性方程组 omega 联立求解）。 -/
theorem cmul7_inj (x y : CTriple) : cmul (cPOW 7) x = cmul (cPOW 7) y → x = y := by
  intro h
  cases x with
  | mk a b => cases b with
    | mk b c => cases y with
      | mk a' b' => cases b' with
        | mk b' c' =>
          have e1 : (cmul (cPOW 7) (a, b, c)).1 = (cmul (cPOW 7) (a', b', c')).1 :=
            congrArg (fun t => t.1) h
          have e2 : (cmul (cPOW 7) (a, b, c)).2.1 = (cmul (cPOW 7) (a', b', c')).2.1 :=
            congrArg (fun t => t.2.1) h
          have e3 : (cmul (cPOW 7) (a, b, c)).2.2 = (cmul (cPOW 7) (a', b', c')).2.2 :=
            congrArg (fun t => t.2.2) h
          simp only [cmul, pow7] at e1 e2 e3
          have ha : a = a' := by omega
          have hb : b = b' := by omega
          have hc : c = c' := by omega
          exact tri_ext ha hb hc

/-- 碰撞伙伴闭式：h″ = (β−1)·h′ − β² + 2。 -/
def partner (h : CTriple) : CTriple :=
  csub (cadd (cmul (csub (cPOW 1) C1e) h) (2, 0, 0)) (cPOW 2)

/-- 伙伴闭式满足碰撞方程：β⁷·((β−1)h′ − β² + 2) = β⁵h′ − β²（一般恒等式）。 -/
theorem partner_spec (h : CTriple) :
    cmul (cPOW 7) (partner h) = csub (cmul (cPOW 5) h) (cPOW 2) := by
  cases h with
  | mk p q => cases q with
    | mk q r =>
      have hp : partner (p, (q, r)) = (r - p + 2, p - q, q - 1) := by
        show csub (cadd (cmul (csub (cPOW 1) C1e) (p, (q, r))) (2, 0, 0)) (cPOW 2)
            = (r - p + 2, p - q, q - 1)
        rw [show csub (cPOW 1) C1e = (-1, 1, 0) from by decide,
            show cPOW 2 = (0, 0, 1) from by decide]
        apply tri_ext
        . show ((-1) * p + 1 * r + 0 * q + 0 * r + 2) - 0 = r - p + 2
          omega
        . show ((-1) * q + 1 * p + 0 * r) + 0 - 0 = p - q
          omega
        . show ((-1) * r + 1 * q + 0 * p + 1 * r + 0 * q + 0 * r) + 0 - 1 = q - 1
          omega
      rw [hp]
      rw [show cPOW 7 = (3, 2, 4) from by decide,
          show cPOW 5 = (1, 1, 2) from by decide,
          show cPOW 2 = (0, 0, 1) from by decide]
      apply tri_ext
      . show 3 * (r - p + 2) + 2 * (q - 1) + 4 * (p - q) + 4 * (q - 1)
            = (1 * p + 1 * r + 2 * q + 2 * r) - 0
        omega
      . show 3 * (p - q) + 2 * (r - p + 2) + 4 * (q - 1)
            = (1 * q + 1 * p + 2 * r) - 0
        omega
      . show 3 * (q - 1) + 2 * (p - q) + 4 * (r - p + 2)
              + 2 * (q - 1) + 4 * (p - q) + 4 * (q - 1)
            = (1 * r + 1 * q + 2 * p + 1 * r + 2 * q + 2 * r) - 1
        omega

/-- C1 定形：碰撞方程的解唯一，且显式等于伙伴闭式。 -/
theorem coll_unique (h x : CTriple)
    (hx : cmul (cPOW 7) x = csub (cmul (cPOW 5) h) (cPOW 2)) : x = partner h := by
  apply cmul7_inj
  rw [partner_spec h]
  exact hx

/-- 碰撞方程的 (h′, h″) 解（CERT-C1，N=28/30/32/34）。 -/
def h28a : CTriple := (113, 77, 164)
def h28b : CTriple := (53, 36, 76)
def h30a : CTriple := (242, 165, 353)
def h30b : CTriple := (113, 77, 164)
def h32a : CTriple := (519, 354, 759)
def h32b : CTriple := (242, 165, 353)
def h34a : CTriple := (1114, 760, 1631)
def h34b : CTriple := (519, 354, 759)

/-- 伙伴闭式在四偶数层与 Python 提取三元组逐一吻合。 -/
theorem partner_28 : partner h28a = h28b := by decide
theorem partner_30 : partner h30a = h30b := by decide
theorem partner_32 : partner h32a = h32b := by decide
theorem partner_34 : partner h34a = h34b := by decide

/-! ### 三、C2 定形：种子链四步闭式 r_{N+4} = β⁴·r_N − 2β³ -/

/-- 乘 β² 对加法线性。 -/
theorem cmulB2_add (x y : CTriple) :
    cmulB2 (cadd x y) = cadd (cmulB2 x) (cmulB2 y) := by
  apply tri_ext
  . show (x.2.1 + y.2.1) + (x.2.2 + y.2.2) = (x.2.1 + x.2.2) + (y.2.1 + y.2.2)
    omega
  . show x.2.2 + y.2.2 = x.2.2 + y.2.2
    omega
  . show (x.1 + y.1) + (x.2.1 + y.2.1) + (x.2.2 + y.2.2)
        = (x.1 + x.2.1 + x.2.2) + (y.1 + y.2.1 + y.2.2)
    omega

/-- 乘 β² 对减法线性。 -/
theorem cmulB2_sub (x y : CTriple) :
    cmulB2 (csub x y) = csub (cmulB2 x) (cmulB2 y) := by
  apply tri_ext
  . show (x.2.1 - y.2.1) + (x.2.2 - y.2.2) = (x.2.1 + x.2.2) - (y.2.1 + y.2.2)
    omega
  . show x.2.2 - y.2.2 = x.2.2 - y.2.2
    omega
  . show (x.1 - y.1) + (x.2.1 - y.2.1) + (x.2.2 - y.2.2)
        = (x.1 + x.2.1 + x.2.2) - (y.1 + y.2.1 + y.2.2)
    omega

/-- 平方公式：β²·(β²·t) = β⁴·t（分量核对，无结合律需求）。 -/
theorem cmulB2_sq (t : CTriple) : cmulB2 (cmulB2 t) = cmul (cPOW 4) t := by
  rw [show cPOW 4 = (1, 1, 1) from by decide]
  cases t with
  | mk a b => cases b with
    | mk b c =>
      apply tri_ext
      . simp only [cmulB2, cmul]; omega
      . simp only [cmulB2, cmul]; omega
      . simp only [cmulB2, cmul]; omega

/-- 种子链递推（两步 β² 缩放减 2）。 -/
def seedChain : Nat → CTriple
  | 0 => (759, 519, 1114)
  | n+1 => csub (cmulB2 (seedChain n)) (2, 0, 0)

/-- C2 定形：种子链四步闭式 r_{N+4} = β⁴·r_N − 2β³（2β³ = (2,0,2)）。 -/
theorem seedChain_4step (n : Nat) :
    seedChain (n + 2) = csub (cmul (cPOW 4) (seedChain n)) (2, 0, 2) := by
  show csub (cmulB2 (csub (cmulB2 (seedChain n)) (2, 0, 0))) (2, 0, 0)
      = csub (cmul (cPOW 4) (seedChain n)) (2, 0, 2)
  rw [cmulB2_sub, cmulB2_sq,
      show cPOW 4 = (1, 1, 1) from by decide,
      show cmulB2 (2, 0, 0) = (0, 0, 2) from by decide]
  apply tri_ext
  . simp only [cmul, csub]; omega
  . simp only [cmul, csub]; omega
  . simp only [cmul, csub]; omega

/-- 四步闭式在具体层核对（r32 = β⁴·r28 − 2β³）。 -/
theorem seedChain_4step_check :
    csub (cmul (cPOW 4) (759, 519, 1114)) (2, 0, 2) = (3504, 2392, 5137) := by decide

/-! ### 四、C1+C2+C3 联合定形：碰撞链闭式 coll_N = β²·coll_{N−2} + (β−1) -/

/-- 联合定形：若种子 = 碰撞 + β²（C3）、下一代种子 = β²·种子 − 2（C2）、
    下一代碰撞 = 种子′ − β²（C1），则碰撞链满足 coll′ = β²·coll + (β−1)
    （β⁴ − β² − 2 = β−1）。 -/
theorem coll_chain (coll seed coll' seed' : CTriple)
    (h1 : seed = cadd coll (cPOW 2))
    (h2 : coll' = csub seed' (cPOW 2))
    (h3 : seed' = csub (cmulB2 seed) (2, 0, 0)) :
    coll' = cadd (cmulB2 coll) (csub (cPOW 1) C1e) := by
  subst h2
  subst h3
  subst h1
  rw [cmulB2_add,
      show cPOW 2 = (0, 0, 1) from by decide,
      show csub (cPOW 1) C1e = (-1, 1, 0) from by decide]
  apply tri_ext
  . simp only [cmulB2, cadd, csub]; omega
  . simp only [cmulB2, cadd, csub]; omega
  . simp only [cmulB2, cadd, csub]; omega

/-- 碰撞元素三元组（CERT-C1/C3，N=28/30/32/34）。 -/
def coll28 : CTriple := (759, 519, 1113)
def coll30 : CTriple := (1631, 1114, 2391)
def coll32 : CTriple := (3504, 2392, 5136)
def coll34 : CTriple := (7527, 5137, 11032)

/-- 碰撞链闭式在具体层核对：coll30 = β²·coll28 + (β−1)。 -/
theorem coll_chain_check :
    cadd (cmulB2 coll28) (csub (cPOW 1) C1e) = coll30 := by decide
/-- 碰撞链闭式核对：coll32 = β²·coll30 + (β−1)。 -/
theorem coll_chain_check2 :
    cadd (cmulB2 coll30) (csub (cPOW 1) C1e) = coll32 := by decide
/-- 碰撞链闭式核对：coll34 = β²·coll32 + (β−1)。 -/
theorem coll_chain_check3 :
    cadd (cmulB2 coll32) (csub (cPOW 1) C1e) = coll34 := by decide

/-! ### 五、公理审计 -/

#print axioms cmul7_inj
#print axioms partner_spec
#print axioms coll_unique
#print axioms partner_34
#print axioms cmulB2_sq
#print axioms seedChain_4step
#print axioms coll_chain
#print axioms coll_chain_check3
