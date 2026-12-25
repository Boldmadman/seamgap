/-!
# 探针八：纯 core 极限包——∀s 干扰、一般宽度分解、β⁷ 单射与代数桥（R2 第十七轮）

约束：严禁 import Mathlib，只用纯 Lean 4 核心库。第十六轮确认 cmul 结合律
（degree-3 AC 恒等式）超出 simp/grind 能力，本探针全程绕开结合律：
所有恒等式保持「具体 × 符号」线性形式，分量归约交给 omega。

## 战果

1. **cmul 交换律攻克**（degree-2 AC，simp AC 集合通过）；
2. **β⁷ 乘法单射性**：cPOW 7 = (3,2,4)，伴随行列式 det = 1，
   三分量线性方程组由 omega 关闭——ℤ[β] 中 β⁷ 可左消去；
3. **∀s 干扰定理**：w − (u+β²) = β⁻³ 从 N=13 实例推广为对一切高层词 s 成立
   （分量相消，线性）；
4. **一般宽度数字分解引理**：evalMask (7+k) m = 低位 7 块 + β⁷·高位 k 词，
   对一切 k 成立。关键新引理 evalMask_mod（一般宽度取模不变性，
   手写无 choice 的余数证明：div_add_mod + add_mul_div_left +
   add_mul_mod_self_right + mod_eq_of_lt，omega 无法自行传播跨整除的余数关系）
   + 宽度 8 剥开引理（256 例 ite 穷举，repeat' split）；
5. **代数桥定理**：若 m 的低位块为 c3（掩码 19）且 evalMask (7+k) m = u
   （N=13 F 元素），则高位词必为 (0,1,4) = β + 4β²——
   由 u − c3 = β⁷·(0,1,4)（具体恒等式）与 β⁷ 单射性强制。
   而 (0,1,4) 不是任何 0/1 词的值（chkBelow 穷举），故 c3 缺位获得
   代数解释：不是穷举巧合，而是 β⁷ 单射 + 缺位三元组不可达的必然。

## 遗留

完整 ℤ[β] 无零因子 / 表示唯一性（c ≠ 0 情形归结为三次 Diophantine 曲线）
仍为研究级子项目；cmul 结合律的 degree-3 AC 证明未攻克（不阻塞本探针）。

公理面（已实测）：全部 12 条审计引理均为 [propext] 或 [propext, Quot.sound]，
零 Classical.choice。关键纪律：simp only / rw 一旦作用于**积等式**
（Prod.mk.injEq 模式）即引入 choice；改用 obtain 分量 + congrArg 抽取 +
Prod.ext（已验证无公理）+ 分量算术（show + omega）即可全程规避。
-/

/-! ### 一、cubic ℤ[β] 三元组算术（β³ = β²+1） -/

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

/-! ### 二、线性分量引理（绕开结合律的工具箱） -/

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  calc a * (b * c) = (a * b) * c := (Int.mul_assoc a b c).symm
    _ = (b * a) * c := by rw [Int.mul_comm a b]
    _ = b * (a * c) := Int.mul_assoc b a c

theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  calc a + (b + c) = (a + b) + c := (Int.add_assoc a b c).symm
    _ = (b + a) + c := by rw [Int.add_comm a b]
    _ = b + (a + c) := Int.add_assoc b a c

set_option maxHeartbeats 2000000 in
/-- cmul 交换律：degree-2 AC，simp AC 集合攻克（第十六轮战果）。 -/
theorem cmul_comm (x y : CTriple) : cmul x y = cmul y x := by
  simp [cmul, Prod.mk.injEq, Int.mul_comm, int_mul_left_comm,
    Int.add_comm, Int.add_assoc, int_add_left_comm]

theorem cadd_C0r (x : CTriple) : cadd x C0 = x := by simp [cadd, C0]

theorem cadd_assoc (x y z : CTriple) : cadd (cadd x y) z = cadd x (cadd y z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (x.1 + y.1) + z.1 = x.1 + (y.1 + z.1)
    omega
  · show (x.2.1 + y.2.1) + z.2.1 = x.2.1 + (y.2.1 + z.2.1)
    omega
  · show (x.2.2 + y.2.2) + z.2.2 = x.2.2 + (y.2.2 + z.2.2)
    omega

theorem cmulB_cadd (x y : CTriple) : cmulB (cadd x y) = cadd (cmulB x) (cmulB y) := by
  obtain ⟨x1, x21, x22⟩ := x; obtain ⟨y1, y21, y22⟩ := y
  simp [cadd, cmulB, Int.add_assoc, int_add_left_comm]

theorem cmulB_cmul_cPOW7 (x : CTriple) :
    cmulB (cmul (cPOW 7) x) = cmul (cPOW 8) x := by
  have h7 : cPOW 7 = (3, 2, 4) := by decide
  have h8 : cPOW 8 = (4, 3, 6) := by decide
  rw [h7, h8]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [cmulB, cmul]; omega
  · simp only [cmulB, cmul]; omega
  · simp only [cmulB, cmul]; omega

theorem cmul_cmulB_cPOW7 (x : CTriple) :
    cmul (cPOW 7) (cmulB x) = cmul (cPOW 8) x := by
  have h7 : cPOW 7 = (3, 2, 4) := by decide
  have h8 : cPOW 8 = (4, 3, 6) := by decide
  rw [h7, h8]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [cmulB, cmul]; omega
  · simp only [cmulB, cmul]; omega
  · simp only [cmulB, cmul]; omega

theorem cmul_cadd_cPOW7 (x y : CTriple) :
    cmul (cPOW 7) (cadd x y) = cadd (cmul (cPOW 7) x) (cmul (cPOW 7) y) := by
  have h7 : cPOW 7 = (3, 2, 4) := by decide
  rw [h7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [cadd, cmul]; omega
  · simp only [cadd, cmul]; omega
  · simp only [cadd, cmul]; omega

/-- cadd 等式右端的分量消去：cadd A T = U → T = csub U A（线性）。 -/
theorem cadd_eq_sub (A T U : CTriple) (h : cadd A T = U) : T = csub U A := by
  have e1 : A.1 + T.1 = U.1 := congrArg Prod.fst h
  have e2 : A.2.1 + T.2.1 = U.2.1 := congrArg (fun t => t.2.1) h
  have e3 : A.2.2 + T.2.2 = U.2.2 := congrArg (fun t => t.2.2) h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show T.1 = U.1 - A.1
    omega
  · show T.2.1 = U.2.1 - A.2.1
    omega
  · show T.2.2 = U.2.2 - A.2.2
    omega

/-! ### 三、β⁷ 乘法单射性（伴随行列式 det = 1 + omega） -/

/-- β⁷ = (3,2,4)，乘法矩阵 [[3,4,6],[2,3,4],[4,6,9]] 行列式为 1，
    故 β⁷ 可左消去——ℤ[β] 单射性的一般形式降级为此线性可行情形。
    证明绕开 simp/rw 于积等式（二者会引入 Classical.choice），
    改用 congrArg 分量抽取 + Prod.ext（无公理）。 -/
theorem cmul_cPOW7_inj : ∀ x y : CTriple, cmul (cPOW 7) x = cmul (cPOW 7) y → x = y := by
  intro x y h
  have h7 : cPOW 7 = (3, 2, 4) := by decide
  rw [h7] at h
  have e1 : 3 * x.1 + 2 * x.2.2 + 4 * x.2.1 + 4 * x.2.2
      = 3 * y.1 + 2 * y.2.2 + 4 * y.2.1 + 4 * y.2.2 := congrArg Prod.fst h
  have e2 : 3 * x.2.1 + 2 * x.1 + 4 * x.2.2 = 3 * y.2.1 + 2 * y.1 + 4 * y.2.2 :=
    congrArg (fun t => t.2.1) h
  have e3 : 3 * x.2.2 + 2 * x.2.1 + 4 * x.1 + 2 * x.2.2 + 4 * x.2.1 + 4 * x.2.2
      = 3 * y.2.2 + 2 * y.2.1 + 4 * y.1 + 2 * y.2.2 + 4 * y.2.1 + 4 * y.2.2 :=
    congrArg (fun t => t.2.2) h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

/-! ### 四、掩码求值与一般宽度取模不变性 -/

def cbit (m : Nat) : CTriple := if m % 2 = 1 then C1 else C0

/-- evalMask w m：m 的二进制位（低位在前）作为 0/1 数字对 β^0..β^{w−1} 求值。 -/
def evalMask : Nat → Nat → CTriple
  | 0, _ => C0
  | n+1, m => cadd (cbit m) (cmulB (evalMask n (m / 2)))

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

theorem cbit_congr {x y : Nat} (h : x % 2 = y % 2) : cbit x = cbit y := by
  simp only [cbit, h]

/-- 一般宽度取模不变性：evalMask 只依赖 m mod 2^w。
    关键：omega 无法自行传播跨整除的余数关系，
    需显式 Nat.mod_mod_of_dvd / Nat.mod_mul_right_div_self。 -/
theorem evalMask_mod : ∀ n m : Nat, evalMask n m = evalMask n (m % 2 ^ n) := by
  intro n
  induction n with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    have h2k : 2 ^ (k+1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hk : 0 < 2 ^ k := Nat.two_pow_pos k
    have hd : 2 ∣ 2 ^ (k+1) := by rw [h2k]; exact ⟨2 ^ k, rfl⟩
    have h1 : m % 2 = (m % 2 ^ (k+1)) % 2 := (Nat.mod_mod_of_dvd m hd).symm
    have h2 : (m % 2 ^ (k+1)) / 2 = (m / 2) % 2 ^ k := by
      have heq : m = m % (2 * 2 ^ k) + 2 * (2 ^ k * (m / (2 * 2 ^ k))) := by
        rw [Nat.add_comm, ← Nat.mul_assoc, Nat.div_add_mod m (2 * 2 ^ k)]
      have hR : m % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt m (by omega)
      have hdm : 2 * (m % (2 * 2 ^ k) / 2) + m % (2 * 2 ^ k) % 2 = m % (2 * 2 ^ k) :=
        Nat.div_add_mod _ 2
      have hmod2 : m % (2 * 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      have hlt2 : m % (2 * 2 ^ k) / 2 < 2 ^ k := by omega
      have hstep : m / 2 = m % (2 * 2 ^ k) / 2 + 2 ^ k * (m / (2 * 2 ^ k)) := by
        conv =>
          lhs
          rw [heq]
        rw [Nat.add_mul_div_left _ _ (by omega)]
      have hfin : (m / 2) % 2 ^ k = m % (2 * 2 ^ k) / 2 := by
        rw [hstep, Nat.mul_comm (2 ^ k) (m / (2 * 2 ^ k)), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hlt2]
      rw [h2k, hfin]
    show cadd (cbit m) (cmulB (evalMask k (m / 2)))
       = cadd (cbit (m % 2 ^ (k+1))) (cmulB (evalMask k ((m % 2 ^ (k+1)) / 2)))
    simp only [cbit]
    rw [h1, h2, ih (m / 2)]

/-! ### 五、宽度 8 剥开引理（256 例 ite 穷举） -/

/-- 宽度 8 分解（剥开形式）：位 0 + β·(位 1..7 词) = 低 7 位词 + β⁷·位 7。 -/
theorem decomp8' (m : Nat) :
    cadd (cbit m) (cmulB (evalMask 7 ((m / 2) % 128)))
      = cadd (evalMask 7 (m % 128)) (cmul (cPOW 7) (cbit (m / 128))) := by
  simp only [evalMask]
  have L1 : cbit ((m / 2) % 128) = cbit (m / 2) := cbit_congr (by omega)
  have L2 : cbit ((m / 2) % 128 / 2) = cbit (m / 4) := cbit_congr (by omega)
  have L3 : cbit ((m / 2) % 128 / 2 / 2) = cbit (m / 8) := cbit_congr (by omega)
  have L4 : cbit ((m / 2) % 128 / 2 / 2 / 2) = cbit (m / 16) := cbit_congr (by omega)
  have L5 : cbit ((m / 2) % 128 / 2 / 2 / 2 / 2) = cbit (m / 32) := cbit_congr (by omega)
  have L6 : cbit ((m / 2) % 128 / 2 / 2 / 2 / 2 / 2) = cbit (m / 64) := cbit_congr (by omega)
  have L7 : cbit ((m / 2) % 128 / 2 / 2 / 2 / 2 / 2 / 2) = cbit (m / 128) := cbit_congr (by omega)
  have R0 : cbit (m % 128) = cbit m := cbit_congr (by omega)
  have R1 : cbit (m % 128 / 2) = cbit (m / 2) := cbit_congr (by omega)
  have R2 : cbit (m % 128 / 2 / 2) = cbit (m / 4) := cbit_congr (by omega)
  have R3 : cbit (m % 128 / 2 / 2 / 2) = cbit (m / 8) := cbit_congr (by omega)
  have R4 : cbit (m % 128 / 2 / 2 / 2 / 2) = cbit (m / 16) := cbit_congr (by omega)
  have R5 : cbit (m % 128 / 2 / 2 / 2 / 2 / 2) = cbit (m / 32) := cbit_congr (by omega)
  have R6 : cbit (m % 128 / 2 / 2 / 2 / 2 / 2 / 2) = cbit (m / 64) := cbit_congr (by omega)
  simp only [L1, L2, L3, L4, L5, L6, L7, R0, R1, R2, R3, R4, R5, R6]
  simp only [cbit]
  repeat' split
  all_goals simp [cadd, cmulB, cmul, cPOW, C0, C1]

/-- 宽度 8 分解（掩码形式）。 -/
theorem decomp8_mask (m : Nat) :
    evalMask 8 m = cadd (evalMask 7 (m % 128)) (cmul (cPOW 7) (cbit (m / 128))) := by
  show cadd (cbit m) (cmulB (evalMask 7 (m / 2))) = _
  rw [evalMask_mod 7 (m / 2)]
  exact decomp8' m

/-! ### 六、一般宽度数字分解引理（低宽固定 7，高位词任意 k） -/

/-- **一般宽度分解**：evalMask (7+k) m = 低位 7 块 + β⁷·高位 k 词，对一切 k 成立。
    归纳步只需：cmulB 分配（线性）、cPOW 7 具体平移（线性）、宽度 8 剥开引理。 -/
theorem decomp_gen : ∀ k m : Nat, evalMask (7 + k) m =
    cadd (evalMask 7 (m % 128)) (cmul (cPOW 7) (evalMask k (m / 128))) := by
  intro k
  induction k with
  | zero =>
    intro m
    have h0 : evalMask 0 (m / 128) = C0 := rfl
    have hc : cmul (cPOW 7) C0 = C0 := by decide
    rw [evalMask_mod 7 m, h0, hc, cadd_C0r]
  | succ k ih =>
    intro m
    have hd1 : (m / 2) / 128 = m / 256 := by omega
    have hd2 : (m / 128) / 2 = m / 256 := by omega
    have hs1 := cmulB_cmul_cPOW7 (evalMask k (m / 256))
    have hs2 := cmul_cmulB_cPOW7 (evalMask k (m / 256))
    have hL : evalMask (7 + (k + 1)) m
        = cadd (cbit m) (cmulB (evalMask (7 + k) (m / 2))) := rfl
    rw [hL, ih (m / 2), cmulB_cadd, hd1, hs1, ← cadd_assoc, decomp8' m, cadd_assoc]
    have hR : cmul (cPOW 7) (evalMask (k + 1) (m / 128))
        = cadd (cmul (cPOW 7) (cbit (m / 128))) (cmul (cPOW 8) (evalMask k (m / 256))) := by
      show cmul (cPOW 7) (cadd (cbit (m / 128)) (cmulB (evalMask k ((m / 128) / 2)))) = _
      rw [hd2, cmul_cadd_cPOW7, hs2]
    rw [hR]

/-- 宽度 14 特例（F13 所需口径）。 -/
theorem decomp14 (m : Nat) :
    evalMask 14 m = cadd (evalMask 7 (m % 128)) (cmul (cPOW 7) (evalMask 7 (m / 128))) :=
  decomp_gen 7 m

/-! ### 七、∀s 干扰定理（差值与高层词无关） -/

/-- **∀s 干扰定理**：w = c3 + β⁷·s 与 u = c2 + β⁷·s 的差
    w − (u+β²) = β⁻³ = (1,1,−1)，对一切高层词 s ∈ ℤ[β] 成立。
    证明纯线性：分量相消，无需结合律。 -/
theorem interference_forall_s : ∀ s : CTriple,
    csub (cadd (evalMask 7 19) (cmul (cPOW 7) s))
         (cadd (cadd (evalMask 7 7) (cmul (cPOW 7) s)) (cPOW 2))
      = (1, 1, -1) := by
  intro s
  have hcancel : ∀ (A B T P : CTriple),
      csub (cadd A T) (cadd (cadd B T) P) = csub A (cadd B P) := by
    intro A B T P
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (A.1 + T.1) - ((B.1 + T.1) + P.1) = A.1 - (B.1 + P.1)
      omega
    · show (A.2.1 + T.2.1) - ((B.2.1 + T.2.1) + P.2.1) = A.2.1 - (B.2.1 + P.2.1)
      omega
    · show (A.2.2 + T.2.2) - ((B.2.2 + T.2.2) + P.2.2) = A.2.2 - (B.2.2 + P.2.2)
      omega
  rw [hcancel]
  decide

/-! ### 八、代数桥定理与 c3 缺位的代数解释 -/

/-- N=13 F 元素掩码（低位块 c1）。 -/
def mF1 : Nat := 4867

/-- 桥梁常量：u − c3 = β⁷·(0,1,4)（具体恒等式，数值验证 (28,19,42)）。 -/
theorem bridge_const :
    csub (evalMask 14 mF1) (evalMask 7 19) = cmul (cPOW 7) (0, 1, 4) := by decide

/-- **代数桥定理**：若 m 的低位块为 c3（掩码 19）且 evalMask (7+k) m = u，
    则高位词必为 (0,1,4) = β + 4β²——由 β⁷ 单射性强制，与 k 无关。 -/
theorem rep_implies_high : ∀ (k m : Nat), m % 128 = 19 →
    evalMask (7 + k) m = evalMask 14 mF1 → evalMask k (m / 128) = (0, 1, 4) := by
  intro k m h19 hu
  have hde := decomp_gen k m
  rw [hde, h19] at hu
  have hT : cmul (cPOW 7) (evalMask k (m / 128)) = csub (evalMask 14 mF1) (evalMask 7 19) :=
    cadd_eq_sub _ _ _ hu
  exact cmul_cPOW7_inj _ _ (hT.trans bridge_const)

/-- **一般宽度缺位包装**：只要 (0,1,4) 不是 k 位 0/1 词的值（chkBelow 穷举），
    就不存在低位块为 c3 的宽度 7+k 表示。 -/
theorem no_c3_width : ∀ (k : Nat), chkBelow (2 ^ k) k (0, 1, 4) = true →
    ∀ m, m % 128 = 19 → evalMask (7 + k) m = evalMask 14 mF1 → False := by
  intro k hk m h19 heq
  have h := rep_implies_high k m h19 heq
  have hmod : evalMask k (m / 128) = evalMask k ((m / 128) % 2 ^ k) := evalMask_mod k (m / 128)
  have hlt : (m / 128) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hcontra := chkBelow_spec (2 ^ k) k (0, 1, 4) hk ((m / 128) % 2 ^ k) hlt
  exact hcontra (hmod ▸ h)

/-- 实例化 k=7：宽度 14 的 c3 缺位获得代数解释——
    高位词被迫等于 (0,1,4)，而它在 7 位窗口内不可达（128 例穷举）。 -/
theorem no_c3_width7 : ∀ m, m % 128 = 19 → evalMask 14 m = evalMask 14 mF1 → False :=
  no_c3_width 7 (by decide)

/-- 宽度 14 缺位推论（与第十五轮 chkLow7 穷举口径一致，现为代数必然）。 -/
theorem F13_no_c3_algebraic : ∀ m, m < 2 ^ 14 → m % 128 = 19 →
    evalMask 14 m ≠ evalMask 14 mF1 := by
  intro m hm h19 heq
  have h14 : 2 ^ 14 = 16384 := by decide
  rw [h14] at hm
  have hlt : m / 128 < 128 := by omega
  have h := rep_implies_high 7 m h19 heq
  have hcontra := chkBelow_spec 128 7 (0, 1, 4) (by decide) (m / 128) hlt
  exact hcontra h

/-! ### 九、公理审计 -/

#print axioms cmul_comm
#print axioms cmul_cPOW7_inj
#print axioms evalMask_mod
#print axioms decomp8'
#print axioms decomp8_mask
#print axioms decomp_gen
#print axioms decomp14
#print axioms interference_forall_s
#print axioms rep_implies_high
#print axioms no_c3_width
#print axioms no_c3_width7
#print axioms F13_no_c3_algebraic
