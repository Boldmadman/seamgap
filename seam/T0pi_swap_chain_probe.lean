/-!
# T0pi 交换形式化与闭式借位链探针（R2 第八轮 Lean 化）

纯 core Lean 4.36，无 Mathlib，零 sorry。

数学内容（β = 9/5，层 N，权重 w_i = 9^i·5^{N−i}，w_0 = 5^N）：

1. 交换形式化（一般定理，任意权重函数）：
   T1 exchange_intrusive  兼容交换存在（ε 逐位兼容 + 0 < Σε_i·w_i < w_0）
                          ⟹ 存在子集和 x 严格落在 (u, u+w_0) 内。
   T2 intrusive_exchange  子集和 x ∈ (u, u+w_0) ⟹ 存在兼容交换 ε：
                          0 < Σε_i·w_i < w_0 且 x = u + Σε_i·w_i。
   合起来即第八轮的「侵入和存在 ⟺ 交换存在」（交换存在 ⟺ 两侧子集和
   未被 w_0 分离）的位级形式。

2. 闭式借位链（11110 / 00001 因子的固定顶段与 a ≤ 1 闭式，常数全部
   为精确整数，与 borrow_chain_proof.py 逐一核对）：
   chainB_top_sum         11110 顶段（位置 a）净余恒等式：
                          Σ ε_i·w_i = 88976·9^{2a+2}·5^{N−2a−10}。
   六条 a ≤ 1 闭式链（B/a=0、A/a=0、B/a=1×2、A/a=1×2）：
                          δ = C·5^{N−k} 且 C < 5^k，故全部落入 (0, w_0)。
   factorB0_intrusive / factorA0_intrusive：
                          模式 σ 含 11110（a=0）或 00001（a=0）时，
                          u(σ) 与 u(σ)+w_0 之间必有层谱 Dnum 9 5 N 中的点
                          （即 gap < w_0）。
-/

/-! ### 基础引理 -/

theorem pow_succ_l (q k : Nat) : q ^ (k + 1) = q ^ k * q := by
  have h : q ^ (k + 1) = q ^ (1 + k) := by rw [Nat.add_comm]
  rw [h, Nat.pow_add, Nat.pow_one, Nat.mul_comm]

theorem one_le_pow_two (b : Nat) (hb : 1 ≤ b) : ∀ n, 1 ≤ b ^ n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [pow_succ_l]
    have h1 : 1 * b ≤ b ^ k * b := Nat.mul_le_mul_right b ih
    have h2 : 1 ≤ 1 * b := by rw [Nat.one_mul]; exact hb
    exact Nat.le_trans h2 h1

theorem pow_pos_two (b : Nat) (hb : 0 < b) : ∀ n, 0 < b ^ n := fun n =>
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_pow_two b hb n)

/-! ### 通用框架：位向量子集和与符号和 -/

/-- 权重函数 w 在位向量 b 前 k 位上的子集和。 -/
def evalW (w : Nat → Nat) (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => evalW w b k + if b k then w k else 0

/-- 符号和 Σ_{i<k} ε i · w i（整数）。 -/
def sigSum (w : Nat → Nat) (ε : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sigSum w ε k + ε k * (w k : Int)

/-- T1 交换 ⟹ 侵入和：兼容 ε 且 0 < Σε_i·w_i < w_0 时，
    u + Σε_i·w_i 是落在 (u, u+w_0) 内的子集和。 -/
theorem exchange_intrusive (w : Nat → Nat) (b : Nat → Bool) (K w0 : Nat) (δ : Int)
    (ε : Nat → Int)
    (hcompat : ∀ i, i < K →
      (ε i = 1 ∧ b i = false) ∨ (ε i = -1 ∧ b i = true) ∨ ε i = 0)
    (hδ : δ = sigSum w ε K)
    (hb1 : 0 < δ) (hb2 : δ < (w0 : Int)) :
    ∃ c : Nat → Bool, (evalW w c K : Int) = (evalW w b K : Int) + δ ∧
      ((evalW w b K : Int) < (evalW w c K : Int) ∧
       (evalW w c K : Int) < (evalW w b K : Int) + (w0 : Int)) := by
  have key : ∀ k, k ≤ K →
      evalW w (fun i => if ε i = 1 then true else if ε i = -1 then false else b i) k
      = evalW w b k + sigSum w ε k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ n ihn =>
      intro hk
      have ihn' := ihn (Nat.le_of_succ_le hk)
      have hn : n < K := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hk
      rcases hcompat n hn with ⟨he1, he2⟩ | ⟨he1, he2⟩ | he1
      · simp only [evalW, sigSum, Int.natCast_add]
        rw [ihn']
        simp [he1, he2] <;> omega
      · simp only [evalW, sigSum, Int.natCast_add]
        rw [ihn']
        simp [he1, he2] <;> omega
      · cases hb : b n with
        | true =>
          simp only [evalW, sigSum, Int.natCast_add]
          rw [ihn']
          simp [he1, hb] <;> omega
        | false =>
          simp only [evalW, sigSum, Int.natCast_add]
          rw [ihn']
          simp [he1, hb] <;> omega
  refine ⟨fun i => if ε i = 1 then true else if ε i = -1 then false else b i, ?_, ?_, ?_⟩
  · rw [hδ]
    exact key K (Nat.le_refl K)
  · have hk := key K (Nat.le_refl K)
    rw [hδ] at hb1 hb2
    omega
  · have hk := key K (Nat.le_refl K)
    rw [hδ] at hb1 hb2
    omega

/-- T2 侵入和 ⟹ 交换：子集和 x ∈ (u, u+w_0) 给出兼容交换 ε，
    0 < Σε_i·w_i < w_0 且 x = u + Σε_i·w_i。 -/
theorem intrusive_exchange (w : Nat → Nat) (b c : Nat → Bool) (K w0 : Nat)
    (h1 : (evalW w b K : Int) < (evalW w c K : Int))
    (h2 : (evalW w c K : Int) < (evalW w b K : Int) + (w0 : Int)) :
    ∃ ε : Nat → Int,
      (∀ i, i < K →
        (ε i = 1 ∧ b i = false) ∨ (ε i = -1 ∧ b i = true) ∨ ε i = 0) ∧
      sigSum w ε K = (evalW w c K : Int) - (evalW w b K : Int) ∧
      0 < sigSum w ε K ∧ sigSum w ε K < (w0 : Int) := by
  have key : ∀ k, sigSum w (fun i => if c i && !b i then 1 else if !c i && b i then -1 else 0) k
      = (evalW w c k : Int) - (evalW w b k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ n ihn =>
      have hstep : ((if c n && !b n then 1 else if !c n && b n then -1 else 0) : Int)
          * (w n : Int)
          = ((if c n then w n else 0 : Nat) : Int)
            - ((if b n then w n else 0 : Nat) : Int) := by
        by_cases hc : c n <;> by_cases hb : b n <;> simp [hc, hb] <;> omega
      simp only [sigSum, evalW, ihn, hstep]
      omega
  refine ⟨fun i => if c i && !b i then 1 else if !c i && b i then -1 else 0, ?_, ?_, ?_, ?_⟩
  · intro i _
    by_cases hc : c i <;> by_cases hb : b i <;> simp [hc, hb]
  · exact key K
  · rw [key K]; omega
  · rw [key K]; omega

/-! ### β = 9/5 层谱权重与链和 -/

/-- β = 9/5 层 N 的第 i 位权重 w_i = 9^i·5^{N−i}。 -/
def wgt (N i : Nat) : Nat := 9 ^ i * 5 ^ (N - i)

/-- 链和：符号对列表的加权和（整数）。 -/
def chainSum (w : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, e) :: rest => e * w i + chainSum w rest

/-- 权重低位分解：i ≤ k ≤ N 时 w_i = 5^{N−k}·(9^i·5^{k−i})。 -/
theorem wgt_low (N i k : Nat) (hik : i ≤ k) (hk : k ≤ N) :
    (wgt N i : Int) = ((5 ^ (N - k) : Nat) : Int) * (9 ^ i * 5 ^ (k - i) : Int) := by
  have hexp : N - i = (N - k) + (k - i) := by omega
  have hnat : (9 ^ i * 5 ^ (N - i) : Nat) = 5 ^ (N - k) * (9 ^ i * 5 ^ (k - i)) := by
    rw [hexp, Nat.pow_add 5 (N - k) (k - i)]
    ac_rfl
  simp only [wgt]
  rw [hnat]
  simp only [Int.natCast_mul, Int.natCast_pow]
  rfl

/-- 顶段分解（a 固定）：w_{2a+2+k} = 9^{2a+2}·5^{N−2a−10}·(9^k·5^{8−k})，
    其中 k ≤ 8 且 2a+10 ≤ N。 -/
theorem wgt_top_seg (N a k : Nat) (hk : k ≤ 8) (hN : 2 * a + 10 ≤ N) :
    (wgt N (2*a+2+k) : Int) =
      (9 ^ (2*a+2) * 5 ^ (N - 2*a - 10) : Int) * (9 ^ k * 5 ^ (8 - k) : Int) := by
  have hexp : N - (2*a+2+k) = (N - 2*a - 10) + (8 - k) := by omega
  have hnat : (9 ^ (2*a+2+k) * 5 ^ (N - (2*a+2+k)) : Nat)
      = 9 ^ (2*a+2) * 5 ^ (N - 2*a - 10) * (9 ^ k * 5 ^ (8 - k)) := by
    rw [hexp, Nat.pow_add 9 (2*a+2) k, Nat.pow_add 5 (N - 2*a - 10) (8 - k)]
    ac_rfl
  simp only [wgt]
  rw [hnat]
  simp only [Int.natCast_mul, Int.natCast_pow]
  rfl

/-! ### 11110 顶段（一般 a）的净余恒等式 -/

/-- 11110 因子（位置 a）的固定顶段：{2a+10:+1, 2a+9:−1, 2a+8:−1,
    2a+6:−1, 2a+4:−1, 2a+2:−1}。 -/
def topB (a : Nat) : List (Nat × Int) :=
  [(2*a+2+8, 1), (2*a+2+7, -1), (2*a+2+6, -1), (2*a+2+4, -1), (2*a+2+2, -1), (2*a+2+0, -1)]

/-- 顶段净余：Σ ε_i·w_i = 88976·9^{2a+2}·5^{N−2a−10}（精确整数恒等式）。 -/
theorem chainB_top_sum (N a : Nat) (hN : 2 * a + 10 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) (topB a)
      = (88976 : Int) * (9 ^ (2*a+2) * 5 ^ (N - 2*a - 10) : Int) := by
  simp only [chainSum, topB]
  have h10 := wgt_top_seg N a 8 (by omega) (by omega)
  have h9 := wgt_top_seg N a 7 (by omega) (by omega)
  have h8 := wgt_top_seg N a 6 (by omega) (by omega)
  have h6 := wgt_top_seg N a 4 (by omega) (by omega)
  have h4 := wgt_top_seg N a 2 (by omega) (by omega)
  have h2 := wgt_top_seg N a 0 (by omega) (by omega)
  have l8 : (9 ^ 8 * 5 ^ (8 - 8) : Int) = 43046721 := by decide
  have l7 : (9 ^ 7 * 5 ^ (8 - 7) : Int) = 23914845 := by decide
  have l6 : (9 ^ 6 * 5 ^ (8 - 6) : Int) = 13286025 := by decide
  have l4 : (9 ^ 4 * 5 ^ (8 - 4) : Int) = 4100625 := by decide
  have l2 : (9 ^ 2 * 5 ^ (8 - 2) : Int) = 1265625 := by decide
  have l0 : (9 ^ 0 * 5 ^ (8 - 0) : Int) = 390625 := by decide
  rw [h10, l8, h9, l7, h8, l6, h6, l4, h4, l2, h2, l0]
  omega

/-! ### a ≤ 1 的六条闭式借位链 -/

/-- B 型 a=0 链：顶段即全部。δ = 7207056·5^{N−10}。 -/
def chainB0 : List (Nat × Int) :=
  [(10, 1), (9, -1), (8, -1), (6, -1), (4, -1), (2, -1)]

/-- A 型 a=0 链：顶段取反 + w_0。δ = 2558569·5^{N−10}。 -/
def chainA0 : List (Nat × Int) :=
  [(10, -1), (9, 1), (8, 1), (6, 1), (4, 1), (2, 1), (0, 1)]

/-- B 型 a=1, σ_1=0 链：顶段 + (−w_1)。δ = 144318411·5^{N−12}。 -/
def chainB1a : List (Nat × Int) :=
  [(12, 1), (11, -1), (10, -1), (8, -1), (6, -1), (4, -1), (1, -1)]

/-- B 型 a=1, σ_1=1 链：顶段 + (−w_2, +w_0)。δ = 36896536·5^{N−12}。 -/
def chainB1b : List (Nat × Int) :=
  [(12, 1), (11, -1), (10, -1), (8, -1), (6, -1), (4, -1), (2, -1), (0, 1)]

/-- A 型 a=1, σ_1=0 链：顶段取反 + (+w_0, −w_1, +w_2)。δ = 11931589·5^{N−12}。 -/
def chainA1a : List (Nat × Int) :=
  [(12, -1), (11, 1), (10, 1), (8, 1), (6, 1), (4, 1), (2, 1), (1, -1), (0, 1)]

/-- A 型 a=1, σ_1=1 链：顶段取反 + (+w_0, +w_1)。δ = 99822214·5^{N−12}。 -/
def chainA1b : List (Nat × Int) :=
  [(12, -1), (11, 1), (10, 1), (8, 1), (6, 1), (4, 1), (1, 1), (0, 1)]

theorem chainB0_sum (N : Nat) (hN : 10 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0
      = (7207056 : Int) * ((5 ^ (N - 10) : Nat) : Int) := by
  simp only [chainSum, chainB0]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 3486784401 := by
    rw [wgt_low N 10 10 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (10 - 10) : Int) = 3486784401 from by decide]
  have e9 : (wgt N 9 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 1937102445 := by
    rw [wgt_low N 9 10 (by omega) (by omega),
      show (9 ^ 9 * 5 ^ (10 - 9) : Int) = 1937102445 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 1076168025 := by
    rw [wgt_low N 8 10 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (10 - 8) : Int) = 1076168025 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 332150625 := by
    rw [wgt_low N 6 10 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (10 - 6) : Int) = 332150625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 102515625 := by
    rw [wgt_low N 4 10 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (10 - 4) : Int) = 102515625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 31640625 := by
    rw [wgt_low N 2 10 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (10 - 2) : Int) = 31640625 from by decide]
  rw [e10, e9, e8, e6, e4, e2]
  omega

theorem chainA0_sum (N : Nat) (hN : 10 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0
      = (2558569 : Int) * ((5 ^ (N - 10) : Nat) : Int) := by
  simp only [chainSum, chainA0]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 3486784401 := by
    rw [wgt_low N 10 10 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (10 - 10) : Int) = 3486784401 from by decide]
  have e9 : (wgt N 9 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 1937102445 := by
    rw [wgt_low N 9 10 (by omega) (by omega),
      show (9 ^ 9 * 5 ^ (10 - 9) : Int) = 1937102445 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 1076168025 := by
    rw [wgt_low N 8 10 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (10 - 8) : Int) = 1076168025 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 332150625 := by
    rw [wgt_low N 6 10 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (10 - 6) : Int) = 332150625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 102515625 := by
    rw [wgt_low N 4 10 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (10 - 4) : Int) = 102515625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 31640625 := by
    rw [wgt_low N 2 10 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (10 - 2) : Int) = 31640625 from by decide]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 10) : Nat) : Int) * 9765625 := by
    rw [wgt_low N 0 10 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (10 - 0) : Int) = 9765625 from by decide]
  rw [e10, e9, e8, e6, e4, e2, e0]
  omega

theorem chainB1a_sum (N : Nat) (hN : 12 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1a
      = (144318411 : Int) * ((5 ^ (N - 12) : Nat) : Int) := by
  simp only [chainSum, chainB1a]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 282429536481 := by
    rw [wgt_low N 12 12 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (12 - 12) : Int) = 282429536481 from by decide]
  have e11 : (wgt N 11 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 156905298045 := by
    rw [wgt_low N 11 12 (by omega) (by omega),
      show (9 ^ 11 * 5 ^ (12 - 11) : Int) = 156905298045 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 87169610025 := by
    rw [wgt_low N 10 12 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (12 - 10) : Int) = 87169610025 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 26904200625 := by
    rw [wgt_low N 8 12 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (12 - 8) : Int) = 26904200625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 8303765625 := by
    rw [wgt_low N 6 12 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (12 - 6) : Int) = 8303765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 2562890625 := by
    rw [wgt_low N 4 12 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (12 - 4) : Int) = 2562890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 439453125 := by
    rw [wgt_low N 1 12 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (12 - 1) : Int) = 439453125 from by decide]
  rw [e12, e11, e10, e8, e6, e4, e1]
  omega

theorem chainB1b_sum (N : Nat) (hN : 12 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1b
      = (36896536 : Int) * ((5 ^ (N - 12) : Nat) : Int) := by
  simp only [chainSum, chainB1b]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 282429536481 := by
    rw [wgt_low N 12 12 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (12 - 12) : Int) = 282429536481 from by decide]
  have e11 : (wgt N 11 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 156905298045 := by
    rw [wgt_low N 11 12 (by omega) (by omega),
      show (9 ^ 11 * 5 ^ (12 - 11) : Int) = 156905298045 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 87169610025 := by
    rw [wgt_low N 10 12 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (12 - 10) : Int) = 87169610025 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 26904200625 := by
    rw [wgt_low N 8 12 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (12 - 8) : Int) = 26904200625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 8303765625 := by
    rw [wgt_low N 6 12 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (12 - 6) : Int) = 8303765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 2562890625 := by
    rw [wgt_low N 4 12 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (12 - 4) : Int) = 2562890625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 791015625 := by
    rw [wgt_low N 2 12 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (12 - 2) : Int) = 791015625 from by decide]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [wgt_low N 0 12 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (12 - 0) : Int) = 244140625 from by decide]
  rw [e12, e11, e10, e8, e6, e4, e2, e0]
  omega

theorem chainA1a_sum (N : Nat) (hN : 12 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1a
      = (11931589 : Int) * ((5 ^ (N - 12) : Nat) : Int) := by
  simp only [chainSum, chainA1a]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 282429536481 := by
    rw [wgt_low N 12 12 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (12 - 12) : Int) = 282429536481 from by decide]
  have e11 : (wgt N 11 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 156905298045 := by
    rw [wgt_low N 11 12 (by omega) (by omega),
      show (9 ^ 11 * 5 ^ (12 - 11) : Int) = 156905298045 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 87169610025 := by
    rw [wgt_low N 10 12 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (12 - 10) : Int) = 87169610025 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 26904200625 := by
    rw [wgt_low N 8 12 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (12 - 8) : Int) = 26904200625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 8303765625 := by
    rw [wgt_low N 6 12 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (12 - 6) : Int) = 8303765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 2562890625 := by
    rw [wgt_low N 4 12 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (12 - 4) : Int) = 2562890625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 791015625 := by
    rw [wgt_low N 2 12 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (12 - 2) : Int) = 791015625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 439453125 := by
    rw [wgt_low N 1 12 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (12 - 1) : Int) = 439453125 from by decide]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [wgt_low N 0 12 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (12 - 0) : Int) = 244140625 from by decide]
  rw [e12, e11, e10, e8, e6, e4, e2, e1, e0]
  omega

theorem chainA1b_sum (N : Nat) (hN : 12 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1b
      = (99822214 : Int) * ((5 ^ (N - 12) : Nat) : Int) := by
  simp only [chainSum, chainA1b]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 282429536481 := by
    rw [wgt_low N 12 12 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (12 - 12) : Int) = 282429536481 from by decide]
  have e11 : (wgt N 11 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 156905298045 := by
    rw [wgt_low N 11 12 (by omega) (by omega),
      show (9 ^ 11 * 5 ^ (12 - 11) : Int) = 156905298045 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 87169610025 := by
    rw [wgt_low N 10 12 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (12 - 10) : Int) = 87169610025 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 26904200625 := by
    rw [wgt_low N 8 12 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (12 - 8) : Int) = 26904200625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 8303765625 := by
    rw [wgt_low N 6 12 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (12 - 6) : Int) = 8303765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 2562890625 := by
    rw [wgt_low N 4 12 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (12 - 4) : Int) = 2562890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 439453125 := by
    rw [wgt_low N 1 12 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (12 - 1) : Int) = 439453125 from by decide]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [wgt_low N 0 12 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (12 - 0) : Int) = 244140625 from by decide]
  rw [e12, e11, e10, e8, e6, e4, e1, e0]
  omega

/-! ### 六条闭式链全部落入 (0, w_0) -/

/-- 5 的幂为正：((5^k : Nat) : Int) > 0。 -/
theorem pow5_pos (k : Nat) : 0 < ((5 ^ k : Nat) : Int) := by
  have h := pow_pos_two 5 (by decide) k
  omega

/-- 5 的幂按位拆分：5^N = 5^{N−k}·5^k（Int 视角）。 -/
theorem pow5_split (N k : Nat) (hk : k ≤ N) :
    ((5 ^ N : Nat) : Int) = ((5 ^ (N - k) : Nat) : Int) * ((5 ^ k : Nat) : Int) := by
  have hn : (5 ^ N : Nat) = 5 ^ ((N - k) + k) := by congr 1; omega
  rw [hn, Nat.pow_add, Int.natCast_mul]

theorem chainB0_bound (N : Nat) (hN : 10 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0_sum N hN]
  have hP : 0 < ((5 ^ (N - 10) : Nat) : Int) := pow5_pos (N - 10)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 10) : Nat) : Int) * 9765625 := by
    rw [pow5_split N 10 (by omega),
      show ((5 ^ 10 : Nat) : Int) = 9765625 from by decide]
  rw [hsplit]
  have hC : (7207056 : Int) < 9765625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA0_bound (N : Nat) (hN : 10 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0_sum N hN]
  have hP : 0 < ((5 ^ (N - 10) : Nat) : Int) := pow5_pos (N - 10)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 10) : Nat) : Int) * 9765625 := by
    rw [pow5_split N 10 (by omega),
      show ((5 ^ 10 : Nat) : Int) = 9765625 from by decide]
  rw [hsplit]
  have hC : (2558569 : Int) < 9765625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB1a_bound (N : Nat) (hN : 12 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1a_sum N hN]
  have hP : 0 < ((5 ^ (N - 12) : Nat) : Int) := pow5_pos (N - 12)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [pow5_split N 12 (by omega),
      show ((5 ^ 12 : Nat) : Int) = 244140625 from by decide]
  rw [hsplit]
  have hC : (144318411 : Int) < 244140625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB1b_bound (N : Nat) (hN : 12 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1b ∧
    chainSum (fun i => (wgt N i : Int)) chainB1b < ((5 ^ N : Nat) : Int) := by
  rw [chainB1b_sum N hN]
  have hP : 0 < ((5 ^ (N - 12) : Nat) : Int) := pow5_pos (N - 12)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [pow5_split N 12 (by omega),
      show ((5 ^ 12 : Nat) : Int) = 244140625 from by decide]
  rw [hsplit]
  have hC : (36896536 : Int) < 244140625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA1a_bound (N : Nat) (hN : 12 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1a ∧
    chainSum (fun i => (wgt N i : Int)) chainA1a < ((5 ^ N : Nat) : Int) := by
  rw [chainA1a_sum N hN]
  have hP : 0 < ((5 ^ (N - 12) : Nat) : Int) := pow5_pos (N - 12)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [pow5_split N 12 (by omega),
      show ((5 ^ 12 : Nat) : Int) = 244140625 from by decide]
  rw [hsplit]
  have hC : (11931589 : Int) < 244140625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA1b_bound (N : Nat) (hN : 12 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1b ∧
    chainSum (fun i => (wgt N i : Int)) chainA1b < ((5 ^ N : Nat) : Int) := by
  rw [chainA1b_sum N hN]
  have hP : 0 < ((5 ^ (N - 12) : Nat) : Int) := pow5_pos (N - 12)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 12) : Nat) : Int) * 244140625 := by
    rw [pow5_split N 12 (by omega),
      show ((5 ^ 12 : Nat) : Int) = 244140625 from by decide]
  rw [hsplit]
  have hC : (99822214 : Int) < 244140625 := by decide
  exact ⟨by omega, by omega⟩

/-! ### 层谱编码与模式位 -/

/-- 层谱分子集（与 T0pi_permanent_gap_probe.lean 同一编码）。 -/
def Dnum (p q : Nat) : Nat → List Nat
  | 0 => [0, 1]
  | N + 1 =>
      (Dnum p q N).map (· * q) ++
        (Dnum p q N).map (fun s => s * q + p ^ (N + 1))

/-- 子集和的倍数分配：evalW (fun i => c * w i) b k = c * evalW w b k。 -/
theorem evalW_mul (w : Nat → Nat) (c : Nat) (b : Nat → Bool) :
    ∀ k, evalW (fun i => c * w i) b k = c * evalW w b k := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
    cases hb : b n with
    | true => simp only [evalW, ih, hb, reduceIte, Nat.mul_add]
    | false =>
      simp only [evalW, ih, hb, Bool.false_eq_true, reduceIte, Nat.mul_add,
        Nat.mul_zero, Nat.add_zero]

theorem evalW_congr (w w' : Nat → Nat) (b : Nat → Bool) :
    ∀ k, (∀ i, i < k → w i = w' i) → evalW w b k = evalW w' b k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [evalW, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- 子集和都在层谱里：evalW (wgt N) b (N+1) ∈ Dnum 9 5 N。 -/
theorem evalW_mem_Dnum (N : Nat) (b : Nat → Bool) :
    evalW (wgt N) b (N + 1) ∈ Dnum 9 5 N := by
  induction N with
  | zero =>
    simp only [evalW, wgt, Nat.pow_zero, Nat.mul_one, Dnum]
    cases hb : b 0 with
    | true => simp [hb]
    | false => simp [hb]
  | succ n ih =>
    have hw : ∀ i, i < n + 1 → wgt (n+1) i = 5 * wgt n i := by
      intro i hi
      simp only [wgt]
      have hexp : n + 1 - i = (n - i) + 1 := by omega
      rw [hexp, pow_succ_l 5 (n - i)]
      ac_rfl
    have hscale : evalW (wgt (n+1)) b (n+1) = 5 * evalW (wgt n) b (n+1) := by
      rw [evalW_congr (wgt (n+1)) (fun i => 5 * wgt n i) b (n+1) hw,
        evalW_mul (wgt n) 5 b (n+1)]
    have htop : (if b (n+1) then wgt (n+1) (n+1) else 0)
        = (if b (n+1) then 9 ^ (n+1) else 0) := by
      cases hb : b (n+1) with
      | true => simp [hb, wgt, Nat.pow_zero, Nat.mul_one]
      | false => simp [hb]
    rw [evalW, hscale, htop, Dnum]
    cases hb : b (n+1) with
    | false =>
      rw [Nat.add_zero]
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨evalW (wgt n) b (n+1), ih,
        by simp [Nat.mul_comm]⟩))
    | true =>
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨evalW (wgt n) b (n+1), ih,
        by simp [Nat.mul_comm]⟩))

/-- 模式 σ 的位向量：位 0 = 0，位 2j = σ j，位 2j−1 = ¬σ j。 -/
def patBits (σ : Nat → Bool) : Nat → Bool
  | 0 => false
  | i + 1 => if (i + 1) % 2 == 0 then σ ((i + 1) / 2) else !σ ((i + 2) / 2)

/-- 符号和的尾部消去：ε 在 [K, K') 上为零时 sigSum K = sigSum K'。 -/
theorem sigSum_vanish (w : Nat → Nat) (ε : Nat → Int) :
    ∀ K K', K ≤ K' → (∀ i, K ≤ i → i < K' → ε i = 0) →
      sigSum w ε K = sigSum w ε K' := by
  intro K K'
  induction K' with
  | zero =>
    intro hK _
    have : K = 0 := by omega
    subst this
    rfl
  | succ k ihk =>
    intro hK hvan
    rcases Nat.lt_or_ge K k with h | h
    · have h1 : sigSum w ε K = sigSum w ε k :=
        ihk (Nat.le_of_lt h) (fun i hi hi2 => hvan i hi (Nat.lt_succ_of_lt hi2))
      rw [h1, sigSum, hvan k (Nat.le_of_lt h) (Nat.lt_succ_self k)]
      simp
    · rcases Nat.lt_or_ge K (k + 1) with h2 | h2
      · have hK2 : K = k := by omega
        have hle : K ≤ k := by omega
        rw [hK2]
        rw [sigSum, hvan k hle (Nat.lt_succ_self k)]
        simp
      · have hK2 : K = k + 1 := by omega
        subst hK2
        rfl

/-- B 型 a=0 链的 ε 函数。 -/
def epsB0 (i : Nat) : Int :=
  if i = 10 then 1 else if i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2 then -1 else 0

theorem sigSum_epsB0 (N : Nat) (hN : 10 ≤ N) :
    sigSum (wgt N) epsB0 (N + 1) = chainSum (fun i => (wgt N i : Int)) chainB0 := by
  have hv : sigSum (wgt N) epsB0 11 = sigSum (wgt N) epsB0 (N + 1) := by
    refine sigSum_vanish (wgt N) epsB0 11 (N + 1) (by omega) ?_
    intro i _ hi
    have h10 : i ≠ 10 := by omega
    have hd : ¬(i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2) := by omega
    simp [epsB0, h10, hd]
  rw [← hv]
  have c0 : epsB0 0 = 0 := by decide
  have c1 : epsB0 1 = 0 := by decide
  have c2 : epsB0 2 = -1 := by decide
  have c3 : epsB0 3 = 0 := by decide
  have c4 : epsB0 4 = -1 := by decide
  have c5 : epsB0 5 = 0 := by decide
  have c6 : epsB0 6 = -1 := by decide
  have c7 : epsB0 7 = 0 := by decide
  have c8 : epsB0 8 = -1 := by decide
  have c9 : epsB0 9 = -1 := by decide
  have c10 : epsB0 10 = 1 := by decide
  simp only [sigSum, chainSum, chainB0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  omega

/-- C1：模式含 11110（a=0，即 σ1=σ2=σ3=σ4=true, σ5=false）⟹
    u(σ) 与 u(σ)+w_0 之间有层谱点（gap < w_0）。 -/
theorem factorB0_intrusive (N : Nat) (hN : 10 ≤ N) (σ : Nat → Bool)
    (h1 : σ 1 = true) (h2 : σ 2 = true) (h3 : σ 3 = true) (h4 : σ 4 = true)
    (h5 : σ 5 = false) :
    ∃ x ∈ Dnum 9 5 N,
      evalW (wgt N) (patBits σ) (N + 1) < x ∧
      x < evalW (wgt N) (patBits σ) (N + 1) + 5 ^ N := by
  have hcompat : ∀ i, i < N + 1 →
      (epsB0 i = 1 ∧ patBits σ i = false) ∨
      (epsB0 i = -1 ∧ patBits σ i = true) ∨ epsB0 i = 0 := by
    intro i _
    rcases Nat.lt_or_ge i 11 with h | h
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i9 | i10
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h1]; rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h2]; rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h3]; rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h4]; rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h5]; rfl⟩)
      · have h0 : i10 = 0 := by omega
        rw [h0, Nat.add_zero]
        exact Or.inl ⟨rfl, by rw [patBits]; simp only [h5]; rfl⟩
    · right
      have h10 : i ≠ 10 := by omega
      have hd : ¬(i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2) := by omega
      simp [epsB0, h10, hd]
  have hsum : sigSum (wgt N) epsB0 (N + 1) = 7207056 * ((5 ^ (N - 10) : Nat) : Int) := by
    rw [sigSum_epsB0 N hN, chainB0_sum N hN]
  have hpos : 0 < 7207056 * ((5 ^ (N - 10) : Nat) : Int) := by
    rw [← chainB0_sum N hN]; exact (chainB0_bound N hN).1
  have hbound : 7207056 * ((5 ^ (N - 10) : Nat) : Int) < (5 ^ N : Int) := by
    rw [← chainB0_sum N hN]; exact (chainB0_bound N hN).2
  obtain ⟨c, hval, hlo, hhi⟩ :=
    exchange_intrusive (wgt N) (patBits σ) (N + 1) (5 ^ N)
      (7207056 * ((5 ^ (N - 10) : Nat) : Int)) epsB0 hcompat hsum.symm hpos hbound
  refine ⟨evalW (wgt N) c (N + 1), evalW_mem_Dnum N c, ?_, ?_⟩
  · omega
  · omega

/-- A 型 a=0 链的 ε 函数。 -/
def epsA0 (i : Nat) : Int :=
  if i = 10 then -1 else if i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2 ∨ i = 0 then 1 else 0

theorem sigSum_epsA0 (N : Nat) (hN : 10 ≤ N) :
    sigSum (wgt N) epsA0 (N + 1) = chainSum (fun i => (wgt N i : Int)) chainA0 := by
  have hv : sigSum (wgt N) epsA0 11 = sigSum (wgt N) epsA0 (N + 1) := by
    refine sigSum_vanish (wgt N) epsA0 11 (N + 1) (by omega) ?_
    intro i _ hi
    have h10 : i ≠ 10 := by omega
    have hd : ¬(i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2 ∨ i = 0) := by omega
    simp [epsA0, h10, hd]
  rw [← hv]
  have c0 : epsA0 0 = 1 := by decide
  have c1 : epsA0 1 = 0 := by decide
  have c2 : epsA0 2 = 1 := by decide
  have c3 : epsA0 3 = 0 := by decide
  have c4 : epsA0 4 = 1 := by decide
  have c5 : epsA0 5 = 0 := by decide
  have c6 : epsA0 6 = 1 := by decide
  have c7 : epsA0 7 = 0 := by decide
  have c8 : epsA0 8 = 1 := by decide
  have c9 : epsA0 9 = 1 := by decide
  have c10 : epsA0 10 = -1 := by decide
  simp only [sigSum, chainSum, chainA0, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  omega

/-- C2：模式含 00001（a=0，即 σ1=σ2=σ3=σ4=false, σ5=true）⟹
    u(σ) 与 u(σ)+w_0 之间有层谱点（gap < w_0）。 -/
theorem factorA0_intrusive (N : Nat) (hN : 10 ≤ N) (σ : Nat → Bool)
    (h1 : σ 1 = false) (h2 : σ 2 = false) (h3 : σ 3 = false) (h4 : σ 4 = false)
    (h5 : σ 5 = true) :
    ∃ x ∈ Dnum 9 5 N,
      evalW (wgt N) (patBits σ) (N + 1) < x ∧
      x < evalW (wgt N) (patBits σ) (N + 1) + 5 ^ N := by
  have hcompat : ∀ i, i < N + 1 →
      (epsA0 i = 1 ∧ patBits σ i = false) ∨
      (epsA0 i = -1 ∧ patBits σ i = true) ∨ epsA0 i = 0 := by
    intro i _
    rcases Nat.lt_or_ge i 11 with h | h
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i9 | i10
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨rfl, by rw [patBits]; simp only [h1]; rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨rfl, by rw [patBits]; simp only [h2]; rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨rfl, by rw [patBits]; simp only [h3]; rfl⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨rfl, by rw [patBits]; simp only [h4]; rfl⟩
      · exact Or.inl ⟨rfl, by rw [patBits]; simp only [h5]; rfl⟩
      · have h0 : i10 = 0 := by omega
        rw [h0, Nat.add_zero]
        exact Or.inr (Or.inl ⟨rfl, by rw [patBits]; simp only [h5]; rfl⟩)
    · right
      have h10 : i ≠ 10 := by omega
      have hd : ¬(i = 9 ∨ i = 8 ∨ i = 6 ∨ i = 4 ∨ i = 2 ∨ i = 0) := by omega
      simp [epsA0, h10, hd]
  have hsum : sigSum (wgt N) epsA0 (N + 1) = 2558569 * ((5 ^ (N - 10) : Nat) : Int) := by
    rw [sigSum_epsA0 N hN, chainA0_sum N hN]
  have hpos : 0 < 2558569 * ((5 ^ (N - 10) : Nat) : Int) := by
    rw [← chainA0_sum N hN]; exact (chainA0_bound N hN).1
  have hbound : 2558569 * ((5 ^ (N - 10) : Nat) : Int) < (5 ^ N : Int) := by
    rw [← chainA0_sum N hN]; exact (chainA0_bound N hN).2
  obtain ⟨c, hval, hlo, hhi⟩ :=
    exchange_intrusive (wgt N) (patBits σ) (N + 1) (5 ^ N)
      (2558569 * ((5 ^ (N - 10) : Nat) : Int)) epsA0 hcompat hsum.symm hpos hbound
  refine ⟨evalW (wgt N) c (N + 1), evalW_mem_Dnum N c, ?_, ?_⟩
  · omega
  · omega

/-! ### 阴性对照 -/

/-- 阴性对照 1：子集和相等时严格不等式不可能（退化交换被拒）。 -/
theorem neg_control_degenerate (w : Nat → Nat) (b : Nat → Bool) (K : Nat) :
    ¬ ∃ c : Nat → Bool, evalW w c K = evalW w b K ∧
      (evalW w b K : Int) < (evalW w c K : Int) := by
  intro h
  obtain ⟨c, hval, hlt⟩ := h
  omega

/-- 阴性对照 2：若去掉 B0 链的低位项 (2,−1)，系数将超出窗口
    （7207056 + 31640625 = 38847681 > 5^10），说明低位项不可省。 -/
example : (7207056 : Int) + 31640625 > 9765625 := by decide

#print axioms exchange_intrusive
#print axioms intrusive_exchange
#print axioms chainB_top_sum
#print axioms chainB0_sum
#print axioms chainA0_sum
#print axioms chainB1a_sum
#print axioms chainB1b_sum
#print axioms chainA1a_sum
#print axioms chainA1b_sum
#print axioms chainB0_bound
#print axioms chainA0_bound
#print axioms chainB1a_bound
#print axioms chainB1b_bound
#print axioms chainA1a_bound
#print axioms chainA1b_bound
#print axioms evalW_mem_Dnum
#print axioms factorB0_intrusive
#print axioms factorA0_intrusive
#print axioms neg_control_degenerate
