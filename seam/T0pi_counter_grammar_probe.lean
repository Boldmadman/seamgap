/-! ### 探针二：max gap 模式序列 = 二进制 +1 计数器轨迹（R2 第六轮 Lean 化）

对应 mult_law_grammar.py：偶数层 N=2p 的 max gap 模式按 V 递增排序后，
相邻模式之差是前缀取反——标准二进制 +1 的进位链。本探针形式化三件事：
1. gap 闭式 Δ_j = 4·9^{2j−1}·5^{N−2j} 与递推 25Δ_{j+1} = 81Δ_j；
2. 超递增性 Σ_{j≤p} Δ_j < Δ_{p+1}（步进 50 < 81）；
3. 计数器顶点和 cs 对 V 严格单调 + 二进制 +1 进位结构定理。
-/

/-! ### 基础：幂为正 -/

theorem pow5_pos2 (k : Nat) : 0 < 5 ^ k := by
  have h : 0 < (5 ^ k : Nat) := by
    induction k with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  exact h

theorem two_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

/-! ### gap 闭式与递推 -/

/-- 第 j 对的 gap 闭式：Δ_j = 4·9^{2j−1}·5^{N−2j}（= w_{2j} − w_{2j−1}）。 -/
def gapN (N j : Nat) : Nat := 4 * 9^(2*j - 1) * 5^(N - 2*j)

/-- 递推：25Δ_{j+1} = 81Δ_j（公比 81/25 = 3.24）。 -/
theorem gapN_succ (N j : Nat) (hj : 1 ≤ j) (hN : 2*(j+1) ≤ N) :
    25 * gapN N (j+1) = 81 * gapN N j := by
  unfold gapN
  have h1 : 2*(j+1) - 1 = 2*j + 1 := by omega
  have h2 : N - 2*j = (N - 2*(j+1)) + 2 := by omega
  have h3 : 2*j - 1 + 2 = 2*j + 1 := by omega
  have e1 : 25 * (4 * 9^(2*j+1) * 5^(N - 2*(j+1)))
      = 4 * 9^(2*j+1) * 5^(N - 2*j) := by
    rw [h2, Nat.pow_add, Nat.pow_add,
      show ((5^2 : Nat) = 25) from by decide,
      show ((9^1 : Nat) = 9) from rfl]
    ac_rfl
  have e2 : 81 * (4 * 9^(2*j-1) * 5^(N - 2*j))
      = 4 * 9^(2*j+1) * 5^(N - 2*j) := by
    have key : 9^(2*j+1) = 81 * 9^(2*j-1) := by
      rw [← h3, Nat.pow_add, show ((9^2 : Nat) = 81) from by decide]
      exact Nat.mul_comm _ _
    rw [key]
    ac_rfl
  rw [h1, e1, e2]

/-! ### 缩放 gap 和与超递增性 -/

/-- 缩放 gap 和：S p = Σ_{j=1}^{p} 9^{2j−1}·25^{p−j}。 -/
def sumG : Nat → Nat
  | 0 => 0
  | p + 1 => 25 * sumG p + 9^(2*p+1)

/-- 超递增的缩放形式：25·S p < 9·81^p（步进 450 < 729）。 -/
theorem sumG_bound (p : Nat) : 25 * sumG p < 9 * 81^p := by
  induction p with
  | zero => simp only [sumG, Nat.pow_zero]; omega
  | succ n ih =>
    have h81 : 9^(2*n+1) = 81^n * 9 := by
      rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul,
        show ((9^2 : Nat) = 81) from by decide]
    have hr : sumG (n+1) = 25 * sumG n + 9^(2*n+1) := rfl
    have hp : 81^(n+1) = 81^n * 81 := Nat.pow_succ 81 n
    omega

/-- 实际 gap 和：Σ_{j=1}^{p} Δ_j。 -/
def sumD (N : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => sumD N p + gapN N (p+1)

/-- 缩放世界与实际世界的换算：sumD N p = 4·5^{N−2p}·S p。 -/
theorem sumD_eq (N p : Nat) (hN : 2*p ≤ N) :
    sumD N p = 4 * 5^(N - 2*p) * sumG p := by
  induction p with
  | zero => rw [sumD, sumG, Nat.mul_zero]
  | succ n ih =>
    have hnN : 2*n ≤ N := by omega
    have hpow : 5^(N - 2*n) = 25 * 5^(N - 2*(n+1)) := by
      rw [show N - 2*n = (N - 2*(n+1)) + 2 from by omega, Nat.pow_add,
        show ((5^2 : Nat) = 25) from by decide]
      exact Nat.mul_comm _ _
    have hgap : gapN N (n+1) = 4 * 9^(2*n+1) * 5^(N - 2*(n+1)) := by
      unfold gapN
      rw [show 2*(n+1) - 1 = 2*n + 1 from by omega]
    rw [sumD, ih hnN, sumG, hpow, hgap]
    rw [Nat.mul_add (4 * 5^(N - 2*(n+1)))]
    ac_rfl

/-- 超递增性：Σ_{j≤p} Δ_j < Δ_{p+1}（步进 50 < 81）。 -/
theorem sumD_lt_gap (N p : Nat) (hN : 2*(p+1) ≤ N) :
    sumD N p < gapN N (p+1) := by
  have h1 := sumD_eq N p (by omega)
  have h2 := sumG_bound p
  have hgap : gapN N (p+1) = 4 * 9^(2*p+1) * 5^(N - 2*(p+1)) := by
    unfold gapN
    rw [show 2*(p+1) - 1 = 2*p + 1 from by omega]
  have h81 : 9^(2*p+1) = 81^p * 9 := by
    rw [Nat.pow_add, Nat.pow_one, Nat.pow_mul,
      show ((9^2 : Nat) = 81) from by decide]
  have hpow : 5^(N - 2*p) = 25 * 5^(N - 2*(p+1)) := by
    rw [show N - 2*p = (N - 2*(p+1)) + 2 from by omega, Nat.pow_add,
      show ((5^2 : Nat) = 25) from by decide]
    exact Nat.mul_comm _ _
  have hpos : 0 < 4 * 5^(N - 2*(p+1)) := by
    have := pow5_pos2 (N - 2*(p+1))
    omega
  rw [h1, hgap, hpow, h81]
  -- 目标：4 * (25 * 5^m) * S p < 4 * (81^p * 9) * 5^m
  have key : 25 * sumG p * (4 * 5^(N - 2*(p+1)))
      < 9 * 81^p * (4 * 5^(N - 2*(p+1))) :=
    Nat.mul_lt_mul_of_pos_right h2 hpos
  calc 4 * (25 * 5^(N - 2*(p+1))) * sumG p
      = 25 * sumG p * (4 * 5^(N - 2*(p+1))) := by ac_rfl
    _ < 9 * 81^p * (4 * 5^(N - 2*(p+1))) := key
    _ = 4 * (81^p * 9) * 5^(N - 2*(p+1)) := by ac_rfl

/-! ### 计数器顶点和 cs -/

/-- 计数器顶点和：cs N p V = Σ_{j<p}（V 的第 j 位）·Δ_{j+1}。 -/
def cs (N : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | p+1, V => (if V / 2^p % 2 == 1 then gapN N (p+1) else 0) + cs N p (V % 2^p)

/-- cs 在 p = 0 时为零。 -/
theorem cs_zero (N V : Nat) : cs N 0 V = 0 := rfl

/-- cs 的每个值不超过 gap 和。 -/
theorem cs_le_sumD (N p V : Nat) (hN : 2*p ≤ N) : cs N p V ≤ sumD N p := by
  induction p generalizing V with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hnN : 2*n ≤ N := by omega
    show (if V / 2^n % 2 == 1 then gapN N (n+1) else 0) + cs N n (V % 2^n)
      ≤ sumD N (n+1)
    rw [sumD]
    have hih := ih (V % 2^n) hnN
    split
    · omega
    · omega

/-- V ∈ [k, 2k) 时 V / k = 1（纯 core，add_div_left 分解，避免非线性 omega）。 -/
theorem div_eq_one_of_lt {k V : Nat} (hk : 0 < k) (hlo : k ≤ V) (hhi : V < k * 2) :
    V / k = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hlo
  subst hm
  have h0 : m / k = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.add_div_left m hk, h0]

/-- cs 对 V 严格单调（顶位分岔）：V < V' < 2^{p+1} 时 cs N (p+1) V < cs N (p+1) V'。 -/
theorem cs_mono (N p : Nat) (hN : 2*(p+1) ≤ N) :
    ∀ V V', V < V' → V' < 2^(p+1) → cs N (p+1) V < cs N (p+1) V' := by
  induction p with
  | zero =>
    intro V V' hV hV'
    have h2 : 2^(0+1) = 2 := by decide
    have hV0 : V = 0 := by omega
    have hV1 : V' = 1 := by omega
    subst hV0; subst hV1
    have hpos : 0 < gapN N 1 := by
      unfold gapN
      have h9 : 0 < 9^(2*1-1) := by decide
      have h5 := pow5_pos2 (N - 2*1)
      omega
    show (if (0 / 2^0 % 2 == 1) then gapN N 1 else 0) + cs N 0 (0 % 2^0)
      < (if (1 / 2^0 % 2 == 1) then gapN N 1 else 0) + cs N 0 (1 % 2^0)
    rw [if_neg (by decide), if_pos (by decide), cs_zero, Nat.zero_add, Nat.add_zero]
    exact hpos
  | succ n ih =>
    intro V V' hV hV'
    have hp2 : 2^(n+1+1) = 2^(n+1) * 2 := Nat.pow_succ 2 (n+1)
    have h2pos : 0 < 2^(n+1) := two_pos (n+1)
    have hnN : 2*(n+1) ≤ N := by omega
    show (if V / 2^(n+1) % 2 == 1 then gapN N (n+2) else 0) + cs N (n+1) (V % 2^(n+1))
      < (if V' / 2^(n+1) % 2 == 1 then gapN N (n+2) else 0) + cs N (n+1) (V' % 2^(n+1))
    rcases Nat.lt_or_ge V (2^(n+1)) with hlow | hhigh
    · rcases Nat.lt_or_ge V' (2^(n+1)) with hlow' | hhigh'
      · -- 两位都低：递归
        rw [Nat.div_eq_of_lt hlow, Nat.mod_eq_of_lt hlow,
            Nat.div_eq_of_lt hlow', Nat.mod_eq_of_lt hlow']
        rw [if_neg (by decide), Nat.zero_add, Nat.zero_add]
        exact ih hnN V V' hV hlow'
      · -- 顶位分岔：V 顶位 0，V' 顶位 1
        have hV'1 : V' / 2^(n+1) = 1 :=
          div_eq_one_of_lt h2pos hhigh' (by omega)
        have hmV' : V' % 2^(n+1) = V' - 2^(n+1) := by
          have hdm : 2^(n+1) * (V' / 2^(n+1)) + V' % 2^(n+1) = V' :=
            Nat.div_add_mod V' (2^(n+1))
          rw [hV'1] at hdm
          omega
        have h1 : cs N (n+1) V ≤ sumD N (n+1) := cs_le_sumD N (n+1) V (by omega)
        have h2 : sumD N (n+1) < gapN N (n+2) := sumD_lt_gap N (n+1) (by omega)
        rw [Nat.div_eq_of_lt hlow, Nat.mod_eq_of_lt hlow, hV'1, hmV']
        rw [if_neg (by decide), if_pos (by decide)]
        have h3 : cs N (n+1) V < gapN N (n+2) := Nat.lt_of_le_of_lt h1 h2
        omega
    · -- 两位都高：递归
      have hdV : V / 2^(n+1) = 1 :=
        div_eq_one_of_lt h2pos hhigh (by omega)
      have hdV' : V' / 2^(n+1) = 1 :=
        div_eq_one_of_lt h2pos (by omega) (by omega)
      have hmV : V % 2^(n+1) = V - 2^(n+1) := by
        have hdm : 2^(n+1) * (V / 2^(n+1)) + V % 2^(n+1) = V :=
          Nat.div_add_mod V (2^(n+1))
        rw [hdV] at hdm
        omega
      have hmV' : V' % 2^(n+1) = V' - 2^(n+1) := by
        have hdm : 2^(n+1) * (V' / 2^(n+1)) + V' % 2^(n+1) = V' :=
          Nat.div_add_mod V' (2^(n+1))
        rw [hdV'] at hdm
        omega
      have hmod : V % 2^(n+1) < V' % 2^(n+1) := by omega
      have hlt' : V' % 2^(n+1) < 2^(n+1) := Nat.mod_lt _ h2pos
      rw [hdV, hdV', hmV, hmV']
      rw [if_pos (by decide)]
      have h := ih hnN (V % 2^(n+1)) (V' % 2^(n+1)) hmod hlt'
      rw [hmV, hmV'] at h
      omega

/-! ### 二进制位与 +1 进位结构 -/

/-- 第 i 位：bitVal i n = ((n / 2^i) % 2 == 1)。 -/
def bitVal (i n : Nat) : Bool := (n / 2^i) % 2 == 1

theorem bitVal_even (q i : Nat) : bitVal (i+1) (2*q) = bitVal i q := by
  unfold bitVal
  rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left q (by decide)]

theorem bitVal_odd (q i : Nat) : bitVal (i+1) (2*q+1) = bitVal i q := by
  unfold bitVal
  rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, ← Nat.div_div_eq_div_mul]
  have h : (2*q+1) / 2 = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left 1 q (by decide),
      Nat.div_eq_of_lt (by decide), Nat.zero_add]
  rw [h]

theorem bitVal_zero_even (q : Nat) : bitVal 0 (2*q) = false := by
  unfold bitVal
  rw [Nat.pow_zero, Nat.div_one, Nat.mul_comm 2 q, Nat.mul_mod_left]
  rfl

theorem bitVal_zero_odd (q : Nat) : bitVal 0 (2*q+1) = true := by
  unfold bitVal
  rw [Nat.pow_zero, Nat.div_one]
  have h : (2*q+1) % 2 = 1 := by
    have h2 : (2*q+1)/2 = q := by
      rw [Nat.add_comm, Nat.add_mul_div_left 1 q (by decide),
        Nat.div_eq_of_lt (by decide), Nat.zero_add]
    have h1 := Nat.div_add_mod (2*q+1) 2
    rw [h2] at h1
    omega
  rw [h]
  rfl

/-- 二进制 +1 进位结构：尾段 1 全变 0，首个 0 变 1，高位不变。 -/
theorem carry_structure (V : Nat) :
    ∃ m, (∀ i, i < m → bitVal i V = true ∧ bitVal i (V+1) = false) ∧
          bitVal m V = false ∧ bitVal m (V+1) = true ∧
          (∀ i, m < i → bitVal i V = bitVal i (V+1)) := by
  induction V using Nat.strongRecOn with
  | _ n ih =>
    have hdm := Nat.div_add_mod n 2
    have hm2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm2 with h0 | h1
    · -- 偶：n = 2q，m = 0
      obtain ⟨q, hn⟩ : ∃ q, n = 2*q := ⟨n/2, by omega⟩
      subst hn
      refine ⟨0, ?_, bitVal_zero_even q, bitVal_zero_odd q, ?_⟩
      · intro i hi; omega
      · intro i hi
        cases i with
        | zero => omega
        | succ i' => rw [bitVal_even, bitVal_odd]
    · -- 奇：n = 2q+1，对 q 用归纳假设
      obtain ⟨q, hn⟩ : ∃ q, n = 2*q + 1 := ⟨n/2, by omega⟩
      subst hn
      have h22 : 2*q+1+1 = 2*(q+1) := by omega
      rw [h22]
      obtain ⟨m', h1', h2', h3', h4'⟩ := ih q (by omega)
      refine ⟨m'+1, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨bitVal_zero_odd q, bitVal_zero_even (q+1)⟩
        | succ i' =>
          rw [bitVal_odd, bitVal_even]
          exact h1' i' (by omega)
      · rw [bitVal_odd]
        exact h2'
      · rw [bitVal_even]
        exact h3'
      · intro i hi
        cases i with
        | zero => omega
        | succ i' =>
          rw [bitVal_odd, bitVal_even]
          exact h4' i' (by omega)

#print axioms gapN_succ
#print axioms sumG_bound
#print axioms sumD_eq
#print axioms sumD_lt_gap
#print axioms cs_le_sumD
#print axioms cs_mono
#print axioms bitVal_even
#print axioms bitVal_odd
#print axioms bitVal_zero_even
#print axioms bitVal_zero_odd
#print axioms carry_structure
