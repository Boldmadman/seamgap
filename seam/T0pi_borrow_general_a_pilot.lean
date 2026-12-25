/-!
# 借位链一般 a 递归引理试点：a 无关骨架（第二十三轮）

第八至二十二轮已把借位链闭式终止逐晚覆盖到 a≤4（completion 10→22→60，
约逐代 ×2.6；a=5 实测 64 链 156 个 completion）。本试点为「先攻一般 a
续链递归引理（归纳收口）」的决断提供可行性证据：把续链 DFS 的三个
**a 无关** 骨架事实在纯 core Lean 中定形并证死——

  S1 层谱超递增：前 k 对权重和 + w_0 < 第 k+1 对权重
     （Rsum N k + 5^N < wgt N (2(k+1))，对一切 k ≥ 0、2(k+1) ≤ N 成立；
     证明 = 归纳 + 比率 81/25 > 2）；
  S2 对内选项界：w_{2j−1} < w_{2j}，故任一对 j 的四个交换选项贡献
     绝对值 ≤ w_{2j}（σ=0 侧：−w_{2j−1}, 0, w_{2j}−w_{2j−1}, w_{2j}；
     σ=1 侧对偶）；
  S3 剪枝必要性：completion 窗口 0 < δ < w_0 下，任意前缀残差
     −(Rsum N k + w_0) < S < Rsum N k + w_0（e0 ∈ {0,1} 两案归一
     −w_0 < δ−e0·w_0 < w_0，再加低位贡献和的线性叠加界）。

三者均不含 a，是一般 a 归纳收口的公共前件：完备性方向 = S3
（通过剪枝的 ε 必为合法 completion），结构性方向 = S1+S2（逐对强制）。
纯 core，零 import，零 sorry。绝对值一律写成双侧不等式（core 无 Int.abs 引理，
omega 不展开 |·|）。
-/

/-- 层谱权重：wgt N i = 9^i·5^{N−i}（β = 9/5 的分子端权重）。 -/
def wgt (N i : Nat) : Nat := 9 ^ i * 5 ^ (N - i)

/-- Rsum N k = Σ_{j=1}^{k} wgt N (2j)：前 k 对权重和（DFS 剪枝半径）。 -/
def Rsum (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Rsum N k + wgt N (2 * (k + 1))

/-- 低位贡献和：c 1..k 的前缀和（残差分解用）。 -/
def csum (c : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => csum c k + c (k + 1)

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

theorem pow5_pos (k : Nat) : 0 < ((5 ^ k : Nat) : Int) := by
  have h := pow_pos_two 5 (by decide) k
  omega

theorem wgt_pos (N i : Nat) : 0 < (wgt N i : Int) := by
  show 0 < Int.ofNat (9 ^ i * 5 ^ (N - i))
  exact Int.natCast_pos.mpr
    (Nat.mul_pos (pow_pos_two 9 (by decide) i) (pow_pos_two 5 (by decide) (N - i)))

/-! ### S1：层谱超递增（归纳 + 比率 81/25 > 2） -/

/-- S1：Rsum N k + 5^N < wgt N (2(k+1))，对一切 k 成立（a 无关）。 -/
theorem pair_super (N : Nat) : ∀ k, 2 * (k + 1) ≤ N →
    (Rsum N k : Int) + ((5 ^ N : Nat) : Int) < (wgt N (2 * (k + 1)) : Int) := by
  intro k
  induction k with
  | zero =>
    intro h
    have h2 : 2 ≤ N := by omega
    have hw0 : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 2) : Nat) : Int) * 25 := by
      have hn : (5 ^ N : Nat) = 5 ^ ((N - 2) + 2) := by congr 1; omega
      rw [hn, Nat.pow_add]
      exact congrArg Int.ofNat (by rfl)
    have hwgt : (wgt N 2 : Int) = ((5 ^ (N - 2) * 81 : Nat) : Int) := by
      show Int.ofNat (81 * 5 ^ (N - 2)) = Int.ofNat (5 ^ (N - 2) * 81)
      exact congrArg Int.ofNat (Nat.mul_comm _ _)
    have hb := pow5_pos (N - 2)
    have hR0 : (Rsum N 0 : Int) = 0 := rfl
    rw [hwgt, hw0, hR0]
    omega
  | succ k ih =>
    intro h
    have h2k1 : 2 * (k + 1) ≤ N := by omega
    have hih := ih h2k1
    have hR : ((Rsum N (k + 1) : Int))
        = (Rsum N k : Int) + (wgt N (2 * (k + 1)) : Int) := rfl
    have e2 : 9 ^ (2 * k + 4) = 9 ^ (2 * k + 2) * 81 := by
      have h4 : ((2:Nat) * k + 4) = (2 * k + 2) + 2 := by omega
      rw [h4, Nat.pow_add]
    have e1' : 5 ^ (N - (2 * k + 2)) = 5 ^ (N - (2 * k + 4)) * 25 := by
      have e1 : N - (2 * k + 2) = (N - (2 * k + 4)) + 2 := by omega
      rw [e1, Nat.pow_add]
    have hrat : (wgt N (2 * (k + 1 + 1)) : Nat) * 25 = (wgt N (2 * (k + 1)) : Nat) * 81 := by
      have h22 : ((2:Nat) * (k + 1 + 1)) = (2 * k + 4) := by omega
      rw [h22]
      show 9 ^ (2 * k + 4) * 5 ^ (N - (2 * k + 4)) * 25
         = 9 ^ (2 * k + 2) * 5 ^ (N - (2 * k + 2)) * 81
      rw [e2, e1']
      ac_rfl
    have hratI : (wgt N (2 * (k + 1 + 1)) : Int) * 25 = (wgt N (2 * (k + 1)) : Int) * 81 :=
      congrArg Int.ofNat hrat
    have hw1 := wgt_pos N (2 * (k + 1))
    have hw2 := wgt_pos N (2 * (k + 1 + 1))
    have hW := pow5_pos N
    omega

/-! ### S2：对内选项界 -/

/-- S2 基础：1 ≤ j、2j ≤ N 时 w_{2j−1} < w_{2j}。 -/
theorem wgt_pair_mono (N j : Nat) (hj : 1 ≤ j) (h2j : 2 * j ≤ N) :
    (wgt N (2 * j - 1) : Int) < (wgt N (2 * j) : Int) := by
  have hexp : N - (2 * j - 1) = (N - 2 * j) + 1 := by omega
  have hpow : 9 ^ (2 * j) = 9 ^ (2 * j - 1) * 9 := by
    conv => lhs; rw [show ((2:Nat) * j) = ((2 * j - 1) + 1) from by omega]
    rw [pow_succ_l]
  have hbase : 0 < (9 ^ (2 * j - 1) * 5 ^ (N - 2 * j) : Nat) :=
    Nat.mul_pos (pow_pos_two 9 (by decide) _) (pow_pos_two 5 (by decide) _)
  have hw1 : (9 ^ (2 * j - 1) * 5 ^ (N - (2 * j - 1)) : Nat)
      = 9 ^ (2 * j - 1) * 5 ^ (N - 2 * j) * 5 := by
    rw [hexp, Nat.pow_add, Nat.pow_one]
    ac_rfl
  have hw2 : (9 ^ (2 * j) * 5 ^ (N - 2 * j) : Nat)
      = 9 ^ (2 * j - 1) * 5 ^ (N - 2 * j) * 9 := by rw [hpow]; ac_rfl
  show Int.ofNat (9 ^ (2 * j - 1) * 5 ^ (N - (2 * j - 1)))
      < Int.ofNat (9 ^ (2 * j) * 5 ^ (N - 2 * j))
  rw [hw1, hw2]
  exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_left (by decide : (5 : Nat) < 9) hbase)

/-! ### S3：剪枝必要性（双侧不等式口径） -/

/-- 窗口两案归一：0 < δ < w_0、e0 ∈ {0,1} 时 −w_0 < δ − e0·w_0 < w_0。 -/
theorem window_case (d W : Int) (hW : 0 < W) (hd1 : 0 < d) (hd2 : d < W)
    (e0 : Int) (he0 : e0 = 0 ∨ e0 = 1) :
    -W < d - e0 * W ∧ d - e0 * W < W := by
  rcases he0 with rfl | rfl
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-- 低位贡献和的界：每对贡献 −w_{2j} ≤ c j ≤ w_{2j}（1 ≤ j ≤ k）时
    −Rsum N k ≤ csum c k ≤ Rsum N k。 -/
theorem csum_bound (c : Nat → Int) (N : Nat) : ∀ k, 2 * k ≤ N →
    (∀ j, 1 ≤ j → j ≤ k → -((wgt N (2 * j) : Int)) ≤ c j ∧ c j ≤ (wgt N (2 * j) : Int)) →
    -((Rsum N k : Int)) ≤ csum c k ∧ csum c k ≤ (Rsum N k : Int) := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [csum, Rsum]
    exact ⟨by omega, by omega⟩
  | succ k ih =>
    intro h2 hc
    have h2k : 2 * k ≤ N := by omega
    have h1 := ih h2k (fun j hj1 hj2 => hc j hj1 (by omega))
    have hc1 := hc (k + 1) (by omega) (by omega)
    have hrec : csum c (k + 1) = csum c k + c (k + 1) := rfl
    have hR : ((Rsum N (k + 1) : Int))
        = (Rsum N k : Int) + (wgt N (2 * (k + 1)) : Int) := rfl
    exact ⟨by omega, by omega⟩

/-- S3：剪枝必要性（a 无关）。
    若 δ = S + Σ_{j≤k} c j + e0·w_0 落在窗口 0 < δ < w_0 内，
    且每对贡献 −w_{2j} ≤ c j ≤ w_{2j}，则前缀残差
    −(Rsum N k + w_0) < S < Rsum N k + w_0——
    即 DFS 剪枝 |S| < R + w_0 不会剪掉任何合法 completion。 -/
theorem prune_necessity (N k : Nat) (h2k : 2 * k ≤ N)
    (S d e0 : Int) (c : Nat → Int)
    (hc : ∀ j, 1 ≤ j → j ≤ k → -((wgt N (2 * j) : Int)) ≤ c j ∧ c j ≤ (wgt N (2 * j) : Int))
    (hd1 : 0 < d) (hd2 : d < ((5 ^ N : Nat) : Int))
    (he0 : e0 = 0 ∨ e0 = 1)
    (hsum : d = S + csum c k + e0 * ((5 ^ N : Nat) : Int)) :
    -((Rsum N k : Int)) - ((5 ^ N : Nat) : Int) < S
      ∧ S < (Rsum N k : Int) + ((5 ^ N : Nat) : Int) := by
  have hcb := csum_bound c N k h2k hc
  rcases he0 with rfl | rfl
  · have hW : 0 < ((5 ^ N : Nat) : Int) := pow5_pos N
    have hwc := window_case d _ hW hd1 hd2 0 (Or.inl rfl)
    exact ⟨by omega, by omega⟩
  · have hW : 0 < ((5 ^ N : Nat) : Int) := pow5_pos N
    have hwc := window_case d _ hW hd1 hd2 1 (Or.inr rfl)
    exact ⟨by omega, by omega⟩

#print axioms pair_super
#print axioms wgt_pair_mono
#print axioms prune_necessity
