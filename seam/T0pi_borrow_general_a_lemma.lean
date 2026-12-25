/-!
# 借位链一般 a 递归引理主体：第一梯队（第二十四轮）

第二十三轮试点（T0pi_borrow_general_a_pilot.lean）已证死三个 a 无关骨架事实
S1/S2/S3。本文件在其上推进递归引理主体的第一梯队，全部仍为 a 无关、纯 core、
零 import、零 sorry：

  L1 `pair_super_odd`（S1′′ 奇侧超递增）：Rsum N k + 5^N < w_{2k+1} 对一切
     k（2k+1 ≤ N）成立——S1 的奇侧对偶，归纳步比率 14/9 < 9/5；
     与 S1 一起构成「顶端选项排除」的双侧引擎。
  L2 `no_prune_all_prefixes`（S3 组装，完备性方向）：若 δ ∈ (0, w_0) 有合法
     completion（每对贡献 |c_j| ≤ w_{2j}，e0 ∈ {0,1}），则对每一个截断层
     k（1 ≤ k ≤ p），上层前缀残差 δ − e0·w_0 − Σ_{j≤k} c_j 都落在剪枝半径
     (−(Rsum N k + w_0), Rsum N k + w_0) 内——剪枝不剪合法 completion，
     对全部截断层一致成立（prune_necessity 的全层封装）。
  L3 `top_pair_binary` / `top_pair_forcing`（结构性方向第一步：顶端二叉强制）：
     窗口残差 δ ∈ (0, w_0) 的合法分解中，最高对 p 的贡献若取四个交换选项
     {−w_{2p−1}, 0, w_{2p}−w_{2p−1}, w_{2p}} 之一，则 o4 = w_{2p} 被
     S1 + 窗口上界排除、o1 = −w_{2p−1} 被 S1′′ + 窗口下界排除，故只剩
     0（对不参与）或对内交换 w_{2p} − w_{2p−1}——菜单四选一收成二选一。

后续梯队（未含在本文件）：非零交换后的残差不变量（r = δ − (w_{2p}−w_{2p−1})
不再落窗，需改用 θ_p = w_{2p} − w_{2p−1} − Rsum N (p−1) 型阈值刻画）与
逐对递归定形。绝对值一律写成双侧不等式（core 无 Int.abs 引理）。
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

/-! ### S1：层谱超递增（试点已证，原样收录） -/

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

/-! ### L1：S1′′ 奇侧超递增（本轮新证） -/

/-- L1（S1′′）：Rsum N k + 5^N < wgt N (2k+1)，对一切 k（2k+1 ≤ N）成立。
    S1 的奇侧对偶：归纳步用 w_{2k+1} + w_{2k+2} < w_{2k+3}
    （比率 14/9 < 9/5，即 70·M < 81·M）。 -/
theorem pair_super_odd (N : Nat) : ∀ k, 2 * k + 1 ≤ N →
    (Rsum N k : Int) + ((5 ^ N : Nat) : Int) < (wgt N (2 * k + 1) : Int) := by
  intro k
  induction k with
  | zero =>
    intro h
    have h1 : 1 ≤ N := by omega
    have hw0 : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 1) : Nat) : Int) * 5 := by
      have hn : (5 ^ N : Nat) = 5 ^ ((N - 1) + 1) := by congr 1; omega
      rw [hn, Nat.pow_add]
      exact congrArg Int.ofNat (by rfl)
    have hw1 : (wgt N (2 * 0 + 1) : Int) = ((5 ^ (N - 1) : Nat) : Int) * 9 := by
      have h01 : (2 * 0 + 1 : Nat) = 1 := by omega
      rw [h01]
      show Int.ofNat (9 ^ 1 * 5 ^ (N - 1)) = Int.ofNat (5 ^ (N - 1)) * 9
      rw [Nat.pow_one]
      exact congrArg Int.ofNat (Nat.mul_comm _ _)
    have hb := pow5_pos (N - 1)
    have hR0 : (Rsum N 0 : Int) = 0 := rfl
    rw [hR0, hw0, hw1]
    omega
  | succ k ih =>
    intro h
    have hih := ih (by omega)
    obtain ⟨M, hMdef⟩ : ∃ M : Nat, M = 9 ^ (2 * k + 1) * 5 ^ (N - (2 * k + 2)) := ⟨_, rfl⟩
    have hM : 0 < M := by
      rw [hMdef]
      exact Nat.mul_pos (pow_pos_two 9 (by decide) _) (pow_pos_two 5 (by decide) _)
    have hw1 : (wgt N (2 * k + 1) : Nat) = M * 5 := by
      rw [hMdef, Nat.mul_assoc]
      show 9 ^ (2 * k + 1) * 5 ^ (N - (2 * k + 1)) = _
      rw [show (N - (2 * k + 1) : Nat) = (N - (2 * k + 2)) + 1 from by omega,
        Nat.pow_add, Nat.pow_one, Nat.pow_succ]
    have hw2 : (wgt N (2 * k + 2) : Nat) = M * 9 := by
      rw [hMdef, Nat.mul_assoc]
      show 9 ^ (2 * k + 2) * 5 ^ (N - (2 * k + 2)) = _
      rw [show ((2:Nat) * k + 2) = (2 * k + 1) + 1 from by omega, pow_succ_l]
      ac_rfl
    have hw3 : (wgt N (2 * k + 3) : Nat) * 5 = M * 81 := by
      rw [hMdef, Nat.mul_assoc]
      show 9 ^ (2 * k + 3) * 5 ^ (N - (2 * k + 3)) * 5 = _
      have h9 : (9 ^ (2 * k + 3) : Nat) = 9 ^ (2 * k + 1) * 81 := by
        have h4 : ((2:Nat) * k + 3) = (2 * k + 1) + 2 := by omega
        rw [h4, Nat.pow_add]
      have h5 : (5 ^ (N - (2 * k + 3)) : Nat) * 5 = 5 ^ (N - (2 * k + 2)) := by
        have h5' : (N - (2 * k + 2) : Nat) = (N - (2 * k + 3)) + 1 := by omega
        rw [h5', Nat.pow_succ]
      rw [Nat.mul_assoc, h9, h5]
      ac_rfl
    have hw1I : (wgt N (2 * k + 1) : Int) = (M : Int) * 5 := congrArg Int.ofNat hw1
    have hw2I : (wgt N (2 * k + 2) : Int) = (M : Int) * 9 := congrArg Int.ofNat hw2
    have hw3I : (wgt N (2 * k + 3) : Int) * 5 = (M : Int) * 81 := congrArg Int.ofNat hw3
    have hMI : (0 : Int) < (M : Int) := Int.natCast_pos.mpr hM
    have hR : ((Rsum N (k + 1) : Int))
        = (Rsum N k : Int) + (wgt N (2 * (k + 1)) : Int) := rfl
    have h22 : (2 * (k + 1) : Nat) = 2 * k + 2 := by omega
    rw [h22] at hR
    have h23 : (2 * (k + 1) + 1 : Nat) = 2 * k + 3 := by omega
    rw [h23]
    omega

/-! ### S3 机制（试点已证，原样收录） -/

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

/-! ### L2：S3 组装——剪枝不剪合法 completion 的全层封装（本轮新证） -/

/-- L2（完备性方向）：若窗口残差 0 < δ < w_0 有合法 completion——
    δ = Σ_{j≤p} c j + e0·w_0，每对 |c j| ≤ w_{2j}，e0 ∈ {0,1}——
    则对每一个截断层 k（1 ≤ k ≤ p），上层前缀残差
    δ − e0·w_0 − Σ_{j≤k} c j 都落在剪枝半径内：
    −(Rsum N k + w_0) < S_k < Rsum N k + w_0。
    即以 |S| < Rsum N k + w_0 为半径的 DFS 剪枝在每一层都不剪掉合法 completion。 -/
theorem no_prune_all_prefixes (N p : Nat) (c : Nat → Int) (d e0 : Int)
    (hp : 2 * p ≤ N)
    (hc : ∀ j, 1 ≤ j → j ≤ p → -((wgt N (2 * j) : Int)) ≤ c j ∧ c j ≤ (wgt N (2 * j) : Int))
    (hd1 : 0 < d) (hd2 : d < ((5 ^ N : Nat) : Int)) (he0 : e0 = 0 ∨ e0 = 1)
    (_hsum : d = csum c p + e0 * ((5 ^ N : Nat) : Int)) :
    ∀ k, 1 ≤ k → k ≤ p →
      -((Rsum N k : Int)) - ((5 ^ N : Nat) : Int)
        < d - e0 * ((5 ^ N : Nat) : Int) - csum c k
      ∧ d - e0 * ((5 ^ N : Nat) : Int) - csum c k
        < (Rsum N k : Int) + ((5 ^ N : Nat) : Int) := by
  intro k hk1 hk2
  have h2k : 2 * k ≤ N := by omega
  exact prune_necessity N k h2k (d - e0 * ((5 ^ N : Nat) : Int) - csum c k) d e0 c
    (fun j hj1 hj2 => hc j hj1 (by omega)) hd1 hd2 he0 (by omega)

/-! ### L3：顶端二叉强制（结构性方向第一步，本轮新证） -/

/-- L3a（顶端选项排除）：窗口残差 δ ∈ (0, w_0) 的分解 δ = cp + s + e0·w_0 中，
    若低位余量 |s| ≤ Rsum N (p−1)（可达性必要条件），且 cp 取四个交换选项
    {w_{2p}, −w_{2p−1}, w_{2p}−w_{2p−1}, 0} 之一，则 o4 = w_{2p} 与
    o1 = −w_{2p−1} 均被排除：
    o4 使 δ ≥ w_{2p} − Rsum N (p−1) > 5^N > δ（S1 + 窗口上界，矛盾）；
    o1 使 δ ≤ −w_{2p−1} + Rsum N (p−1) + w_0 < 0 < δ（S1′′ + 窗口下界，矛盾）。
    故菜单四选一收成二选一：cp = 0 或 cp = w_{2p} − w_{2p−1}。 -/
theorem top_pair_binary (N p : Nat) (cp s d e0 : Int) (hp : 1 ≤ p) (h2p : 2 * p ≤ N)
    (hd1 : 0 < d) (hd2 : d < ((5 ^ N : Nat) : Int))
    (he0 : e0 = 0 ∨ e0 = 1)
    (hsum : d = cp + s + e0 * ((5 ^ N : Nat) : Int))
    (hs : -((Rsum N (p - 1) : Int)) ≤ s ∧ s ≤ (Rsum N (p - 1) : Int))
    (hmenu : cp = (wgt N (2 * p) : Int) ∨ cp = -((wgt N (2 * p - 1) : Int))
      ∨ cp = (wgt N (2 * p) : Int) - (wgt N (2 * p - 1) : Int) ∨ cp = 0) :
    cp = 0 ∨ cp = (wgt N (2 * p) : Int) - (wgt N (2 * p - 1) : Int) := by
  rcases hmenu with h | h | h | h
  · -- o4 = w_{2p}：S1 排除
    exfalso
    have hS1 := pair_super N (p - 1) (by omega)
    have heq : (2 * (p - 1 + 1) : Nat) = 2 * p := by omega
    rw [heq] at hS1
    rcases he0 with rfl | rfl
    · omega
    · omega
  · -- o1 = −w_{2p−1}：S1′′ 排除
    exfalso
    have hS1' := pair_super_odd N (p - 1) (by omega)
    have heq : (2 * (p - 1) + 1 : Nat) = 2 * p - 1 := by omega
    rw [heq] at hS1'
    rcases he0 with rfl | rfl
    · omega
    · omega
  · exact Or.inr h
  · exact Or.inl h

/-- L3b（顶端二叉强制，组合形式）：合法 completion（低位各对 |c j| ≤ w_{2j}，
    低位和由 csum_bound 自动给出可达性必要条件）的最高对贡献只能是
    0 或对内交换 w_{2p} − w_{2p−1}。 -/
theorem top_pair_forcing (N p : Nat) (c : Nat → Int) (d e0 : Int) (hp : 1 ≤ p)
    (h2p : 2 * p ≤ N)
    (hc : ∀ j, 1 ≤ j → j ≤ p - 1 → -((wgt N (2 * j) : Int)) ≤ c j ∧ c j ≤ (wgt N (2 * j) : Int))
    (hd1 : 0 < d) (hd2 : d < ((5 ^ N : Nat) : Int)) (he0 : e0 = 0 ∨ e0 = 1)
    (hsum : d = c p + csum c (p - 1) + e0 * ((5 ^ N : Nat) : Int))
    (hmenu : c p = (wgt N (2 * p) : Int) ∨ c p = -((wgt N (2 * p - 1) : Int))
      ∨ c p = (wgt N (2 * p) : Int) - (wgt N (2 * p - 1) : Int) ∨ c p = 0) :
    c p = 0 ∨ c p = (wgt N (2 * p) : Int) - (wgt N (2 * p - 1) : Int) := by
  have hcb := csum_bound c N (p - 1) (by omega) hc
  exact top_pair_binary N p (c p) (csum c (p - 1)) d e0 hp h2p hd1 hd2 he0 hsum hcb hmenu

#print axioms pair_super
#print axioms pair_super_odd
#print axioms no_prune_all_prefixes
#print axioms top_pair_binary
#print axioms top_pair_forcing
