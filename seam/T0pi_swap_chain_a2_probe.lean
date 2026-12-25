/-
# 借位链 a=2 续链探针（交换链 a≤1 探针的 a=2 扩展）

第八轮已证 a≤1 六条闭式链（T0pi_swap_chain_probe.lean）；a≥2 续链为低位对
(≤a) 上的交换，第九轮回执（borrow_chain_a2_receipt.py）数值闭合 N≤24。

本文件把 **a=2 的全部八条链（十 个 completion）** 定形为精确整数恒等式：

- 六条链 completion 唯一（B20/B21a/B21b/A21/A22a/A22b）；
- 两条链恰有两个 completion（B22 = B22a/B22b，A20 = A20a/A20b），
  与回执 N=24 观测一致；min-δ 胜出者分别为 B22a / A20a；
- 全部十个 δ 常数 c 满足 0 < c < 5^14，故 δ = c·5^{N−14} ∈ (0, w_0)
  对一切 N ≥ 16 成立（单次整数比较）。

ε 向量 N 无关性：extract_a2_chains.py / extract_a2_multi.py 在
N = 14..32（步长 2）逐位核验全部一致。纯 core，零 import，零 sorry。
-/

/-- 层谱权重：wgt N i = 9^i·5^{N−i}（β = 9/5 的分子端权重）。 -/
def wgt (N i : Nat) : Nat := 9 ^ i * 5 ^ (N - i)

/-- 链和：符号对列表的加权和（整数）。 -/
def chainSum (w : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (i, e) :: rest => e * w i + chainSum w rest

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

/-- 5 的幂为正。 -/
theorem pow5_pos (k : Nat) : 0 < ((5 ^ k : Nat) : Int) := by
  have h := pow_pos_two 5 (by decide) k
  omega

/-- 5 的幂按位拆分：5^N = 5^{N−k}·5^k（Int 视角）。 -/
theorem pow5_split (N k : Nat) (hk : k ≤ N) :
    ((5 ^ N : Nat) : Int) = ((5 ^ (N - k) : Nat) : Int) * ((5 ^ k : Nat) : Int) := by
  have hn : (5 ^ N : Nat) = 5 ^ ((N - k) + k) := by congr 1; omega
  rw [hn, Nat.pow_add, Int.natCast_mul]

/-! ### a=2 的十条链定义 -/

/-- B型 a=2, σ2=0, σ1=0。 -/
def chainB20 : List (Nat × Int) := [(1, -1), (3, -1), (6, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, 1)]

/-- B型 a=2, σ2=0, σ1=1。 -/
def chainB21a : List (Nat × Int) := [(1, 1), (2, -1), (3, -1), (6, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, 1)]

/-- B型 a=2, σ2=1, σ1=0。 -/
def chainB21b : List (Nat × Int) := [(2, 1), (4, -1), (6, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, 1)]

/-- B型 a=2, σ2=1, σ1=1, completion 1（min-δ 胜出）。 -/
def chainB22a : List (Nat × Int) := [(0, 1), (1, 1), (4, -1), (6, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, 1)]

/-- B型 a=2, σ2=1, σ1=1, completion 2。 -/
def chainB22b : List (Nat × Int) := [(0, 1), (2, -1), (3, 1), (4, -1), (6, -1), (8, -1), (10, -1), (12, -1), (13, -1), (14, 1)]

/-- A型 a=2, σ2=0, σ1=0, completion 1（min-δ 胜出）。 -/
def chainA20a : List (Nat × Int) := [(2, 1), (3, -1), (4, 1), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1), (14, -1)]

/-- A型 a=2, σ2=0, σ1=0, completion 2。 -/
def chainA20b : List (Nat × Int) := [(1, -1), (4, 1), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1), (14, -1)]

/-- A型 a=2, σ2=0, σ1=1。 -/
def chainA21 : List (Nat × Int) := [(0, 1), (2, -1), (4, 1), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1), (14, -1)]

/-- A型 a=2, σ2=1, σ1=0。 -/
def chainA22a : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, 1), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1), (14, -1)]

/-- A型 a=2, σ2=1, σ1=1。 -/
def chainA22b : List (Nat × Int) := [(0, 1), (1, 1), (3, 1), (6, 1), (8, 1), (10, 1), (12, 1), (13, 1), (14, -1)]

/-! ### 十条链和：精确整数恒等式 δ = c·5^{N−14} -/

theorem chainB20_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB20
      = (703463166 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainB20]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e1, e3, e6, e8, e10, e12, e13, e14]
  omega


theorem chainB21a_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB21a
      = (2900728791 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainB21a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e1, e2, e3, e6, e8, e10, e12, e13, e14]
  omega


theorem chainB21b_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB21b
      = (2988619416 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainB21b]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e2, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainB22a_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB22a
      = (303072541 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainB22a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [wgt_low N 0 14 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (14 - 0) : Int) = 6103515625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e0, e1, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainB22b_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB22b
      = (5137056916 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainB22b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [wgt_low N 0 14 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (14 - 0) : Int) = 6103515625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e0, e2, e3, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainA20a_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA20a
      = (966458709 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainA20a]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e2, e3, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainA20b_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA20b
      = (5800443084 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainA20b]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e1, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainA21_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA21
      = (3114896209 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainA21]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [wgt_low N 0 14 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (14 - 0) : Int) = 6103515625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 64072265625 := by
    rw [wgt_low N 4 14 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (14 - 4) : Int) = 64072265625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e0, e2, e4, e6, e8, e10, e12, e13, e14]
  omega


theorem chainA22a_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA22a
      = (3202786834 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainA22a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [wgt_low N 0 14 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (14 - 0) : Int) = 6103515625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 19775390625 := by
    rw [wgt_low N 2 14 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (14 - 2) : Int) = 19775390625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e0, e1, e2, e3, e6, e8, e10, e12, e13, e14]
  omega


theorem chainA22b_sum (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA22b
      = (5400052459 : Int) * ((5 ^ (N - 14) : Nat) : Int) := by
  simp only [chainSum, chainA22b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [wgt_low N 0 14 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (14 - 0) : Int) = 6103515625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 10986328125 := by
    rw [wgt_low N 1 14 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (14 - 1) : Int) = 10986328125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 35595703125 := by
    rw [wgt_low N 3 14 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (14 - 3) : Int) = 35595703125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 207594140625 := by
    rw [wgt_low N 6 14 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (14 - 6) : Int) = 207594140625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 672605015625 := by
    rw [wgt_low N 8 14 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (14 - 8) : Int) = 672605015625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 2179240250625 := by
    rw [wgt_low N 10 14 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (14 - 10) : Int) = 2179240250625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 7060738412025 := by
    rw [wgt_low N 12 14 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (14 - 12) : Int) = 7060738412025 from by decide]
  have e13 : (wgt N 13 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 12709329141645 := by
    rw [wgt_low N 13 14 (by omega) (by omega),
      show (9 ^ 13 * 5 ^ (14 - 13) : Int) = 12709329141645 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 14) : Nat) : Int) * 22876792454961 := by
    rw [wgt_low N 14 14 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (14 - 14) : Int) = 22876792454961 from by decide]
  rw [e0, e1, e3, e6, e8, e10, e12, e13, e14]
  omega


/-! ### 十条链全部落入 (0, w_0) -/

theorem chainB20_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB20 ∧
    chainSum (fun i => (wgt N i : Int)) chainB20 < ((5 ^ N : Nat) : Int) := by
  rw [chainB20_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (703463166 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB21a_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB21a ∧
    chainSum (fun i => (wgt N i : Int)) chainB21a < ((5 ^ N : Nat) : Int) := by
  rw [chainB21a_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (2900728791 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB21b_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB21b ∧
    chainSum (fun i => (wgt N i : Int)) chainB21b < ((5 ^ N : Nat) : Int) := by
  rw [chainB21b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (2988619416 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB22a_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB22a ∧
    chainSum (fun i => (wgt N i : Int)) chainB22a < ((5 ^ N : Nat) : Int) := by
  rw [chainB22a_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (303072541 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainB22b_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB22b ∧
    chainSum (fun i => (wgt N i : Int)) chainB22b < ((5 ^ N : Nat) : Int) := by
  rw [chainB22b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (5137056916 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA20a_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA20a ∧
    chainSum (fun i => (wgt N i : Int)) chainA20a < ((5 ^ N : Nat) : Int) := by
  rw [chainA20a_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (966458709 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA20b_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA20b ∧
    chainSum (fun i => (wgt N i : Int)) chainA20b < ((5 ^ N : Nat) : Int) := by
  rw [chainA20b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (5800443084 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA21_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA21 ∧
    chainSum (fun i => (wgt N i : Int)) chainA21 < ((5 ^ N : Nat) : Int) := by
  rw [chainA21_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (3114896209 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA22a_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA22a ∧
    chainSum (fun i => (wgt N i : Int)) chainA22a < ((5 ^ N : Nat) : Int) := by
  rw [chainA22a_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (3202786834 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

theorem chainA22b_bound (N : Nat) (hN : 16 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA22b ∧
    chainSum (fun i => (wgt N i : Int)) chainA22b < ((5 ^ N : Nat) : Int) := by
  rw [chainA22b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 14) : Nat) : Int) * 6103515625 := by
    rw [pow5_split N 14 (by omega),
      show ((5 ^ 14 : Nat) : Int) = 6103515625 from by decide]
  rw [hsplit]
  have hC : (5400052459 : Int) < 6103515625 := by decide
  exact ⟨by omega, by omega⟩

/-! ### min-δ 裁决（V3 在 a=2 的实例） -/

theorem chainB22_min (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB22a
      < chainSum (fun i => (wgt N i : Int)) chainB22b := by
  rw [chainB22a_sum N hN, chainB22b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hC : (303072541 : Int) < 5137056916 := by decide
  omega

theorem chainA20_min (N : Nat) (hN : 16 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA20a
      < chainSum (fun i => (wgt N i : Int)) chainA20b := by
  rw [chainA20a_sum N hN, chainA20b_sum N hN]
  have hP : 0 < ((5 ^ (N - 14) : Nat) : Int) := pow5_pos (N - 14)
  have hC : (966458709 : Int) < 5800443084 := by decide
  omega
