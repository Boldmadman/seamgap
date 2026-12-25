/-
# 借位链 a=4 续链探针（交换链 a≤3 探针的 a=4 扩展）

第二十一轮已证 a=3 十六条链（22 个 completion）闭式终止
（T0pi_swap_chain_a3_probe.lean）；a≥2 续链为低位对 (≤a) 上的交换，
第二十二轮回执（borrow_chain_a4_receipt.py）数值闭合 N=18..34。

本文件把 **a=4 的全部三十二条链（60 个 completion）** 定形为精确整数恒等式：

- 十四条链 completion 唯一；十八条链多 completion（2–4 个），min-δ 胜出者
  为各链 δ 最小的 completion（后缀 a）；
- 全部 60 个 δ 常数 c 满足 0 < c < 5^18，故 δ = c·5^{N−18} ∈ (0, w_0)
  对一切 N ≥ 18 成立（单次整数比较）。

ε 向量 N 无关性：borrow_chain_a4_receipt.py 在 N = 18..34（步长 2）
逐位核验全部一致。纯 core，零 import，零 sorry。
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

/-! ### a=4 的 60 个 completion 链定义 -/
/-- B0000 的链定义。 -/
def chainB0000 : List (Nat × Int) := [(0, 1), (1, -1), (5, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0001 的链定义。 -/
def chainB0001 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (5, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0010 的链定义。 -/
def chainB0010 : List (Nat × Int) := [(0, 1), (1, -1), (5, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0010a 的链定义。 -/
def chainB0010a : List (Nat × Int) := [(0, 1), (2, 1), (3, 1), (4, -1), (5, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0011 的链定义。 -/
def chainB0011 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (5, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0100 的链定义。 -/
def chainB0100 : List (Nat × Int) := [(0, 1), (3, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0100a 的链定义。 -/
def chainB0100a : List (Nat × Int) := [(1, -1), (2, 1), (3, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0100b 的链定义。 -/
def chainB0100b : List (Nat × Int) := [(0, 1), (2, 1), (4, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0101 的链定义。 -/
def chainB0101 : List (Nat × Int) := [(0, 1), (3, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0101a 的链定义。 -/
def chainB0101a : List (Nat × Int) := [(1, 1), (3, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0110 的链定义。 -/
def chainB0110 : List (Nat × Int) := [(3, 1), (4, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B0111 的链定义。 -/
def chainB0111 : List (Nat × Int) := [(3, 1), (4, -1), (5, 1), (6, -1), (7, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1000 的链定义。 -/
def chainB1000 : List (Nat × Int) := [(0, 1), (3, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1000a 的链定义。 -/
def chainB1000a : List (Nat × Int) := [(1, -1), (2, 1), (3, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1000b 的链定义。 -/
def chainB1000b : List (Nat × Int) := [(0, 1), (2, 1), (4, 1), (5, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1001 的链定义。 -/
def chainB1001 : List (Nat × Int) := [(0, 1), (3, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1010 的链定义。 -/
def chainB1010 : List (Nat × Int) := [(3, 1), (4, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1011 的链定义。 -/
def chainB1011 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (3, 1), (4, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1011a 的链定义。 -/
def chainB1011a : List (Nat × Int) := [(3, 1), (4, -1), (6, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1011b 的链定义。 -/
def chainB1011b : List (Nat × Int) := [(0, 1), (2, -1), (4, -1), (5, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1100 的链定义。 -/
def chainB1100 : List (Nat × Int) := [(4, 1), (5, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1100a 的链定义。 -/
def chainB1100a : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1101 的链定义。 -/
def chainB1101 : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (4, 1), (5, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1101a 的链定义。 -/
def chainB1101a : List (Nat × Int) := [(1, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1101b 的链定义。 -/
def chainB1101b : List (Nat × Int) := [(4, 1), (5, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1101c 的链定义。 -/
def chainB1101c : List (Nat × Int) := [(0, 1), (2, -1), (3, -1), (4, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1110 的链定义。 -/
def chainB1110 : List (Nat × Int) := [(0, 1), (2, 1), (3, 1), (5, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1110a 的链定义。 -/
def chainB1110a : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1111 的链定义。 -/
def chainB1111 : List (Nat × Int) := [(1, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- B1111a 的链定义。 -/
def chainB1111a : List (Nat × Int) := [(2, -1), (3, 1), (6, -1), (7, 1), (8, -1), (10, -1), (12, -1), (14, -1), (16, -1), (17, -1), (18, 1)]
/-- A0000 的链定义。 -/
def chainA0000 : List (Nat × Int) := [(0, 1), (2, 1), (3, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0000a 的链定义。 -/
def chainA0000a : List (Nat × Int) := [(0, 1), (1, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0001 的链定义。 -/
def chainA0001 : List (Nat × Int) := [(1, 1), (2, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0001a 的链定义。 -/
def chainA0001a : List (Nat × Int) := [(2, -1), (3, -1), (5, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0010 的链定义。 -/
def chainA0010 : List (Nat × Int) := [(2, 1), (3, 1), (4, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0010a 的链定义。 -/
def chainA0010a : List (Nat × Int) := [(0, 1), (4, -1), (5, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0010b 的链定义。 -/
def chainA0010b : List (Nat × Int) := [(0, 1), (1, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0010c 的链定义。 -/
def chainA0010c : List (Nat × Int) := [(1, -1), (2, 1), (4, -1), (5, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0011 的链定义。 -/
def chainA0011 : List (Nat × Int) := [(1, 1), (2, -1), (6, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0011a 的链定义。 -/
def chainA0011a : List (Nat × Int) := [(0, 1), (4, -1), (5, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0100 的链定义。 -/
def chainA0100 : List (Nat × Int) := [(2, 1), (4, 1), (5, 1), (7, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0100a 的链定义。 -/
def chainA0100a : List (Nat × Int) := [(0, 1), (3, -1), (4, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0100b 的链定义。 -/
def chainA0100b : List (Nat × Int) := [(1, -1), (2, 1), (3, -1), (4, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0101 的链定义。 -/
def chainA0101 : List (Nat × Int) := [(0, 1), (3, -1), (4, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0110 的链定义。 -/
def chainA0110 : List (Nat × Int) := [(3, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0111 的链定义。 -/
def chainA0111 : List (Nat × Int) := [(2, -1), (4, -1), (5, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0111a 的链定义。 -/
def chainA0111a : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (3, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A0111b 的链定义。 -/
def chainA0111b : List (Nat × Int) := [(3, 1), (6, -1), (8, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1000 的链定义。 -/
def chainA1000 : List (Nat × Int) := [(0, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1001 的链定义。 -/
def chainA1001 : List (Nat × Int) := [(0, 1), (3, -1), (4, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1010 的链定义。 -/
def chainA1010 : List (Nat × Int) := [(0, 1), (1, -1), (3, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1010a 的链定义。 -/
def chainA1010a : List (Nat × Int) := [(3, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1011 的链定义。 -/
def chainA1011 : List (Nat × Int) := [(2, -1), (4, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1011a 的链定义。 -/
def chainA1011a : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (3, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1011b 的链定义。 -/
def chainA1011b : List (Nat × Int) := [(3, 1), (5, -1), (6, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1100 的链定义。 -/
def chainA1100 : List (Nat × Int) := [(1, -1), (2, 1), (5, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1101 的链定义。 -/
def chainA1101 : List (Nat × Int) := [(2, -1), (3, -1), (4, 1), (5, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1101a 的链定义。 -/
def chainA1101a : List (Nat × Int) := [(1, 1), (5, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1110 的链定义。 -/
def chainA1110 : List (Nat × Int) := [(1, -1), (2, 1), (5, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]
/-- A1111 的链定义。 -/
def chainA1111 : List (Nat × Int) := [(1, 1), (5, 1), (7, 1), (10, 1), (12, 1), (14, 1), (16, 1), (17, 1), (18, -1)]

/-! ### 60 条链和：精确整数恒等式 δ = c·5^{N−18} -/
theorem chainB0000_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0000
      = (1563664019626 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0000]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0001_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0001
      = (2936955035251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0001]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0010_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0010
      = (1563664019626 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0010]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0010a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0010a
      = (2991886675876 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0010a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e3, e4, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0011_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0011
      = (2936955035251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0011]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0100_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0100
      = (599064410251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0100]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0100a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0100a
      = (2277531207126 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0100a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0100b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0100b
      = (3169865191501 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0100b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e4, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0101_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0101
      = (599064410251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0101]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0101a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0101a
      = (3650822222751 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0101a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0110_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0110
      = (1233830035251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0110]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e4, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB0111_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0111
      = (1233830035251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB0111]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e4, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1000_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1000
      = (1175714800876 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1000]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1000a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1000a
      = (2854181597751 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1000a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1000b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1000b
      = (3746515582126 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1000b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e4, e5, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1001_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1001
      = (1175714800876 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1001]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1010_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1010
      = (1810480425876 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1010]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1011_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1011
      = (132013629001 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1011]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1011a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1011a
      = (1810480425876 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1011a]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1011b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1011b
      = (2734015582126 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1011b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e4, e5, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1100_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1100
      = (1988458941501 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1100]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1100a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1100a
      = (2966925738376 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1100a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1101_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101
      = (309992144626 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1101]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1101a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101a
      = (525519488376 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1101a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1101b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101b
      = (1988458941501 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1101b]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1101c_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101c
      = (2911994097751 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1101c]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e3, e4, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1110_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1110
      = (364923785251 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1110]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e3, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1110a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1110a
      = (2966925738376 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1110a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1111_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1111
      = (525519488376 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1111]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainB1111a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1111a
      = (3546759722751 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainB1111a]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e3, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0000_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0000
      = (267937542874 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0000]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e2, e3, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0000a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0000a
      = (3289177777249 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0000a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0001_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0001
      = (847771527249 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0001]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0001a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0001a
      = (3449773480374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0001a]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e3, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0010_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010
      = (902703167874 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0010]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e3, e4, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0010a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010a
      = (1826238324124 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0010a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0010b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010b
      = (3289177777249 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0010b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0010c_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010c
      = (3504705120999 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0010c]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0011_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0011
      = (847771527249 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0011]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e6, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0011a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0011a
      = (1826238324124 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0011a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e4, e5, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0100_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0100
      = (1080681683499 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0100]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e4, e5, e7, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0100a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0100a
      = (2004216839749 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0100a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0100b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0100b
      = (3682683636624 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0100b]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0101_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0101
      = (2004216839749 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0101]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e4, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0110_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0110
      = (2638982464749 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0110]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0111_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0111
      = (68181683499 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0111]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e4, e5, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0111a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0111a
      = (960515667874 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0111a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA0111b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0111b
      = (2638982464749 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA0111b]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 420378134765625 := by
    rw [wgt_low N 8 18 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (18 - 8) : Int) = 420378134765625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e6, e8, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1000_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1000
      = (2580867230374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1000]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e4, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1001_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1001
      = (2580867230374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1001]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e3, e4, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1010_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1010
      = (163875042874 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1010]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1010a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1010a
      = (3215632855374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1010a]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1011_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1011
      = (644832074124 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1011]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e4, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1011a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1011a
      = (1537166058499 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1011a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [wgt_low N 0 18 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (18 - 0) : Int) = 3814697265625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e0, e1, e2, e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1011b_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1011b
      = (3215632855374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1011b]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 129746337890625 := by
    rw [wgt_low N 6 18 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (18 - 6) : Int) = 129746337890625 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e3, e5, e6, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1100_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1100
      = (877742230374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1100]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1101_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1101
      = (822810589749 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1101]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 22247314453125 := by
    rw [wgt_low N 3 18 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (18 - 3) : Int) = 22247314453125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 40045166015625 := by
    rw [wgt_low N 4 18 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (18 - 4) : Int) = 40045166015625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e2, e3, e4, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1101a_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1101a
      = (2251033245999 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1101a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1110_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1110
      = (877742230374 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1110]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 12359619140625 := by
    rw [wgt_low N 2 18 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (18 - 2) : Int) = 12359619140625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e2, e5, e7, e10, e12, e14, e16, e17, e18]
  omega
theorem chainA1111_sum (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1111
      = (2251033245999 : Int) * ((5 ^ (N - 18) : Nat) : Int) := by
  simp only [chainSum, chainA1111]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 6866455078125 := by
    rw [wgt_low N 1 18 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (18 - 1) : Int) = 6866455078125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 72081298828125 := by
    rw [wgt_low N 5 18 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (18 - 5) : Int) = 72081298828125 from by decide]
  have e7 : (wgt N 7 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 233543408203125 := by
    rw [wgt_low N 7 18 (by omega) (by omega),
      show (9 ^ 7 * 5 ^ (18 - 7) : Int) = 233543408203125 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 1362025156640625 := by
    rw [wgt_low N 10 18 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (18 - 10) : Int) = 1362025156640625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 4412961507515625 := by
    rw [wgt_low N 12 18 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (18 - 12) : Int) = 4412961507515625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 14297995284350625 := by
    rw [wgt_low N 14 18 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (18 - 14) : Int) = 14297995284350625 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 46325504721296025 := by
    rw [wgt_low N 16 18 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (18 - 16) : Int) = 46325504721296025 from by decide]
  have e17 : (wgt N 17 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 83385908498332845 := by
    rw [wgt_low N 17 18 (by omega) (by omega),
      show (9 ^ 17 * 5 ^ (18 - 17) : Int) = 83385908498332845 from by decide]
  have e18 : (wgt N 18 : Int) = ((5 ^ (N - 18) : Nat) : Int) * 150094635296999121 := by
    rw [wgt_low N 18 18 (by omega) (by omega),
      show (9 ^ 18 * 5 ^ (18 - 18) : Int) = 150094635296999121 from by decide]
  rw [e1, e5, e7, e10, e12, e14, e16, e17, e18]
  omega

/-! ### 60 条链的界：0 < δ < 5^N -/
theorem chainB0000_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0000 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0000 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0000_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1563664019626 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0001_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0001 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0001 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0001_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2936955035251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0010_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0010 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0010 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0010_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1563664019626 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0010a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0010a ∧
    chainSum (fun i => (wgt N i : Int)) chainB0010a < ((5 ^ N : Nat) : Int) := by
  rw [chainB0010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2991886675876 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0011_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0011 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0011 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0011_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2936955035251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0100_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0100 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0100 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0100_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (599064410251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0100a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0100a ∧
    chainSum (fun i => (wgt N i : Int)) chainB0100a < ((5 ^ N : Nat) : Int) := by
  rw [chainB0100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2277531207126 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0100b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0100b ∧
    chainSum (fun i => (wgt N i : Int)) chainB0100b < ((5 ^ N : Nat) : Int) := by
  rw [chainB0100b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3169865191501 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0101_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0101 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0101 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0101_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (599064410251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0101a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0101a ∧
    chainSum (fun i => (wgt N i : Int)) chainB0101a < ((5 ^ N : Nat) : Int) := by
  rw [chainB0101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3650822222751 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0110_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0110 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0110 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0110_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1233830035251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB0111_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB0111 ∧
    chainSum (fun i => (wgt N i : Int)) chainB0111 < ((5 ^ N : Nat) : Int) := by
  rw [chainB0111_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1233830035251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1000_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1000 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1000 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1000_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1175714800876 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1000a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1000a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1000a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1000a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2854181597751 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1000b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1000b ∧
    chainSum (fun i => (wgt N i : Int)) chainB1000b < ((5 ^ N : Nat) : Int) := by
  rw [chainB1000b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3746515582126 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1001_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1001 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1001 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1001_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1175714800876 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1010_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1010 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1010 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1010_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1810480425876 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1011_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1011 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1011 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1011_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (132013629001 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1011a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1011a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1011a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1810480425876 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1011b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1011b ∧
    chainSum (fun i => (wgt N i : Int)) chainB1011b < ((5 ^ N : Nat) : Int) := by
  rw [chainB1011b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2734015582126 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1100_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1100 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1100 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1100_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1988458941501 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1100a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1100a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1100a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2966925738376 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1101_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1101 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1101 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1101_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (309992144626 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1101a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1101a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1101a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (525519488376 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1101b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1101b ∧
    chainSum (fun i => (wgt N i : Int)) chainB1101b < ((5 ^ N : Nat) : Int) := by
  rw [chainB1101b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1988458941501 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1101c_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1101c ∧
    chainSum (fun i => (wgt N i : Int)) chainB1101c < ((5 ^ N : Nat) : Int) := by
  rw [chainB1101c_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2911994097751 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1110_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1110 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1110 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1110_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (364923785251 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1110a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1110a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1110a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1110a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2966925738376 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1111_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1111 ∧
    chainSum (fun i => (wgt N i : Int)) chainB1111 < ((5 ^ N : Nat) : Int) := by
  rw [chainB1111_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (525519488376 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB1111a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB1111a ∧
    chainSum (fun i => (wgt N i : Int)) chainB1111a < ((5 ^ N : Nat) : Int) := by
  rw [chainB1111a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3546759722751 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0000_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0000 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0000 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0000_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (267937542874 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0000a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0000a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0000a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0000a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3289177777249 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0001_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0001 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0001 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0001_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (847771527249 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0001a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0001a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0001a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0001a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3449773480374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0010_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0010 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0010 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0010_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (902703167874 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0010a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0010a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0010a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1826238324124 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0010b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0010b ∧
    chainSum (fun i => (wgt N i : Int)) chainA0010b < ((5 ^ N : Nat) : Int) := by
  rw [chainA0010b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3289177777249 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0010c_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0010c ∧
    chainSum (fun i => (wgt N i : Int)) chainA0010c < ((5 ^ N : Nat) : Int) := by
  rw [chainA0010c_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3504705120999 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0011_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0011 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0011 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0011_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (847771527249 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0011a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0011a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0011a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1826238324124 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0100_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0100 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0100 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0100_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1080681683499 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0100a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0100a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0100a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2004216839749 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0100b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0100b ∧
    chainSum (fun i => (wgt N i : Int)) chainA0100b < ((5 ^ N : Nat) : Int) := by
  rw [chainA0100b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3682683636624 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0101_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0101 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0101 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0101_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2004216839749 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0110_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0110 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0110 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0110_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2638982464749 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0111_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0111 ∧
    chainSum (fun i => (wgt N i : Int)) chainA0111 < ((5 ^ N : Nat) : Int) := by
  rw [chainA0111_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (68181683499 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0111a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0111a ∧
    chainSum (fun i => (wgt N i : Int)) chainA0111a < ((5 ^ N : Nat) : Int) := by
  rw [chainA0111a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (960515667874 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA0111b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA0111b ∧
    chainSum (fun i => (wgt N i : Int)) chainA0111b < ((5 ^ N : Nat) : Int) := by
  rw [chainA0111b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2638982464749 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1000_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1000 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1000 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1000_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2580867230374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1001_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1001 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1001 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1001_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2580867230374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1010_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1010 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1010 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1010_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (163875042874 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1010a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1010a ∧
    chainSum (fun i => (wgt N i : Int)) chainA1010a < ((5 ^ N : Nat) : Int) := by
  rw [chainA1010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3215632855374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1011_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1011 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1011 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1011_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (644832074124 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1011a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1011a ∧
    chainSum (fun i => (wgt N i : Int)) chainA1011a < ((5 ^ N : Nat) : Int) := by
  rw [chainA1011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (1537166058499 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1011b_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1011b ∧
    chainSum (fun i => (wgt N i : Int)) chainA1011b < ((5 ^ N : Nat) : Int) := by
  rw [chainA1011b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (3215632855374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1100_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1100 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1100 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1100_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (877742230374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1101_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1101 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1101 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1101_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (822810589749 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1101a_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1101a ∧
    chainSum (fun i => (wgt N i : Int)) chainA1101a < ((5 ^ N : Nat) : Int) := by
  rw [chainA1101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2251033245999 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1110_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1110 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1110 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1110_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (877742230374 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA1111_bound (N : Nat) (hN : 20 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA1111 ∧
    chainSum (fun i => (wgt N i : Int)) chainA1111 < ((5 ^ N : Nat) : Int) := by
  rw [chainA1111_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 18) : Nat) : Int) * 3814697265625 := by
    rw [pow5_split N 18 (by omega),
      show ((5 ^ 18 : Nat) : Int) = 3814697265625 from by decide]
  rw [hsplit]
  have hC : (2251033245999 : Int) < 3814697265625 := by decide
  exact ⟨by omega, by omega⟩

/-! ### min-δ 裁决（V3 在 a=4 多 completion 链的实例） -/

theorem chainB0010_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0010
      < chainSum (fun i => (wgt N i : Int)) chainB0010a := by
  rw [chainB0010_sum N hN, chainB0010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1563664019626 : Int) < 2991886675876 := by decide
  omega

theorem chainB0100_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0100
      < chainSum (fun i => (wgt N i : Int)) chainB0100a := by
  rw [chainB0100_sum N hN, chainB0100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (599064410251 : Int) < 2277531207126 := by decide
  omega

theorem chainB0100_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0100
      < chainSum (fun i => (wgt N i : Int)) chainB0100b := by
  rw [chainB0100_sum N hN, chainB0100b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (599064410251 : Int) < 3169865191501 := by decide
  omega

theorem chainB0101_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB0101
      < chainSum (fun i => (wgt N i : Int)) chainB0101a := by
  rw [chainB0101_sum N hN, chainB0101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (599064410251 : Int) < 3650822222751 := by decide
  omega

theorem chainB1000_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1000
      < chainSum (fun i => (wgt N i : Int)) chainB1000a := by
  rw [chainB1000_sum N hN, chainB1000a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1175714800876 : Int) < 2854181597751 := by decide
  omega

theorem chainB1000_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1000
      < chainSum (fun i => (wgt N i : Int)) chainB1000b := by
  rw [chainB1000_sum N hN, chainB1000b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1175714800876 : Int) < 3746515582126 := by decide
  omega

theorem chainB1011_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1011
      < chainSum (fun i => (wgt N i : Int)) chainB1011a := by
  rw [chainB1011_sum N hN, chainB1011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (132013629001 : Int) < 1810480425876 := by decide
  omega

theorem chainB1011_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1011
      < chainSum (fun i => (wgt N i : Int)) chainB1011b := by
  rw [chainB1011_sum N hN, chainB1011b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (132013629001 : Int) < 2734015582126 := by decide
  omega

theorem chainB1100_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1100
      < chainSum (fun i => (wgt N i : Int)) chainB1100a := by
  rw [chainB1100_sum N hN, chainB1100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1988458941501 : Int) < 2966925738376 := by decide
  omega

theorem chainB1101_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101
      < chainSum (fun i => (wgt N i : Int)) chainB1101a := by
  rw [chainB1101_sum N hN, chainB1101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (309992144626 : Int) < 525519488376 := by decide
  omega

theorem chainB1101_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101
      < chainSum (fun i => (wgt N i : Int)) chainB1101b := by
  rw [chainB1101_sum N hN, chainB1101b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (309992144626 : Int) < 1988458941501 := by decide
  omega

theorem chainB1101_min_3 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1101
      < chainSum (fun i => (wgt N i : Int)) chainB1101c := by
  rw [chainB1101_sum N hN, chainB1101c_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (309992144626 : Int) < 2911994097751 := by decide
  omega

theorem chainB1110_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1110
      < chainSum (fun i => (wgt N i : Int)) chainB1110a := by
  rw [chainB1110_sum N hN, chainB1110a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (364923785251 : Int) < 2966925738376 := by decide
  omega

theorem chainB1111_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB1111
      < chainSum (fun i => (wgt N i : Int)) chainB1111a := by
  rw [chainB1111_sum N hN, chainB1111a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (525519488376 : Int) < 3546759722751 := by decide
  omega

theorem chainA0000_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0000
      < chainSum (fun i => (wgt N i : Int)) chainA0000a := by
  rw [chainA0000_sum N hN, chainA0000a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (267937542874 : Int) < 3289177777249 := by decide
  omega

theorem chainA0001_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0001
      < chainSum (fun i => (wgt N i : Int)) chainA0001a := by
  rw [chainA0001_sum N hN, chainA0001a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (847771527249 : Int) < 3449773480374 := by decide
  omega

theorem chainA0010_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010
      < chainSum (fun i => (wgt N i : Int)) chainA0010a := by
  rw [chainA0010_sum N hN, chainA0010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (902703167874 : Int) < 1826238324124 := by decide
  omega

theorem chainA0010_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010
      < chainSum (fun i => (wgt N i : Int)) chainA0010b := by
  rw [chainA0010_sum N hN, chainA0010b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (902703167874 : Int) < 3289177777249 := by decide
  omega

theorem chainA0010_min_3 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0010
      < chainSum (fun i => (wgt N i : Int)) chainA0010c := by
  rw [chainA0010_sum N hN, chainA0010c_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (902703167874 : Int) < 3504705120999 := by decide
  omega

theorem chainA0011_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0011
      < chainSum (fun i => (wgt N i : Int)) chainA0011a := by
  rw [chainA0011_sum N hN, chainA0011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (847771527249 : Int) < 1826238324124 := by decide
  omega

theorem chainA0100_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0100
      < chainSum (fun i => (wgt N i : Int)) chainA0100a := by
  rw [chainA0100_sum N hN, chainA0100a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1080681683499 : Int) < 2004216839749 := by decide
  omega

theorem chainA0100_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0100
      < chainSum (fun i => (wgt N i : Int)) chainA0100b := by
  rw [chainA0100_sum N hN, chainA0100b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (1080681683499 : Int) < 3682683636624 := by decide
  omega

theorem chainA0111_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0111
      < chainSum (fun i => (wgt N i : Int)) chainA0111a := by
  rw [chainA0111_sum N hN, chainA0111a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (68181683499 : Int) < 960515667874 := by decide
  omega

theorem chainA0111_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA0111
      < chainSum (fun i => (wgt N i : Int)) chainA0111b := by
  rw [chainA0111_sum N hN, chainA0111b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (68181683499 : Int) < 2638982464749 := by decide
  omega

theorem chainA1010_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1010
      < chainSum (fun i => (wgt N i : Int)) chainA1010a := by
  rw [chainA1010_sum N hN, chainA1010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (163875042874 : Int) < 3215632855374 := by decide
  omega

theorem chainA1011_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1011
      < chainSum (fun i => (wgt N i : Int)) chainA1011a := by
  rw [chainA1011_sum N hN, chainA1011a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (644832074124 : Int) < 1537166058499 := by decide
  omega

theorem chainA1011_min_2 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1011
      < chainSum (fun i => (wgt N i : Int)) chainA1011b := by
  rw [chainA1011_sum N hN, chainA1011b_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (644832074124 : Int) < 3215632855374 := by decide
  omega

theorem chainA1101_min_1 (N : Nat) (hN : 20 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA1101
      < chainSum (fun i => (wgt N i : Int)) chainA1101a := by
  rw [chainA1101_sum N hN, chainA1101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 18) : Nat) : Int) := pow5_pos (N - 18)
  have hC : (822810589749 : Int) < 2251033245999 := by decide
  omega

