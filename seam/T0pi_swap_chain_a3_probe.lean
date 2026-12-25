/-
# 借位链 a=3 续链探针（交换链 a≤2 探针的 a=3 扩展）

第二十轮已证 a=2 八条链（十个 completion）闭式终止（T0pi_swap_chain_a2_probe.lean）；
a≥2 续链为低位对 (≤a) 上的交换，第二十一轮回执
（borrow_chain_a3_receipt.py）数值闭合 N=16..32。

本文件把 **a=3 的全部十六条链（22 个 completion）** 定形为精确整数恒等式：

- 十二条链 completion 唯一；四条链多 completion（A001×3、A010×2、
  B101×2、B110×3），min-δ 胜出者分别为 A001a / A010a / B101a / B110a；
- 全部 22 个 δ 常数 c 满足 0 < c < 5^16，故 δ = c·5^{N−16} ∈ (0, w_0)
  对一切 N ≥ 16 成立（单次整数比较）。

ε 向量 N 无关性：borrow_chain_a3_receipt.py 在 N = 16..32（步长 2）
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

/-! ### a=3 的 22 个 completion 链定义 -/

/-- A000 的链定义。 -/
def chainA000 : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A001a 的链定义。 -/
def chainA001a : List (Nat × Int) := [(0, 1), (1, 1), (2, -1), (4, 1), (5, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A001b 的链定义。 -/
def chainA001b : List (Nat × Int) := [(4, 1), (5, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A001c 的链定义。 -/
def chainA001c : List (Nat × Int) := [(0, 1), (2, -1), (3, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A010a 的链定义。 -/
def chainA010a : List (Nat × Int) := [(0, 1), (2, 1), (3, 1), (5, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A010b 的链定义。 -/
def chainA010b : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (4, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A011 的链定义。 -/
def chainA011 : List (Nat × Int) := [(1, 1), (4, -1), (6, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A100 的链定义。 -/
def chainA100 : List (Nat × Int) := [(0, 1), (1, -1), (2, 1), (3, -1), (4, 1), (5, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A101 的链定义。 -/
def chainA101 : List (Nat × Int) := [(1, 1), (3, -1), (4, 1), (5, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A110 的链定义。 -/
def chainA110 : List (Nat × Int) := [(0, 1), (3, 1), (5, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- A111 的链定义。 -/
def chainA111 : List (Nat × Int) := [(0, 1), (3, 1), (5, 1), (8, 1), (10, 1), (12, 1), (14, 1), (15, 1), (16, -1)]
/-- B000 的链定义。 -/
def chainB000 : List (Nat × Int) := [(3, -1), (5, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B001 的链定义。 -/
def chainB001 : List (Nat × Int) := [(3, -1), (5, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B010 的链定义。 -/
def chainB010 : List (Nat × Int) := [(0, 1), (1, -1), (3, 1), (4, -1), (5, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B011 的链定义。 -/
def chainB011 : List (Nat × Int) := [(1, 1), (2, -1), (3, 1), (4, -1), (5, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B100 的链定义。 -/
def chainB100 : List (Nat × Int) := [(0, 1), (1, -1), (4, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B101a 的链定义。 -/
def chainB101a : List (Nat × Int) := [(1, 1), (2, -1), (4, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B101b 的链定义。 -/
def chainB101b : List (Nat × Int) := [(2, -1), (3, -1), (5, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B110a 的链定义。 -/
def chainB110a : List (Nat × Int) := [(2, 1), (3, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B110b 的链定义。 -/
def chainB110b : List (Nat × Int) := [(0, 1), (4, -1), (5, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B110c 的链定义。 -/
def chainB110c : List (Nat × Int) := [(1, -1), (2, 1), (4, -1), (5, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]
/-- B111 的链定义。 -/
def chainB111 : List (Nat × Int) := [(0, 1), (4, -1), (5, 1), (6, -1), (8, -1), (10, -1), (12, -1), (14, -1), (15, -1), (16, 1)]

/-! ### 22 条链和：精确整数恒等式 δ = c·5^{N−16} -/
theorem chainA000_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA000
      = (78283155429 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA000]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA001a_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA001a
      = (11144483554 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA001a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e1, e2, e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA001b_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA001b
      = (78283155429 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA001b]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA001c_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA001c
      = (128039014804 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA001c]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e2, e3, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA010a_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA010a
      = (13341749179 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA010a]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e2, e3, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA010b_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA010b
      = (130236280429 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA010b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e1, e2, e4, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA011_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA011
      = (32580030429 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA011]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e1, e4, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA100_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA100
      = (137355421054 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA100]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e1, e2, e3, e4, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA101_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA101
      = (39699171054 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA101]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e1, e3, e4, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA110_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA110
      = (95607374179 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA110]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e3, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainA111_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA111
      = (95607374179 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainA111]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e3, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB000_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB000
      = (56980516446 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB000]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e3, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB001_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB001
      = (56980516446 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB001]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e3, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB010_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB010
      = (112888719571 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB010]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e1, e3, e4, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB011_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB011
      = (15232469571 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB011]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e1, e2, e3, e4, e5, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB100_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB100
      = (120007860196 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB100]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e1, e4, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB101a_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB101a
      = (22351610196 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB101a]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e1, e2, e4, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB101b_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB101b
      = (139246141446 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB101b]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e2, e3, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB110a_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB110a
      = (24548875821 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB110a]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e3 : (wgt N 3 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 889892578125 := by
    rw [wgt_low N 3 16 (by omega) (by omega),
      show (9 ^ 3 * 5 ^ (16 - 3) : Int) = 889892578125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e2, e3, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB110b_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB110b
      = (74304735196 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB110b]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB110c_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB110c
      = (141443407071 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB110c]
  have e1 : (wgt N 1 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 274658203125 := by
    rw [wgt_low N 1 16 (by omega) (by omega),
      show (9 ^ 1 * 5 ^ (16 - 1) : Int) = 274658203125 from by decide]
  have e2 : (wgt N 2 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 494384765625 := by
    rw [wgt_low N 2 16 (by omega) (by omega),
      show (9 ^ 2 * 5 ^ (16 - 2) : Int) = 494384765625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e1, e2, e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega
theorem chainB111_sum (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB111
      = (74304735196 : Int) * ((5 ^ (N - 16) : Nat) : Int) := by
  simp only [chainSum, chainB111]
  have e0 : (wgt N 0 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [wgt_low N 0 16 (by omega) (by omega),
      show (9 ^ 0 * 5 ^ (16 - 0) : Int) = 152587890625 from by decide]
  have e4 : (wgt N 4 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1601806640625 := by
    rw [wgt_low N 4 16 (by omega) (by omega),
      show (9 ^ 4 * 5 ^ (16 - 4) : Int) = 1601806640625 from by decide]
  have e5 : (wgt N 5 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 2883251953125 := by
    rw [wgt_low N 5 16 (by omega) (by omega),
      show (9 ^ 5 * 5 ^ (16 - 5) : Int) = 2883251953125 from by decide]
  have e6 : (wgt N 6 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 5189853515625 := by
    rw [wgt_low N 6 16 (by omega) (by omega),
      show (9 ^ 6 * 5 ^ (16 - 6) : Int) = 5189853515625 from by decide]
  have e8 : (wgt N 8 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 16815125390625 := by
    rw [wgt_low N 8 16 (by omega) (by omega),
      show (9 ^ 8 * 5 ^ (16 - 8) : Int) = 16815125390625 from by decide]
  have e10 : (wgt N 10 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 54481006265625 := by
    rw [wgt_low N 10 16 (by omega) (by omega),
      show (9 ^ 10 * 5 ^ (16 - 10) : Int) = 54481006265625 from by decide]
  have e12 : (wgt N 12 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 176518460300625 := by
    rw [wgt_low N 12 16 (by omega) (by omega),
      show (9 ^ 12 * 5 ^ (16 - 12) : Int) = 176518460300625 from by decide]
  have e14 : (wgt N 14 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 571919811374025 := by
    rw [wgt_low N 14 16 (by omega) (by omega),
      show (9 ^ 14 * 5 ^ (16 - 14) : Int) = 571919811374025 from by decide]
  have e15 : (wgt N 15 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1029455660473245 := by
    rw [wgt_low N 15 16 (by omega) (by omega),
      show (9 ^ 15 * 5 ^ (16 - 15) : Int) = 1029455660473245 from by decide]
  have e16 : (wgt N 16 : Int) = ((5 ^ (N - 16) : Nat) : Int) * 1853020188851841 := by
    rw [wgt_low N 16 16 (by omega) (by omega),
      show (9 ^ 16 * 5 ^ (16 - 16) : Int) = 1853020188851841 from by decide]
  rw [e0, e4, e5, e6, e8, e10, e12, e14, e15, e16]
  omega

/-! ### 界：0 < δ < w_0（单次整数比较） -/
theorem chainA000_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA000 ∧
    chainSum (fun i => (wgt N i : Int)) chainA000 < ((5 ^ N : Nat) : Int) := by
  rw [chainA000_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (78283155429 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA001a_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA001a ∧
    chainSum (fun i => (wgt N i : Int)) chainA001a < ((5 ^ N : Nat) : Int) := by
  rw [chainA001a_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (11144483554 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA001b_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA001b ∧
    chainSum (fun i => (wgt N i : Int)) chainA001b < ((5 ^ N : Nat) : Int) := by
  rw [chainA001b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (78283155429 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA001c_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA001c ∧
    chainSum (fun i => (wgt N i : Int)) chainA001c < ((5 ^ N : Nat) : Int) := by
  rw [chainA001c_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (128039014804 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA010a_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA010a ∧
    chainSum (fun i => (wgt N i : Int)) chainA010a < ((5 ^ N : Nat) : Int) := by
  rw [chainA010a_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (13341749179 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA010b_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA010b ∧
    chainSum (fun i => (wgt N i : Int)) chainA010b < ((5 ^ N : Nat) : Int) := by
  rw [chainA010b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (130236280429 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA011_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA011 ∧
    chainSum (fun i => (wgt N i : Int)) chainA011 < ((5 ^ N : Nat) : Int) := by
  rw [chainA011_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (32580030429 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA100_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA100 ∧
    chainSum (fun i => (wgt N i : Int)) chainA100 < ((5 ^ N : Nat) : Int) := by
  rw [chainA100_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (137355421054 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA101_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA101 ∧
    chainSum (fun i => (wgt N i : Int)) chainA101 < ((5 ^ N : Nat) : Int) := by
  rw [chainA101_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (39699171054 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA110_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA110 ∧
    chainSum (fun i => (wgt N i : Int)) chainA110 < ((5 ^ N : Nat) : Int) := by
  rw [chainA110_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (95607374179 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainA111_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainA111 ∧
    chainSum (fun i => (wgt N i : Int)) chainA111 < ((5 ^ N : Nat) : Int) := by
  rw [chainA111_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (95607374179 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB000_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB000 ∧
    chainSum (fun i => (wgt N i : Int)) chainB000 < ((5 ^ N : Nat) : Int) := by
  rw [chainB000_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (56980516446 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB001_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB001 ∧
    chainSum (fun i => (wgt N i : Int)) chainB001 < ((5 ^ N : Nat) : Int) := by
  rw [chainB001_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (56980516446 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB010_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB010 ∧
    chainSum (fun i => (wgt N i : Int)) chainB010 < ((5 ^ N : Nat) : Int) := by
  rw [chainB010_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (112888719571 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB011_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB011 ∧
    chainSum (fun i => (wgt N i : Int)) chainB011 < ((5 ^ N : Nat) : Int) := by
  rw [chainB011_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (15232469571 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB100_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB100 ∧
    chainSum (fun i => (wgt N i : Int)) chainB100 < ((5 ^ N : Nat) : Int) := by
  rw [chainB100_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (120007860196 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB101a_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB101a ∧
    chainSum (fun i => (wgt N i : Int)) chainB101a < ((5 ^ N : Nat) : Int) := by
  rw [chainB101a_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (22351610196 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB101b_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB101b ∧
    chainSum (fun i => (wgt N i : Int)) chainB101b < ((5 ^ N : Nat) : Int) := by
  rw [chainB101b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (139246141446 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB110a_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB110a ∧
    chainSum (fun i => (wgt N i : Int)) chainB110a < ((5 ^ N : Nat) : Int) := by
  rw [chainB110a_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (24548875821 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB110b_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB110b ∧
    chainSum (fun i => (wgt N i : Int)) chainB110b < ((5 ^ N : Nat) : Int) := by
  rw [chainB110b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (74304735196 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB110c_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB110c ∧
    chainSum (fun i => (wgt N i : Int)) chainB110c < ((5 ^ N : Nat) : Int) := by
  rw [chainB110c_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (141443407071 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩
theorem chainB111_bound (N : Nat) (hN : 18 ≤ N) :
    0 < chainSum (fun i => (wgt N i : Int)) chainB111 ∧
    chainSum (fun i => (wgt N i : Int)) chainB111 < ((5 ^ N : Nat) : Int) := by
  rw [chainB111_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hsplit : ((5 ^ N : Nat) : Int) = ((5 ^ (N - 16) : Nat) : Int) * 152587890625 := by
    rw [pow5_split N 16 (by omega),
      show ((5 ^ 16 : Nat) : Int) = 152587890625 from by decide]
  rw [hsplit]
  have hC : (74304735196 : Int) < 152587890625 := by decide
  exact ⟨by omega, by omega⟩


/-! ### min-δ 裁决（V3 在 a=3 多 completion 链的实例） -/

theorem chainA001a_min_1 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA001a
      < chainSum (fun i => (wgt N i : Int)) chainA001b := by
  rw [chainA001a_sum N hN, chainA001b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (11144483554 : Int) < 78283155429 := by decide
  omega

theorem chainA001a_min_2 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA001a
      < chainSum (fun i => (wgt N i : Int)) chainA001c := by
  rw [chainA001a_sum N hN, chainA001c_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (11144483554 : Int) < 128039014804 := by decide
  omega

theorem chainA010a_min_1 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainA010a
      < chainSum (fun i => (wgt N i : Int)) chainA010b := by
  rw [chainA010a_sum N hN, chainA010b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (13341749179 : Int) < 130236280429 := by decide
  omega

theorem chainB101a_min_1 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB101a
      < chainSum (fun i => (wgt N i : Int)) chainB101b := by
  rw [chainB101a_sum N hN, chainB101b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (22351610196 : Int) < 139246141446 := by decide
  omega

theorem chainB110a_min_1 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB110a
      < chainSum (fun i => (wgt N i : Int)) chainB110b := by
  rw [chainB110a_sum N hN, chainB110b_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (24548875821 : Int) < 74304735196 := by decide
  omega

theorem chainB110a_min_2 (N : Nat) (hN : 18 ≤ N) :
    chainSum (fun i => (wgt N i : Int)) chainB110a
      < chainSum (fun i => (wgt N i : Int)) chainB110c := by
  rw [chainB110a_sum N hN, chainB110c_sum N hN]
  have hP : 0 < ((5 ^ (N - 16) : Nat) : Int) := pow5_pos (N - 16)
  have hC : (24548875821 : Int) < 141443407071 := by decide
  omega

