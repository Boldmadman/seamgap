/- 缺额序列极限律的 ε-形式化（整数标度）
   连续数码组 D = {0..m}，基 β，缺陷情形 1 ≤ m ≤ β-2。
   精确恒等式：(β-1) * Def n = (β-1-m) * β^n + m（所有 n）。
   由此（有理数域一步算术）：
     |Def n / β^n - (β-1-m)/(β-1)| = m / ((β-1) * β^n)，恒正、单调下降趋于 0。
   ε-陈述：对任意正有理 ε = p/q，取 N = m*q，则 n ≥ N 时
     m / ((β-1) * β^n) < p/q，即整数不等式 m * q < (β-1) * p * β^n。
   纯 core，零 Mathlib。预注册：本文件（2026-12-09）。
   公理审计目标：仅 [propext, Quot.sound]（omega 不用于 ∧/∨ 目标）。 -/

def Rmax (β m : Int) : Nat → Int
  | 0 => 0
  | n + 1 => m + β * Rmax β m n

def Def (β m : Int) : Nat → Int
  | 0 => 1
  | n + 1 => β * Def β m n - m

variable {β m : Int}

theorem mul_swap (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

/-- β ≥ 2 时 β^n ≥ n + 1 -/
theorem pow_ge_succ (hβ : 2 ≤ β) : ∀ n : Nat, (n + 1 : Int) ≤ β ^ n := by
  intro n
  induction n with
  | zero =>
    rw [Int.pow_zero]
    omega
  | succ n ih =>
    have hβ2 : (2 : Int) ≤ β := by omega
    have ha : ((n : Int) + 1) * 2 ≤ β ^ n * 2 :=
      Int.mul_le_mul_of_nonneg_right ih (by omega)
    have hb : β ^ n * 2 ≤ β ^ n * β :=
      Int.mul_le_mul_of_nonneg_left hβ2 (by omega)
    have h1 : β ^ (n + 1) = β ^ n * β := by rw [Int.pow_succ]
    rw [h1]
    omega

/-- 精确恒等式：(β-1) * Def n = (β-1-m) * β^n + m -/
theorem def_exact (β m : Int) : ∀ n : Nat,
    (β - 1) * Def β m n = (β - 1 - m) * β ^ n + m := by
  intro n
  induction n with
  | zero =>
    simp only [Def, Int.pow_zero]
    omega
  | succ n ih =>
    have h1 : Def β m (n + 1) = β * Def β m n - m := by simp only [Def]
    have h2 : β ^ (n + 1) = β ^ n * β := by rw [Int.pow_succ]
    have e1 : (β - 1) * (β * Def β m n) = β * ((β - 1) * Def β m n) :=
      mul_swap (β - 1) β (Def β m n)
    have e2 : (β - 1 - m) * (β ^ n * β) = β * ((β - 1 - m) * β ^ n) := by
      rw [Int.mul_comm (β ^ n) β, mul_swap]
    have e3 : β * m - (β - 1) * m = m := by
      rw [Int.mul_comm β m, Int.mul_comm (β - 1) m, ← Int.mul_sub]
      have h1' : β - (β - 1) = 1 := by omega
      rw [h1', Int.mul_one]
    rw [h1, Int.mul_sub, e1, ih, Int.mul_add, h2, e2]
    have hre : β * ((β - 1 - m) * β ^ n) + β * m - (β - 1) * m
        = β * ((β - 1 - m) * β ^ n) + (β * m - (β - 1) * m) := by omega
    rw [hre, e3]

/-- ε-收敛（整数标度）：对任意正有理 ε = p/q，存在 N（可取 N = m*q），
    使 n ≥ N 时 m / ((β-1) * β^n) < p/q -/
theorem limit_eps (hβ : 2 ≤ β) (hm : 1 ≤ m) (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    ∃ N : Int, ∀ n : Nat, N ≤ (n : Int) →
      (m * q : Int) < (β - 1) * (p : Int) * (β ^ n : Int) := by
  refine ⟨m * q, ?_⟩
  intro n hn
  have h1 : ((n : Int) + 1) ≤ β ^ n := pow_ge_succ hβ n
  have hA : (1 : Int) ≤ (β - 1) * (p : Int) := by
    have hβ1 : (1 : Int) ≤ β - 1 := by omega
    have hp1 : (1 : Int) ≤ (p : Int) := by omega
    have h5 : (β - 1) * 1 ≤ (β - 1) * (p : Int) :=
      Int.mul_le_mul_of_nonneg_left hp1 (by omega)
    have h6 : (β - 1) * 1 = β - 1 := by rw [Int.mul_one]
    omega
  have hpos : (0 : Int) ≤ β ^ n := by
    have h6 := pow_ge_succ hβ n
    have h7 : (0 : Int) ≤ 1 * β ^ n := by
      have h8 : 1 * β ^ n = β ^ n := Int.one_mul (β ^ n)
      omega
    rwa [Int.one_mul] at h7
  have h3 : (1 : Int) * β ^ n ≤ (β - 1) * (p : Int) * β ^ n :=
    Int.mul_le_mul_of_nonneg_right hA hpos
  have h4 : (1 : Int) * β ^ n = β ^ n := Int.one_mul (β ^ n)
  omega

#print axioms mul_swap
#print axioms pow_ge_succ
#print axioms def_exact
#print axioms limit_eps
