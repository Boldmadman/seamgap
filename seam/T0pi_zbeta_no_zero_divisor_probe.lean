/-!
# 探针十九：ℤ[β] 无零因子——mod-2 归约 𝔽₈ + 无穷下降（R2 第 1 项）

约束：严禁 import Mathlib，只用纯 Lean 4 核心库。β 为 f = x³ − x² − 1 的实根，
β³ = β² + 1，ℤ[β] 以三元组 (a,b,c) = a + bβ + cβ² 表示，乘法沿用
T0pi_pure_core_algebra_probe.lean 的 cmul。

## 证明路线（mod-2 归约 + 无穷下降）

1. **𝔽₈ 无零因子**（table64，64 例穷举）：f mod 2 = x³ + x² + 1 在 𝔽₂ 无根
   （f(0) = f(1) = 1），三次无根即不可约，故 𝔽₂[β]/(f) 是域——
   乘法表上即：两个非零 mod-2 三元组的乘积 mod 2 仍非零。
2. **半步引理**（halve_step）：若 cmul x y = 0，对三分量取 mod 2
   （系数全为整数，(uv) mod 2 只依赖 u,v 的 mod 2 值），由 table64 得
   x 三分量全偶或 y 三分量全偶。
3. **无穷下降**（main_descent）：偶侧除以 2（分量级 Int.ediv_mul_add_emod），
   乘积仍为零（2 从每个乘积分量中提出）；对测度 cmeas x = |a|+|b|+|c| 归纳——
   非零偶元的测度严格减半。零测度基例直接收敛。
4. **主定理**（no_zero_divisors）：cmul x y = 0 → x = 0 ∨ y = 0；
   推论：非零元左消去律（mul_left_cancel）。

## 附带

- cnorm 范数（乘法矩阵行列式，与 Python 侧 zbeta_verify.py 同式）的
  mod-2 各向异性（norm_aniso，8 例穷举）：N ≡ 0 (mod 2) ⟺ 三分量全偶。
- 范数乘法性（3×3 行列式乘性）与表示唯一性仍为研究级，不在本探针。

公理面：纯 core，目标 [propext, Quot.sound]，零 Classical.choice。
-/

/-! ### 一、cubic ℤ[β] 三元组算术 -/

abbrev CTriple := Int × Int × Int

/-- 乘法按 β³ = β²+1、β⁴ = 1+β+β² 规约（与 T0pi_pure_core_algebra_probe 同式）。 -/
def cmul (x y : CTriple) : CTriple :=
  (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2,
   x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
     + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2)

/-- 减法。 -/
def csub (x y : CTriple) : CTriple := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)

def C0 : CTriple := (0, 0, 0)

/-- 标量乘。 -/
def cscale (s : Int) (x : CTriple) : CTriple := (s * x.1, s * x.2.1, s * x.2.2)

/-- 下降测度：三分量绝对值之和。 -/
def cmeas (x : CTriple) : Nat := x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs

/-- 范数 N(a,b,c) = det（乘法矩阵），与 Python 侧 zbeta_verify.py 同式。 -/
def cnorm (a b c : Int) : Int :=
  a^3 + a^2 * b + a^2 * c + b^3 + c^3 - 3 * a * b * c - 2 * a * c^2 + b^2 * c

theorem int_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  calc a * (b * c) = (a * b) * c := (Int.mul_assoc a b c).symm
    _ = (b * a) * c := by rw [Int.mul_comm a b]
    _ = b * (a * c) := Int.mul_assoc b a c

theorem int_add_left_comm (a b c : Int) : a + (b + c) = b + (a + c) := by
  calc a + (b + c) = (a + b) + c := (Int.add_assoc a b c).symm
    _ = (b + a) + c := by rw [Int.add_comm a b]
    _ = b + (a + c) := Int.add_assoc b a c

/-- cmul 交换律（degree-2 AC，沿用探针八战果）。 -/
theorem cmul_comm (x y : CTriple) : cmul x y = cmul y x := by
  simp [cmul, Prod.mk.injEq, Int.mul_comm, int_mul_left_comm,
    Int.add_comm, Int.add_assoc, int_add_left_comm]

/-! ### 二、mod-2 乘法表：𝔽₈ 无零因子（64 例穷举） -/

/-- f mod 2 = x³+x²+1 在 𝔽₂ 无根故不可约，𝔽₂[β]/(f) 是域：
两个非零 mod-2 三元组的乘积 mod 2 仍非零。 -/
theorem table64 (a' b' c' p' q' r' : Int)
    (ha : a' = 0 ∨ a' = 1) (hb : b' = 0 ∨ b' = 1) (hc : c' = 0 ∨ c' = 1)
    (hp : p' = 0 ∨ p' = 1) (hq : q' = 0 ∨ q' = 1) (hr : r' = 0 ∨ r' = 1)
    (h1 : (a' * p' + b' * r' + c' * q' + c' * r') % 2 = 0)
    (h2 : (a' * q' + b' * p' + c' * r') % 2 = 0)
    (h3 : (a' * r' + b' * q' + c' * p' + b' * r' + c' * q' + c' * r') % 2 = 0) :
    (a' = 0 ∧ b' = 0 ∧ c' = 0) ∨ (p' = 0 ∧ q' = 0 ∧ r' = 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp_all

/-! ### 三、cmul 分量的 mod-2 归约 -/

theorem mul_mod2 (a p : Int) : (a * p) % 2 = (a % 2 * (p % 2)) % 2 :=
  Int.mul_emod a p 2

/-- 三因子 monomial 的 mod-2 同余（项法链，omega 不胜任三因子）。 -/
theorem mul3_mod2 (x y z : Int) : ((x*y)*z) % 2 = (((x%2)*(y%2))*(z%2)) % 2 := by
  have h1 := Int.mul_emod (x*y) z 2
  have h2 := mul_mod2 x y
  have h3 := Int.mul_emod ((x%2)*(y%2)) (z%2) 2
  have n1 : (z%2)%2 = z%2 := by omega
  rw [h1, h2, h3, n1]

theorem comp1_mod2 (a b c p q r : Int) :
    (a * p + b * r + c * q + c * r) % 2 =
      ((a % 2) * (p % 2) + (b % 2) * (r % 2) + (c % 2) * (q % 2)
        + (c % 2) * (r % 2)) % 2 := by
  have h1 := Int.mul_emod a p 2
  have h2 := Int.mul_emod b r 2
  have h3 := Int.mul_emod c q 2
  have h4 := Int.mul_emod c r 2
  omega

theorem comp2_mod2 (a b c p q r : Int) :
    (a * q + b * p + c * r) % 2 =
      ((a % 2) * (q % 2) + (b % 2) * (p % 2) + (c % 2) * (r % 2)) % 2 := by
  have h1 := Int.mul_emod a q 2
  have h2 := Int.mul_emod b p 2
  have h3 := Int.mul_emod c r 2
  omega

theorem comp3_mod2 (a b c p q r : Int) :
    (a * r + b * q + c * p + b * r + c * q + c * r) % 2 =
      ((a % 2) * (r % 2) + (b % 2) * (q % 2) + (c % 2) * (p % 2)
        + (b % 2) * (r % 2) + (c % 2) * (q % 2) + (c % 2) * (r % 2)) % 2 := by
  have h1 := Int.mul_emod a r 2
  have h2 := Int.mul_emod b q 2
  have h3 := Int.mul_emod c p 2
  have h4 := Int.mul_emod b r 2
  have h5 := Int.mul_emod c q 2
  have h6 := Int.mul_emod c r 2
  omega

/-! ### 四、半步引理：cmul x y = 0 → x 全偶 ∨ y 全偶 -/

theorem halve_step (x y : CTriple) (h : cmul x y = C0) :
    (x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2 % 2 = 0) ∨
    (y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0) := by
  have h1 : (cmul x y).1 = 0 := by rw [h]; rfl
  have h2 : (cmul x y).2.1 = 0 := by rw [h]; rfl
  have h3 : (cmul x y).2.2 = 0 := by rw [h]; rfl
  simp only [cmul] at h1 h2 h3
  have m1 : (x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2) % 2 = 0 := by
    rw [h1]; decide
  have m2 : (x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2) % 2 = 0 := by
    rw [h2]; decide
  have m3 : (x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
      + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2) % 2 = 0 := by
    rw [h3]; decide
  rw [comp1_mod2] at m1
  rw [comp2_mod2] at m2
  rw [comp3_mod2] at m3
  exact table64 (x.1 % 2) (x.2.1 % 2) (x.2.2 % 2) (y.1 % 2) (y.2.1 % 2) (y.2.2 % 2)
    (Int.emod_two_eq x.1) (Int.emod_two_eq x.2.1) (Int.emod_two_eq x.2.2)
    (Int.emod_two_eq y.1) (Int.emod_two_eq y.2.1) (Int.emod_two_eq y.2.2) m1 m2 m3

/-! ### 五、偶侧除二：乘积零保持 -/

/-- 偶因子提出：a 偶时 a * b = 2 * ((a/2) * b)。 -/
theorem half_mul_left (a b : Int)
    (e : a = 2 * (a / 2)) : a * b = 2 * ((a / 2) * b) :=
  (congrArg (fun t => t * b) e).trans (Int.mul_assoc 2 (a / 2) b)

theorem halve_l (x y : CTriple) (h : cmul x y = C0)
    (he : x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2 % 2 = 0) :
    ∃ x₁ : CTriple, x = cscale 2 x₁ ∧ cmul x₁ y = C0 := by
  have e1 : x.1 = 2 * (x.1 / 2) := by
    have := Int.ediv_mul_add_emod x.1 2; omega
  have e2 : x.2.1 = 2 * (x.2.1 / 2) := by
    have := Int.ediv_mul_add_emod x.2.1 2; omega
  have e3 : x.2.2 = 2 * (x.2.2 / 2) := by
    have := Int.ediv_mul_add_emod x.2.2 2; omega
  refine ⟨(x.1 / 2, x.2.1 / 2, x.2.2 / 2), ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show x.1 = 2 * (x.1 / 2); exact e1
    · show x.2.1 = 2 * (x.2.1 / 2); exact e2
    · show x.2.2 = 2 * (x.2.2 / 2); exact e3
  · have h1 : (cmul x y).1 = 0 := by rw [h]; rfl
    have h2 : (cmul x y).2.1 = 0 := by rw [h]; rfl
    have h3 : (cmul x y).2.2 = 0 := by rw [h]; rfl
    simp only [cmul] at h1 h2 h3
    have q1 := half_mul_left x.1 y.1 e1
    have q2 := half_mul_left x.2.1 y.2.2 e2
    have q3 := half_mul_left x.2.2 y.2.1 e3
    have q4 := half_mul_left x.2.2 y.2.2 e3
    have q5 := half_mul_left x.1 y.2.1 e1
    have q6 := half_mul_left x.2.1 y.1 e2
    have q7 := half_mul_left x.1 y.2.2 e1
    have q8 := half_mul_left x.2.1 y.2.1 e2
    have q9 := half_mul_left x.2.2 y.1 e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (x.1 / 2) * y.1 + (x.2.1 / 2) * y.2.2 + (x.2.2 / 2) * y.2.1
        + (x.2.2 / 2) * y.2.2 = 0
      omega
    · show (x.1 / 2) * y.2.1 + (x.2.1 / 2) * y.1 + (x.2.2 / 2) * y.2.2 = 0
      omega
    · show (x.1 / 2) * y.2.2 + (x.2.1 / 2) * y.2.1 + (x.2.2 / 2) * y.1
        + (x.2.1 / 2) * y.2.2 + (x.2.2 / 2) * y.2.1 + (x.2.2 / 2) * y.2.2 = 0
      omega

/-- 对称侧：y 全偶时除二保持乘积零（经交换律归约到 halve_l）。 -/
theorem halve_r (x y : CTriple) (h : cmul x y = C0)
    (he : y.1 % 2 = 0 ∧ y.2.1 % 2 = 0 ∧ y.2.2 % 2 = 0) :
    ∃ y₁ : CTriple, y = cscale 2 y₁ ∧ cmul x y₁ = C0 := by
  obtain ⟨y₁, hy, hp⟩ := halve_l y x (by rw [cmul_comm y x]; exact h) he
  refine ⟨y₁, hy, ?_⟩
  rw [cmul_comm]
  exact hp

/-! ### 六、测度引理 -/

theorem cmeas_scale2 (x₁ : CTriple) : cmeas (cscale 2 x₁) = 2 * cmeas x₁ := by
  show (2 * x₁.1).natAbs + (2 * x₁.2.1).natAbs + (2 * x₁.2.2).natAbs
    = 2 * (x₁.1.natAbs + x₁.2.1.natAbs + x₁.2.2.natAbs)
  have h2 : Int.natAbs (2 : Int) = 2 := rfl
  simp only [Int.natAbs_mul, h2]
  omega

theorem cmeas_eq_zero (x : CTriple) (h : cmeas x = 0) : x = C0 := by
  simp only [cmeas] at h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x.1 = 0; omega
  · show x.2.1 = 0; omega
  · show x.2.2 = 0; omega

theorem cmeas_pos (x : CTriple) (h : x ≠ C0) : 1 ≤ cmeas x := by
  have hn : cmeas x = 0 ∨ 1 ≤ cmeas x := by omega
  rcases hn with hz | hp
  · exact absurd (cmeas_eq_zero x hz) h
  · exact hp

theorem cmeas_lt (x x₁ : CTriple) (hx : x = cscale 2 x₁) (hne : x ≠ C0) :
    cmeas x₁ < cmeas x := by
  have hx1 : x₁ ≠ C0 := by
    intro hz
    exact hne (by rw [hx, hz]; rfl)
  have hp := cmeas_pos x₁ hx1
  rw [hx, cmeas_scale2]
  omega

/-! ### 七、无穷下降主归纳与主定理 -/

theorem main_descent :
    ∀ (N : Nat) (x y : CTriple), cmul x y = C0 → cmeas x + cmeas y ≤ N → x = C0 ∨ y = C0 := by
  intro N
  induction N with
  | zero =>
    intro x y _ hN
    left
    have hx : cmeas x = 0 := by
      simp only [cmeas] at hN ⊢
      omega
    exact cmeas_eq_zero x hx
  | succ n ih =>
    intro x y h hN
    rcases halve_step x y h with he | he
    · obtain ⟨x₁, hx, hp⟩ := halve_l x y h he
      by_cases hxE : x = C0
      · exact Or.inl hxE
      · rcases ih x₁ y hp (by
          have hlt := cmeas_lt x x₁ hx hxE
          omega) with h0 | h0
        · left
          rw [hx, h0]
          rfl
        · right
          exact h0
    · obtain ⟨y₁, hy, hp⟩ := halve_r x y h he
      by_cases hyE : y = C0
      · exact Or.inr hyE
      · rcases ih x y₁ hp (by
          have hlt := cmeas_lt y y₁ hy hyE
          omega) with h0 | h0
        · left
          exact h0
        · right
          rw [hy, h0]
          rfl

/-- **主定理：ℤ[β] 无零因子。** β³ = β²+1，cmul x y = 0 → x = 0 ∨ y = 0。 -/
theorem no_zero_divisors (x y : CTriple) (h : cmul x y = C0) : x = C0 ∨ y = C0 :=
  main_descent (cmeas x + cmeas y) x y h (by omega)

/-- 推论：左消去律（非零元可左消）。 -/
theorem mul_left_cancel (x y z : CTriple) (hx : x ≠ C0) (h : cmul x y = cmul x z) :
    y = z := by
  have h1 : (cmul x y).1 = (cmul x z).1 := by rw [h]
  have h2 : (cmul x y).2.1 = (cmul x z).2.1 := by rw [h]
  have h3 : (cmul x y).2.2 = (cmul x z).2.2 := by rw [h]
  have hd : cmul x (csub y z) = C0 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show x.1 * (y.1 - z.1) + x.2.1 * (y.2.2 - z.2.2)
        + x.2.2 * (y.2.1 - z.2.1) + x.2.2 * (y.2.2 - z.2.2) = 0
      have h1' : x.1 * y.1 + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2
          = x.1 * z.1 + x.2.1 * z.2.2 + x.2.2 * z.2.1 + x.2.2 * z.2.2 := by
        simpa only [cmul] using h1
      simp only [Int.mul_sub] at h1' ⊢
      omega
    · show x.1 * (y.2.1 - z.2.1) + x.2.1 * (y.1 - z.1)
        + x.2.2 * (y.2.2 - z.2.2) = 0
      have h2' : x.1 * y.2.1 + x.2.1 * y.1 + x.2.2 * y.2.2
          = x.1 * z.2.1 + x.2.1 * z.1 + x.2.2 * z.2.2 := by
        simpa only [cmul] using h2
      simp only [Int.mul_sub] at h2' ⊢
      omega
    · show x.1 * (y.2.2 - z.2.2) + x.2.1 * (y.2.1 - z.2.1) + x.2.2 * (y.1 - z.1)
        + x.2.1 * (y.2.2 - z.2.2) + x.2.2 * (y.2.1 - z.2.1)
        + x.2.2 * (y.2.2 - z.2.2) = 0
      have h3' : x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1
            + x.2.1 * y.2.2 + x.2.2 * y.2.1 + x.2.2 * y.2.2
          = x.1 * z.2.2 + x.2.1 * z.2.1 + x.2.2 * z.1
            + x.2.1 * z.2.2 + x.2.2 * z.2.1 + x.2.2 * z.2.2 := by
        simpa only [cmul] using h3
      simp only [Int.mul_sub] at h3' ⊢
      omega
  rcases no_zero_divisors x (csub y z) hd with h0 | h0
  · exact absurd h0 hx
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · have hf : y.1 - z.1 = 0 := by
        simpa only [csub, C0] using congrArg Prod.fst h0
      omega
    · have hf : y.2.1 - z.2.1 = 0 := by
        simpa only [csub, C0] using congrArg (fun t => t.2.1) h0
      omega
    · have hf : y.2.2 - z.2.2 = 0 := by
        simpa only [csub, C0] using congrArg (fun t => t.2.2) h0
      omega

/-! ### 八、附带：范数的 mod-2 各向异性（8 例穷举） -/

/-- 范数型的 mod-2 同项归约：cnorm 只依赖三分量的奇偶。 -/
theorem cnorm_congr_mod2 (a b c : Int) :
    cnorm a b c % 2 = cnorm (a % 2) (b % 2) (c % 2) % 2 := by
  simp only [cnorm, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have q1 := mul3_mod2 a a a
  have q2 := mul3_mod2 a a b
  have q3 := mul3_mod2 a a c
  have q4 := mul3_mod2 b b b
  have q5 := mul3_mod2 c c c
  have q6 := mul3_mod2 b b c
  have r1 : (3*a)%2 = (3*(a%2))%2 := by omega
  have t1 := mul3_mod2 (3*a) b c
  have t2 := congrArg (fun t => ((t*(b%2))*(c%2))%2) r1
  have t3' : (((3*(a%2))*(b%2))*(c%2))%2 = (((3*(a%2))%2*(b%2))*(c%2))%2 := by
    have h3 := mul3_mod2 (3*(a%2)) (b%2) (c%2)
    have n1 : (b%2)%2 = b%2 := by omega
    have n2 : (c%2)%2 = c%2 := by omega
    rw [h3, n1, n2]
  have t7 : ((3*a)*b*c)%2 = ((3*(a%2))*(b%2)*(c%2))%2 := t1.trans (t2.trans t3'.symm)
  have e7 : ((2*a)*(c*c))%2 = 0 := by
    have h := Int.mul_emod (2*a) (c*c) 2
    have h2 : (2*a)%2 = 0 := by omega
    rw [h, h2]
    omega
  have e7' : ((2*(a%2))*((c%2)*(c%2)))%2 = 0 := by
    have h := Int.mul_emod (2*(a%2)) ((c%2)*(c%2)) 2
    have h2 : (2*(a%2))%2 = 0 := by omega
    rw [h, h2]
    omega
  omega

/-- 𝔽₂ 上范数型 8 例穷举：奇偶表中仅 (0,0,0) 使 N ≡ 0 (mod 2)。 -/
theorem cnorm_parity_table (i j k : Int)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (hk : k = 0 ∨ k = 1)
    (h : cnorm i j k % 2 = 0) : i = 0 ∧ j = 0 ∧ k = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [cnorm, Int.pow_succ, Int.pow_zero, Int.mul_one, Int.mul_zero] at h <;>
    omega

/-- N(a,b,c) ≡ 0 (mod 2) ⟺ a,b,c 全偶（𝔽₂ 上范数型各向异性）。 -/
theorem norm_aniso (a b c : Int) (h : cnorm a b c % 2 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 :=
  cnorm_parity_table (a % 2) (b % 2) (c % 2)
    (Int.emod_two_eq a) (Int.emod_two_eq b) (Int.emod_two_eq c)
    (by rw [← cnorm_congr_mod2]; exact h)

/-! ### 审计 -/

#print axioms no_zero_divisors
#print axioms halve_step
#print axioms table64
#print axioms norm_aniso
#print axioms mul_left_cancel
