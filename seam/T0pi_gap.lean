import Mathlib

/-!
# τ0π 缝隙公式线：乘法相对系统 {0, 1/s, s} 的缝隙度量公式（依赖 Mathlib）

论文推论 4.2 的形式化（定稿 v1 只在手写论证里给出，未入 Lean，本文件补齐）：

- 基 3、数码 d0 = 0, d1 = 1/s, d2 = s（s > 1，M = s = d2 − d0）；
- 第一层迭代区间（定义 2.2 修正版，右端点 d_i/3 + M/(3·2)）：
  I0 = [0, s/6]，I1 = [1/(3s), 1/(3s) + s/6]，I2 = [s/3, s/2]；
- `gap_total_formula`：总缝长 g(s) = |s² − 2| / (6s)——两缝互为相反数，
  同一时刻至多一缝为正，故总缝长 = |1/(3s) − s/6|；
- `gap_zero_iff`：无缝（总缝长为零）⟺ s² = 2；
- `seamless_iff_sqrt2`：s > 0 时 s² = 2 ⟺ s = √2；
- `seam_cond_iff`：相邻区间相交（论文定义 2.2 原条件）⟺ s² = 2。

依赖：Mathlib（实数层）。工具链与版本锁定见 AUDIT.md。
-/



noncomputable section

/-- **总缝长**：相邻区间左端超出前一区间右端的正部分之和。
I0 = [0, s/6]，I1 = [1/(3s), 1/(3s) + s/6]，I2 = [s/3, s/2]（定义 2.2 修正版）。 -/
def gapTotal (s : ℝ) : ℝ :=
  max 0 (1/(3*s) - s/6) + max 0 (s/3 - (1/(3*s) + s/6))

/-- 两缝互为相反数时，正部之和 = 绝对值。 -/
private theorem max_add_max_neg (a : ℝ) : max 0 a + max 0 (-a) = |a| := by
  rcases le_or_gt 0 a with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : -a ≤ 0), abs_of_nonneg h, add_zero]
  · rw [max_eq_left (by linarith : a ≤ 0), max_eq_right (by linarith : 0 ≤ -a),
      abs_of_neg h, zero_add]

/-- **缝隙度量公式（推论 4.2）**：总缝长 g(s) = |s² − 2| / (6s)。 -/
theorem gap_total_formula (s : ℝ) (hs : 1 < s) :
    gapTotal s = |s^2 - 2| / (6 * s) := by
  have hs0 : (0 : ℝ) < 6 * s := by linarith
  have hpair : s/3 - (1/(3*s) + s/6) = -(1/(3*s) - s/6) := by
    field_simp
    ring
  unfold gapTotal
  rw [hpair, max_add_max_neg]
  have hform : 1/(3*s) - s/6 = (2 - s^2)/(6*s) := by
    field_simp
    ring
  rw [hform, abs_div, ← neg_sub, abs_neg, abs_of_pos hs0]

/-- **无缝判据**：总缝长为零 ⟺ s² = 2。 -/
theorem gap_zero_iff (s : ℝ) (hs : 1 < s) : gapTotal s = 0 ↔ s^2 = 2 := by
  have hs0 : (0 : ℝ) < 6 * s := by linarith
  rw [gap_total_formula s hs, div_eq_zero_iff, abs_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · linarith
    · linarith
  · intro h
    exact Or.inl (by linarith)

/-- **s = √2 判据**：s > 0 时，s² = 2 ⟺ s = √2。 -/
theorem seamless_iff_sqrt2 (s : ℝ) (hs : 1 < s) :
    gapTotal s = 0 ↔ s = Real.sqrt 2 := by
  rw [gap_zero_iff s hs]
  constructor
  · intro h
    have h0 : 0 ≤ s := by linarith
    have h2 : Real.sqrt (s^2) = Real.sqrt 2 := by rw [h]
    rw [← h2, Real.sqrt_sq h0]
  · intro h
    rw [h, pow_two]
    exact Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- **相邻区间相交判据**（论文定义 2.2 原条件）⟺ s² = 2。 -/
theorem seam_cond_iff (s : ℝ) (hs : 1 < s) :
    (1/(3*s) ≤ s/6 ∧ s/3 ≤ 1/(3*s) + s/6) ↔ s^2 = 2 := by
  have hs0 : (0 : ℝ) < s := by linarith
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : (2:ℝ) ≤ s^2 := by
      have h := mul_le_mul_of_nonneg_right h1 (le_of_lt (by linarith : (0:ℝ) < 6*s))
      field_simp at h
      linarith
    have e2 : s^2 ≤ 2 := by
      have h := mul_le_mul_of_nonneg_right h2 (le_of_lt (by linarith : (0:ℝ) < 6*s))
      field_simp at h
      linarith
    exact le_antisymm e2 e1
  · intro h
    constructor
    · field_simp
      nlinarith [hs0, h]
    · field_simp
      nlinarith [hs0, h]

#print axioms gap_total_formula
#print axioms gap_zero_iff
#print axioms seamless_iff_sqrt2
#print axioms seam_cond_iff
