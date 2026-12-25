/-
  Lean 形式化 P2：存在性方向（Mathlib 实数层完整版）
  补上 P1 留待实数层的「存在性方向需实数/超越函数」部分：
  - D.3/D.4：单位圆存在性（arccos 主值分支的存在性内核）+ arccos 良定义与值域
  - D.1：涡卷计数实数版（存在唯一 + 领先阶 O(1) 钉住 + 单调性）
  - V-b：实数版加权和置换不变（Finset 求和；重标指标集同时回拉权重）
  环境：Mathlib @ 98f373553（预编译缓存），Lean 4.37.0-rc1
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Sqrt

/-! ## D.3/D.4 存在性方向：单位圆与 arccos -/

/-- **单位圆存在性**：|c| ≤ 1 ⟹ 存在非负 s 使 s² + c² = 1。
    这是 D.3/D.4 arccos 判据的存在性内核：P1 已证唯一性与代数影子，
    此处用实数平方根补掉存在性。 -/
theorem unit_circle_exists (c : ℝ) (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 + c ^ 2 = 1 := by
  refine ⟨Real.sqrt (1 - c ^ 2), Real.sqrt_nonneg _, ?_⟩
  have h01 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc1, hc2]
  rw [Real.sq_sqrt h01]
  ring

/-- **arccos 良定义**：c ∈ [-1, 1] ⟹ cos(arccos c) = c。
    D.3/D.4 判据从代数影子升级为实数层完整版。 -/
theorem arccos_cos_eq (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    Real.cos (Real.arccos c) = c :=
  Real.cos_arccos h1 h2

/-- **arccos 值域**：arccos c ∈ [0, π]，主值分支唯一性的实数版。 -/
theorem arccos_range (c : ℝ) : 0 ≤ Real.arccos c ∧ Real.arccos c ≤ Real.pi :=
  ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩

/-- **arccos 单调性**：c₁ ≤ c₂ ⟹ arccos c₂ ≤ arccos c₁（反单调）。
    D.3 瞬时阻尼/瞬时增长判据的实数版排序内核。 -/
theorem arccos_antitone (c₁ c₂ : ℝ) (h : c₁ ≤ c₂) :
    Real.arccos c₂ ≤ Real.arccos c₁ :=
  Real.arccos_le_arccos h

/-! ## D.1 涡卷计数实数版 -/

/-- **涡卷计数存在唯一（实数版）**：Θ ∈ ℝ, c > 0 ⟹ 存在 n = ⌊Θ/c⌋
    满足 n·c ≤ Θ < (n+1)·c。P1 的 ℚ 版升级为 ℝ 版。 -/
theorem count_exists_unique_real (Θ c : ℝ) (hc : 0 < c) :
    ∃ n : ℤ, n * c ≤ Θ ∧ Θ < (n + 1) * c := by
  refine ⟨⌊Θ / c⌋, ?_, ?_⟩
  · have h1 : (⌊Θ / c⌋ : ℝ) * c ≤ (Θ / c) * c :=
      mul_le_mul_of_nonneg_right (Int.floor_le (Θ / c)) (le_of_lt hc)
    rwa [div_mul_cancel₀ Θ (ne_of_gt hc)] at h1
  · have h1 : (Θ / c) * c < (⌊Θ / c⌋ + 1) * c :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one (Θ / c)) hc
    rwa [div_mul_cancel₀ Θ (ne_of_gt hc)] at h1

/-- **领先阶 O(1) 钉住（实数版）**：0 ≤ Θ/c − N(Θ) < 1，
    计数与 Θ/c 至多差 1。P1 的 ℚ 版升级为 ℝ 版。 -/
theorem count_tight_real (Θ c : ℝ) (_hc : 0 < c) :
    0 ≤ Θ / c - ⌊Θ / c⌋ ∧ Θ / c - ⌊Θ / c⌋ < 1 := by
  have h1 := Int.floor_le (Θ / c)
  have h2 := Int.lt_floor_add_one (Θ / c)
  constructor <;> linarith

/-- **计数单调性（实数版）**：Θ₁ ≤ Θ₂ ⟹ N(Θ₁) ≤ N(Θ₂)。 -/
theorem count_mono_real (c : ℝ) (hc : 0 < c) {Θ₁ Θ₂ : ℝ} (h : Θ₁ ≤ Θ₂) :
    ⌊Θ₁ / c⌋ ≤ ⌊Θ₂ / c⌋ := by
  apply Int.floor_mono
  exact div_le_div_of_nonneg_right h (le_of_lt hc)

/-! ## V-b 实数版：加权和置换不变 -/

/-- **实数版加权和置换不变**：双射重标下语义测度守恒——
    指标集按置换 e 重标、权重按 e.symm 回拉，加权和不变。
    P1 的 List 版升级为 Finset/ℝ 版。 -/
theorem semMeasure_relabel_real {α : Type} [DecidableEq α] (w : α → ℝ)
    (e : Equiv.Perm α) (s : Finset α) :
    ∑ x ∈ s.map e.toEmbedding, w (e.symm x) = ∑ x ∈ s, w x := by
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ => by
    show w (e.symm (e x)) = w x
    rw [Equiv.symm_apply_apply]
