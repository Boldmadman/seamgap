/-!
# τ0π 缝隙公式线：弱无缝桥与前提边界（纯 Lean 4 core，零依赖）

本文件补齐定稿论文求和论证的形式化对应物，并给出主定理的前提边界结果：

- `SeamWeak`：论文定义 2.2 的相交条件（×(b-1) 消分母）——
  相邻缩放区间相交 ⟺ (b-1)·(d(i+1) - d i) ≤ M，其中 M = d(b-1) - d 0；
- `seam_weak_iff`：弱无缝 ⟺ 无缝（精确铺满）。这是论文必要性论证中
  「每缝 ≤ M、总和 = (b-1)·M、故每缝 = M」的求和挤出一步——
  定稿 v1 只在手写论证里做这一步，未入 Lean，本文件补齐；
- `seam_iff_arith_uncond`：去掉 2 ≤ b 前提，主定理对一切 b ∈ ℕ 成立
  （b ≤ 1 时两侧同为空真）——前提边界核查：该前提对形式化陈述不必要，
  仅对「基」的数学解释必要。

本文件与 T0pi_general_b.lean 独立编译（各自 standalone），故在
`T0piBridge` 命名空间内重述同一定义；定义逐字一致。
-/

namespace T0piBridge

/-! ### 定义（与 T0pi_general_b.lean 逐字一致） -/

/-- **无缝条件（修正定义 2.2，整数消分母口径）**。
修正后区间（×b 缩放）：I_i = [d i, d i + M/(b-1)]，M = d (b-1) - d 0。
I_i 右端与 I_{i+1} 左端精确相接，×(b-1) 消分母即本条件。 -/
def Seamless (b : Nat) (d : Nat → Int) : Prop :=
  ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0

/-- **数码等差**：存在公差 t，相邻数码每步加 t。 -/
def Arith (b : Nat) (d : Nat → Int) : Prop :=
  ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t

/-- **弱无缝**：论文定义 2.2 的相交条件（×(b-1) 消分母）。
数码有序时，I_{i+1} ∩ I_i ≠ ∅ ⟺ 本条件（另一侧不等式由有序性自动成立）。 -/
def SeamWeak (b : Nat) (d : Nat → Int) : Prop :=
  ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) ≤ d (b-1) - d 0

/-! ### 求和工具 -/

/-- 前 n 项和（逐项递归定义）。 -/
def sumTo (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumTo a n + a n

/-- 缝隙序列的伸缩和：Σ_{j<n} (b-1)·(d(j+1) - d j) = (b-1)·(d n - d 0)。 -/
theorem sum_gaps_eq (b : Nat) (d : Nat → Int) (n : Nat) :
    sumTo (fun j => ((b : Int) - 1) * (d (j+1) - d j)) n
      = ((b : Int) - 1) * (d n - d 0) := by
  induction n with
  | zero =>
    have h0 : d 0 - d 0 = 0 := by omega
    rw [h0]
    simp [sumTo]
  | succ k ih =>
    have hsplit : d (k+1) - d 0 = (d (k+1) - d k) + (d k - d 0) := by omega
    rw [sumTo, ih, hsplit, Int.mul_add]
    omega

/-- 上界引理：n 项每项 ≤ M，则总和 ≤ n·M。 -/
theorem sumTo_le (a : Nat → Int) (M : Int) :
    ∀ n, (∀ j, j < n → a j ≤ M) → sumTo a n ≤ (n : Int) * M := by
  intro n
  induction n with
  | zero => intro _; simp [sumTo]
  | succ k ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    have hcn : ((k+1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [sumTo, hcn, Int.add_mul]
    omega

/-- **求和挤出引理**：n 项每项 ≤ M、总和 = n·M，则每项 = M。
这是「不等式求和取等则逐项取等」的有限形式。 -/
theorem sum_squeeze (a : Nat → Int) (M : Int) :
    ∀ n, (∀ j, j < n → a j ≤ M) → sumTo a n = (n : Int) * M →
      ∀ j, j < n → a j = M := by
  intro n
  induction n with
  | zero => intro _ _ j hj; omega
  | succ k ih =>
    intro hle hsum j hj
    have hkle := sumTo_le a M k (fun j hj' => hle j (by omega))
    have hlast := hle k (by omega)
    have hcn : ((k+1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [sumTo, hcn, Int.add_mul] at hsum
    -- hsum : sumTo a k + a k = k * M + 1 * M
    if hjk : j = k then
      subst hjk
      omega
    else
      have hjk' : j < k := by omega
      have hsumk : sumTo a k = (k : Int) * M := by omega
      exact ih (fun j hj' => hle j (by omega)) hsumk j hjk'

/-! ### 弱无缝桥：论文求和论证的形式化 -/

/-- **弱无缝 ⟺ 无缝（求和挤出）**。
必要性方向即论文论证的核心一步：每缝 ≤ M，伸缩和 = (b-1)·M，
由 `sum_squeeze` 逐项取等。对一切 b ∈ ℕ 成立，无需有序性假设。 -/
theorem seam_weak_iff (b : Nat) (d : Nat → Int) : SeamWeak b d ↔ Seamless b d := by
  constructor
  · intro h
    by_cases hb : b ≤ 1
    · intro i hi; omega
    · intro i hi
      have hle : ∀ j, j < b - 1 →
          ((b : Int) - 1) * (d (j+1) - d j) ≤ d (b-1) - d 0 := by
        intro j hj; exact h j (by omega)
      have hsum : sumTo (fun j => ((b : Int) - 1) * (d (j+1) - d j)) (b-1)
          = ((b-1 : Nat) : Int) * (d (b-1) - d 0) := by
        rw [sum_gaps_eq]
        have hcast : ((b-1 : Nat) : Int) = (b : Int) - 1 := by omega
        rw [hcast]
      exact sum_squeeze (fun j => ((b : Int) - 1) * (d (j+1) - d j))
        (d (b-1) - d 0) (b-1) hle hsum i (by omega)
  · intro h i hi
    exact Int.le_of_eq (h i hi)

/-! ### 前提边界：去掉 2 ≤ b 的主定理 -/

/-- **telescoping 引理**（与 T0pi_general_b.lean 逐字一致）。 -/
theorem arith_term (d : Nat → Int) (t : Int) :
    ∀ n, (∀ i, i + 1 ≤ n → d (i+1) = d i + t) → d n = d 0 + (n : Int) * t := by
  intro n
  induction n with
  | zero => intro _; omega
  | succ k ih =>
    intro h
    rw [h k (by omega), ih (fun i hi => h i (by omega))]
    have hb2 : ((k+1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hb2]
    have e : ((k : Int) + 1) * t = k * t + t := by rw [Int.add_mul]; omega
    rw [e]
    omega

/-- **前提边界结果**：无缝 ⟺ 等差，对一切 b ∈ ℕ 成立，无需 2 ≤ b。
b ≤ 1 时两侧条件均为空真（不存在 i 使 i+1 < b）。
2 ≤ b 这一前提对形式化陈述不必要，仅对「基」的数学解释必要。 -/
theorem seam_iff_arith_uncond (b : Nat) (d : Nat → Int) :
    Seamless b d ↔ Arith b d := by
  by_cases hb : 2 ≤ b
  · constructor
    · -- 必要性：无缝 ⟹ 等差（与 T0pi_general_b.lean 同论证）
      intro h
      refine ⟨d 1 - d 0, fun i hi => ?_⟩
      have h0 := h 0 (by omega)
      have hi' := h i hi
      have key : ((b : Int) - 1) * ((d (i+1) - d i) - (d 1 - d 0)) = 0 := by
        have e1 : ((b : Int) - 1) * ((d (i+1) - d i) - (d 1 - d 0))
            = ((b : Int) - 1) * (d (i+1) - d i) - ((b : Int) - 1) * (d 1 - d 0) := by
          rw [Int.mul_sub]
        rw [e1, hi', h0]
        omega
      rcases Int.mul_eq_zero.mp key with hz | hz
      · omega
      · omega
    · -- 充分性：等差 ⟹ 无缝
      rintro ⟨t, ht⟩
      intro i hi
      have hgap : d (i+1) - d i = t := by rw [ht i hi]; omega
      have hterm : d (b-1) = d 0 + ((b-1 : Nat) : Int) * t :=
        arith_term d t (b-1) (fun j hj => ht j (by omega))
      have hb1 : ((b-1 : Nat) : Int) = (b : Int) - 1 := by omega
      rw [hgap, hterm, hb1]
      omega
  · -- b ≤ 1：两侧空真
    constructor
    · intro _
      exact ⟨0, fun i hi => absurd hi (by omega)⟩
    · intro _
      intro i hi
      exact absurd hi (by omega)

end T0piBridge
