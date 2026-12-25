/-!
# τ0π 形式化 P1：D.1 / D.3–D.4 / V-b 的 Lean 4 内核

- D.1 涡卷计数：半转计数骨架（计数存在唯一 + 单调性 + 领先阶 O(1) 钉住）。
  「每涡卷耗相位 c」作为显式假设（≈ 的所在，拓扑定义待办不在此洗白）。
- D.3/D.4 arccos 判据的代数影子：单位圆 (s,c) 上 c=-ρ、s≥0 解的必要性
  （s²+ρ²=1 → |ρ|≤1）、分支唯一性、符号约定翻转等价。
  存在性方向需实单位圆/超越函数，留给实数层（见 T0pi_sweep_p2.lean）。
- V-b 语义守恒参照系版有限化：双射重标下语义测度不变（DPI 等号情形 ρ=1
  的有限形式化）。限单次双射与路径效应保持注记。

Lean 4.36, 无 Mathlib, 零 sorry。
-/

/-! ### 通用辅助引理 -/

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  apply Rat.not_le.mp
  intro hca
  exact (Rat.not_le.mpr hbc) (Rat.le_trans hca (Rat.le_of_lt hab))

theorem rat_lt_of_le_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply Rat.not_le.mp
  intro hca
  exact (Rat.not_le.mpr hbc) (Rat.le_trans hca hab)

theorem rat_mul_self_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases hh : 0 ≤ a
  · exact Rat.mul_nonneg hh hh
  · have hneg : a < 0 := Rat.not_le.mp hh
    have hpos : 0 < -a := by
      have t := Rat.neg_lt_neg hneg
      rwa [Rat.neg_zero] at t
    have e : a * a = (-a) * (-a) := by
      rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]
    rw [e]
    exact Rat.mul_nonneg (Rat.le_of_lt hpos) (Rat.le_of_lt hpos)

theorem rat_le_one_of_mul_self_le {ρ : Rat} (hρ : 0 ≤ ρ) (h : ρ * ρ ≤ 1) : ρ ≤ 1 := by
  rcases Rat.le_total (a := ρ) (b := 1) with hle | hge
  · exact hle
  · rcases (Rat.le_iff_lt_or_eq).mp hge with hlt | heq
    · exfalso
      have h2 : (1 : Rat) * ρ ≤ ρ * ρ :=
        Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) hρ
      rw [Rat.one_mul] at h2
      exact Rat.lt_irrefl (rat_lt_of_le_lt (Rat.le_trans h2 h) hlt)
    · rw [heq]
      exact Rat.le_refl

theorem rat_mul_self_inj_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a = b * b) :
    a = b := by
  rcases Rat.le_total (a := a) (b := b) with hle | hle
  · rcases (Rat.le_iff_lt_or_eq).mp hle with hlt | heq
    · exfalso
      have hb0 : (0 : Rat) ≠ b := by
        intro h0
        rw [← h0] at hlt
        exact Rat.lt_irrefl (rat_lt_of_le_lt ha hlt)
      have hpos : 0 < b := Rat.lt_of_le_of_ne hb hb0
      have h1 : a * a ≤ b * a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) ha
      have h2 : b * a < b * b := Rat.mul_lt_mul_of_pos_left hlt hpos
      have h3 : a * a < b * b := rat_lt_of_le_lt h1 h2
      rw [h] at h3
      exact Rat.lt_irrefl h3
    · exact heq
  · rcases (Rat.le_iff_lt_or_eq).mp hle with hlt | heq
    · exfalso
      have ha0 : (0 : Rat) ≠ a := by
        intro h0
        rw [← h0] at hlt
        exact Rat.lt_irrefl (rat_lt_of_le_lt hb hlt)
      have hpos : 0 < a := Rat.lt_of_le_of_ne ha ha0
      have h1 : b * b ≤ a * b := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hlt) hb
      have h2 : a * b < a * a := Rat.mul_lt_mul_of_pos_left hlt hpos
      have h3 : b * b < a * a := rat_lt_of_le_lt h1 h2
      rw [← h] at h3
      exact Rat.lt_irrefl h3
    · exact heq.symm

/-! ### D.1 涡卷计数：半转计数骨架 -/

/-- 计数存在唯一：给定每涡卷耗相位 c > 0 与累计相位 Θ，
存在唯一整数 n 使 n·c ≤ Θ < (n+1)·c（n = ⌊Θ/c⌋）。 -/
theorem count_exists_unique (c : Rat) (hc : 0 < c) (Θ : Rat) :
    ∃ n : Int, (n : Rat) * c ≤ Θ ∧ Θ < ((n + 1 : Int) : Rat) * c ∧
      ∀ m : Int, ((m : Rat) * c ≤ Θ ∧ Θ < ((m + 1 : Int) : Rat) * c) →
        m = Rat.floor (Θ / c) := by
  have h2 : Θ / c * c = Θ := Rat.div_mul_cancel (Rat.ne_of_gt hc)
  have hex1 : ((Rat.floor (Θ / c) : Int) : Rat) * c ≤ Θ := by
    have h1 : ((Rat.floor (Θ / c) : Int) : Rat) ≤ Θ / c := Rat.floor_le _
    have h3 : ((Rat.floor (Θ / c) : Int) : Rat) * c ≤ Θ / c * c :=
      Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hc)
    rwa [h2] at h3
  have hex2 : Θ < ((Rat.floor (Θ / c) + 1 : Int) : Rat) * c := by
    have h1 : Θ / c < ((Rat.floor (Θ / c) + 1 : Int) : Rat) := Rat.lt_floor_add_one _
    calc Θ = Θ / c * c := h2.symm
      _ < ((Rat.floor (Θ / c) + 1 : Int) : Rat) * c := Rat.mul_lt_mul_of_pos_right h1 hc
  refine ⟨Rat.floor (Θ / c), hex1, hex2, ?_⟩
  intro m hm
  rcases hm with ⟨hm1, hm2⟩
  have k1 : (m : Rat) * c < ((Rat.floor (Θ / c) + 1 : Int) : Rat) * c :=
    rat_lt_of_le_lt hm1 hex2
  have k2 : m < Rat.floor (Θ / c) + 1 :=
    Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right k1 (Rat.le_of_lt hc))
  have k3 : Rat.floor (Θ / c) < m + 1 := by
    have k4 : ((Rat.floor (Θ / c) : Int) : Rat) * c < ((m + 1 : Int) : Rat) * c :=
      rat_lt_of_le_lt hex1 hm2
    exact Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right k4 (Rat.le_of_lt hc))
  exact Int.le_antisymm (Int.lt_add_one_iff.mp k2) (Int.lt_add_one_iff.mp k3)

/-- 计数单调性：Θ₁ ≤ Θ₂ ⟹ N(Θ₁) ≤ N(Θ₂)。 -/
theorem count_mono (c : Rat) (hc : 0 < c) {Θ₁ Θ₂ : Rat} (h : Θ₁ ≤ Θ₂) :
    (Rat.floor (Θ₁ / c) : Int) ≤ (Rat.floor (Θ₂ / c) : Int) :=
  Rat.floor_monotone (by
    have h1 : (Θ₁ / c) * c ≤ (Θ₂ / c) * c := by
      rw [Rat.div_mul_cancel (Rat.ne_of_gt hc), Rat.div_mul_cancel (Rat.ne_of_gt hc)]
      exact h
    exact Rat.le_of_mul_le_mul_right h1 hc)

/-- 领先阶 O(1) 钉住：0 ≤ Θ/c − N(Θ) < 1，即计数与 Θ/c 至多差 1。 -/
theorem count_tight (c : Rat) (_hc : 0 < c) (Θ : Rat) :
    0 ≤ Θ / c - ((Rat.floor (Θ / c) : Int) : Rat) ∧
    Θ / c - ((Rat.floor (Θ / c) : Int) : Rat) < 1 := by
  constructor
  · exact (Rat.le_iff_sub_nonneg _ _).mp (Rat.floor_le _)
  · have h1 : Θ / c < ((Rat.floor (Θ / c) + 1 : Int) : Rat) := Rat.lt_floor_add_one _
    have h2 : (1 : Rat) + ((Rat.floor (Θ / c) : Int) : Rat) =
        ((Rat.floor (Θ / c) + 1 : Int) : Rat) := by
      rw [Rat.add_comm, Rat.intCast_add, Rat.intCast_one]
    rw [Rat.sub_lt_iff, h2]
    exact h1

/-! ### D.3/D.4 arccos 判据的代数影子 -/

/-- 必要性：s² + ρ² = 1 ⟹ −1 ≤ ρ ≤ 1（判据自洽的前提）。 -/
theorem phase_necessary (s ρ : Rat) (h : s * s + ρ * ρ = 1) : -1 ≤ ρ ∧ ρ ≤ 1 := by
  have h01 : (0 : Rat) ≤ 1 := by
    have t := rat_mul_self_nonneg (1 : Rat)
    rwa [Rat.mul_one] at t
  have hs2 : 0 ≤ s * s := rat_mul_self_nonneg s
  have hρ2 : ρ * ρ ≤ 1 := by
    have key : ρ * ρ ≤ s * s + ρ * ρ := by
      have k : (0 : Rat) + ρ * ρ ≤ s * s + ρ * ρ := Rat.add_le_add_right.mpr hs2
      rwa [Rat.zero_add] at k
    calc ρ * ρ ≤ s * s + ρ * ρ := key
      _ = 1 := h
  by_cases hp : 0 ≤ ρ
  · have hneg1 : (-1 : Rat) ≤ 0 := by
      have t := Rat.neg_le_neg h01
      rwa [Rat.neg_zero] at t
    exact ⟨Rat.le_trans hneg1 hp, rat_le_one_of_mul_self_le hp hρ2⟩
  · have hneg : ρ < 0 := Rat.not_le.mp hp
    have hpos : 0 < -ρ := by
      have t := Rat.neg_lt_neg hneg
      rwa [Rat.neg_zero] at t
    have h2 : (-ρ) * (-ρ) ≤ 1 := by
      have e : (-ρ) * (-ρ) = ρ * ρ := by rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]
      rw [e]
      exact hρ2
    have h3 : -ρ ≤ 1 := rat_le_one_of_mul_self_le (Rat.le_of_lt hpos) h2
    have h4 := Rat.neg_le_neg h3
    rw [Rat.neg_neg] at h4
    have hρlt1 : ρ < 1 := by
      apply Rat.not_le.mp
      intro hcon
      exact hp (Rat.le_trans h01 hcon)
    exact ⟨h4, Rat.le_of_lt hρlt1⟩

/-- 分支唯一性：单位圆上同一横坐标 c 至多一个非负纵坐标 s
（arccos 主值分支唯一性的代数内核）。 -/
theorem phase_branch_unique (s₁ s₂ c : Rat) (h₁ : s₁ * s₁ + c * c = 1)
    (h₂ : s₂ * s₂ + c * c = 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) : s₁ = s₂ := by
  have he : s₁ * s₁ = s₂ * s₂ := Rat.add_right_cancel (c * c) (by rw [h₁, h₂])
  exact rat_mul_self_inj_nonneg hs₁ hs₂ he

/-- 符号约定翻转等价（D.3 发现）：瞬时阻尼 cos(−ρ) 与瞬时增长 cos(+ρ′)
的判据在代数影子层面完全等价。 -/
theorem phase_sign_flip (s c : Rat) : s * s + (-c) * (-c) = 1 ↔ s * s + c * c = 1 := by
  have hcc : (-c) * (-c) = c * c := by rw [Rat.mul_neg, Rat.neg_mul, Rat.neg_neg]
  rw [hcc]

/-! ### V-b 语义守恒参照系版（有限化） -/

section
variable {α : Type}

/-- 逐态加权和（有限语义测度）。 -/
def sumW (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: l => f x + sumW f l

theorem sumW_congr {g₁ g₂ : α → Rat} (h : ∀ x, g₁ x = g₂ x) (l : List α) :
    sumW g₁ l = sumW g₂ l := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp only [sumW]; rw [h x, ih]

/-- 有限语义测度在置换下不变（参照系守恒的有限内核）。 -/
theorem sumW_perm {f : α → Rat} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    sumW f l₁ = sumW f l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumW]; rw [ih]
  | swap x y l =>
      simp only [sumW]
      rw [← Rat.add_assoc, Rat.add_comm (f y) (f x), Rat.add_assoc]
  | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂

/-- 加权和的换基引理。 -/
theorem sumW_map {β : Type} {g : β → Rat} {u : α → β} (l : List α) :
    sumW g (l.map u) = sumW (fun x => g (u x)) l := by
  induction l with
  | nil => rfl
  | cons x _ ih => simp only [sumW, List.map_cons]; rw [ih]

/-- 双射重标下语义测度不变：对状态集上的双射 σ（逆 σ'），
先重标再取测度 = 直接取测度。这是 DPI 等号情形 ρ=1 的有限形式化。 -/
theorem semMeasure_relabel (f : Rat → Rat) (p : α → Rat) (σ σ' : α → α)
    (hinv : ∀ x, σ' (σ x) = x) (L : List α) :
    sumW (fun y => f (p (σ' y))) (L.map σ) = sumW (fun x => f (p x)) L := by
  have h1 : sumW (fun y => f (p (σ' y))) (L.map σ) =
      sumW (fun x => f (p (σ' (σ x)))) L := sumW_map L
  have h2 : sumW (fun x => f (p (σ' (σ x)))) L = sumW (fun x => f (p x)) L :=
    sumW_congr (fun x => congrArg (fun y => f (p y)) (hinv x)) L
  exact h1.trans h2

end

#print axioms count_exists_unique
#print axioms count_mono
#print axioms count_tight
#print axioms phase_necessary
#print axioms phase_branch_unique
#print axioms phase_sign_flip
#print axioms sumW_perm
#print axioms sumW_map
#print axioms semMeasure_relabel
