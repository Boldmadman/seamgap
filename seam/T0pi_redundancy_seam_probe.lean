/- 缝-6 探针：冗余-缝隙定量律（最大缝隙恒等式）
   连续数码组 D = {0..m}，基 β，缺陷情形 1 ≤ m ≤ β-2。
   C1 有限精确律：S_n 中连续对的差恒为 (1 - T_{n-1})/β；
   缩放 β^n 后即：连续对 (r,s) 满足 s - r = Def (n-1)，
   其中 Def k = β^k - Rmax k（缺额），Rmax k = m(β^k-1)/(β-1) 的递归形式。
   本探针证：上界（任意连续对 s-r ≤ Def n，层级 n+1）
   + 取到（存在连续对 s-r = Def n）。
   纯 core，零 Mathlib。预注册：prereg_redundancy_seam.md（2026-12-08 22:11）。
   公理审计目标：仅 [propext, Quot.sound]（omega 不用于 ∧/∨ 目标）。 -/

inductive RepN (β m : Int) : Nat → Int → Prop
  | zero : RepN β m 0 0
  | step : ∀ (n : Nat) (a r : Int), 0 ≤ a → a ≤ m → RepN β m n r →
      RepN β m (n + 1) (β * r + a)

def Rmax (β m : Int) : Nat → Int
  | 0 => 0
  | n + 1 => m + β * Rmax β m n

def Def (β m : Int) : Nat → Int
  | 0 => 1
  | n + 1 => β * Def β m n - m

def Consec (β m : Int) (n : Nat) (r s : Int) : Prop :=
  RepN β m n r ∧ RepN β m n s ∧ r < s ∧ ∀ t, RepN β m n t → t ≤ r ∨ s ≤ t

variable {β m : Int}

theorem Def_succ (n : Nat) : Def β m (n + 1) = β * Def β m n - m := by
  simp only [Def]

/-- 数乘单调（左因子非负） -/
theorem mul_le {x y : Int} (h : x ≤ y) (hβ : 0 ≤ β) : β * x ≤ β * y :=
  Int.mul_le_mul_of_nonneg_left h hβ

theorem mul_succ_eq (β u : Int) : β * (u + 1) = β * u + β := by
  rw [Int.mul_add, Int.mul_one]

theorem mul_sub_eq (β u : Int) : β * (u - 1) = β * u - β := by
  rw [Int.mul_sub, Int.mul_one]

/-- 一位数：任意数码 a ∈ [0,m] 在层级 1 可表示 -/
theorem rep1_digit (_hm0 : 0 ≤ m) (ha : 0 ≤ a) (ham : a ≤ m) : RepN β m 1 a := by
  have h : RepN β m 1 (β * 0 + a) := RepN.step 0 a 0 ha ham RepN.zero
  rw [Int.mul_zero, Int.zero_add] at h
  exact h

/-- 尾部位移：t 可表示则 β*t 在下一层级可表示 -/
theorem rep_shift0 (_hm0 : 0 ≤ m) {n : Nat} {t : Int} (h : RepN β m n t) :
    RepN β m (n + 1) (β * t) := by
  have h' : RepN β m (n + 1) (β * t + 0) := RepN.step n 0 t (by omega) (by omega) h
  rw [Int.add_zero] at h'
  exact h'

/-- 可表示值不超过最大值 Rmax -/
theorem rep_le_Rmax (hβ : 2 ≤ β) : ∀ n r, RepN β m n r → r ≤ Rmax β m n := by
  intro n
  induction n with
  | zero =>
    intro r hr
    cases hr
    simp only [Rmax]
    omega
  | succ n ih =>
    intro r hr
    cases hr with
    | step n' a u ha ham hu =>
      have hu' : u ≤ Rmax β m n := ih u hu
      have h1 : β * u ≤ β * Rmax β m n := mul_le hu' (by omega)
      simp only [Rmax]
      omega

/-- Rmax 本身可表示 -/
theorem Rmax_rep (hm : 1 ≤ m) : ∀ n, RepN β m n (Rmax β m n) := by
  intro n
  induction n with
  | zero => exact RepN.zero
  | succ n ih =>
    have h : Rmax β m (n + 1) = β * Rmax β m n + m := by
      simp only [Rmax]
      omega
    rw [h]
    exact RepN.step n m (Rmax β m n) (by omega) (by omega) ih

/-- 一位数层级：RepN 1 t → 0 ≤ t ≤ m -/
theorem rep1_iff (t : Int) : RepN β m 1 t → 0 ≤ t ∧ t ≤ m := by
  intro hr
  cases hr with
  | step n' a u ha ham hu =>
    cases hu
    exact ⟨by omega, by omega⟩

/-- Def 恒正（需 m ≤ β-2） -/
theorem def_pos (hβ : 2 ≤ β) (hm2 : m + 2 ≤ β) : ∀ n, 1 ≤ Def β m n := by
  intro n
  induction n with
  | zero => simp only [Def]; omega
  | succ n ih =>
    have h1 : β * 1 ≤ β * Def β m n := mul_le ih (by omega)
    rw [Def_succ]
    omega

/-- 上界：层级 n+1 的任意连续对，差 ≤ Def n -/
theorem gap_le (hβ : 2 ≤ β) (hm : 1 ≤ m) (hm2 : m + 2 ≤ β) :
    ∀ n r s, Consec β m (n + 1) r s → s - r ≤ Def β m n := by
  intro n
  induction n with
  | zero =>
    intro r s h
    obtain ⟨hr1, hr2, hr3, hr4⟩ := h
    have hra : 0 ≤ r ∧ r ≤ m := rep1_iff r hr1
    have hsb : 0 ≤ s ∧ s ≤ m := rep1_iff s hr2
    simp only [Def]
    -- 若 s > r+1 则 r+1 是中间元
    have hr1' : RepN β m 1 (r + 1) := rep1_digit (by omega) (by omega) (by omega)
    cases hr4 (r + 1) hr1' with
    | inl hz => omega
    | inr hz => omega
  | succ n ih =>
    intro r s h
    obtain ⟨hr1, hr2, hr3, hr4⟩ := h
    cases hr1 with
    | step _ a u ha ham hu =>
      cases hr2 with
      | step _ b v hb hbv hv =>
        have hbm : m < β := by omega
        by_cases hlt : a < m
        · -- a < m：r+1 可表示，连续对差 ≤ 1 ≤ Def (n+1)
          have hz : RepN β m (n + 1 + 1) (β * u + (a + 1)) :=
            RepN.step (n + 1) (a + 1) u (by omega) (by omega) hu
          have hmid := hr4 (β * u + (a + 1)) hz
          have h1 : 1 ≤ β * Def β m n - m := by
            have hd : 1 ≤ Def β m n := def_pos hβ hm2 n
            have h2 : β * 1 ≤ β * Def β m n := mul_le hd (by omega)
            omega
          rw [Def_succ]
          omega
        · have ham' : a = m := by omega
          have hvu : u + 1 ≤ v := by
            by_cases hle0 : u + 1 ≤ v
            · exact hle0
            · have hle : β * v ≤ β * u := mul_le (by omega) (by omega)
              omega
          -- (u,v) 是层级 n+1 的连续对
          have hconsec_uv : Consec β m (n + 1) u v := by
            refine ⟨hu, hv, by omega, ?_⟩
            intro t ht
            by_cases h1 : t ≤ u
            · exact Or.inl h1
            by_cases h2 : v ≤ t
            · exact Or.inr h2
            have htu : u + 1 ≤ t := by omega
            have htv : t ≤ v - 1 := by omega
            have hz : RepN β m (n + 1 + 1) (β * t) := rep_shift0 (by omega) ht
            have hmid := hr4 (β * t) hz
            have hk1 : β * (u + 1) ≤ β * t := mul_le htu (by omega)
            have hk2 : β * (u + 1) = β * u + β := mul_succ_eq β u
            have hk3 : β * t ≤ β * (v - 1) := mul_le htv (by omega)
            have hk4 : β * (v - 1) = β * v - β := mul_sub_eq β v
            cases hmid with
            | inl hz2 => omega
            | inr hz2 => omega
          have hgap_uv := ih u v hconsec_uv
          by_cases heq : v - u = Def β m n
          · -- v - u = Def n：则 b = 0（否则 β*v 是中间元）
            by_cases hb1 : 1 ≤ b
            · have hz : RepN β m (n + 1 + 1) (β * v) := rep_shift0 (by omega) hv
              have hmid := hr4 (β * v) hz
              have hk1 : β * (u + 1) ≤ β * v := mul_le hvu (by omega)
              have hk2 : β * (u + 1) = β * u + β := mul_succ_eq β u
              cases hmid with
              | inl hz2 => omega
              | inr hz2 => omega
            · -- b = 0：差恰为 Def (n+1)
              have hX : β * (v - u) = β * Def β m n := by rw [heq]
              have h4 : (β * v + b) - (β * u + a) = β * (v - u) + (b - m) := by
                have hms := Int.mul_sub β v u
                omega
              rw [Def_succ]
              omega
          · -- v - u < Def n：差 ≤ β*(Def n - 1) + (m-1) - m < Def (n+1)
            have hX : β * (v - u) ≤ β * (Def β m n - 1) := mul_le (by omega) (by omega)
            have hX2 : β * (Def β m n - 1) = β * Def β m n - β := mul_sub_eq β (Def β m n)
            have h4 : (β * v + b) - (β * u + a) = β * (v - u) + (b - m) := by
              have hms := Int.mul_sub β v u
              omega
            rw [Def_succ]
            omega

/-- 取到：层级 n+1 存在连续对差恰为 Def n -/
theorem gap_attain (hβ : 2 ≤ β) (hm : 1 ≤ m) (hm2 : m + 2 ≤ β) :
    ∀ n, ∃ r s, Consec β m (n + 1) r s ∧ s - r = Def β m n := by
  intro n
  induction n with
  | zero =>
    refine ⟨m - 1, m, ?_, ?_⟩
    · refine ⟨rep1_digit (by omega) (by omega) (by omega),
        rep1_digit (by omega) (by omega) (by omega), by omega, ?_⟩
      intro t ht
      obtain ⟨t0, tm⟩ := rep1_iff t ht
      by_cases h1 : t ≤ m - 1
      · exact Or.inl h1
      · exact Or.inr (by omega)
    · simp only [Def]
      omega
  | succ n ih =>
    obtain ⟨u, v, hconsec, hgap⟩ := ih
    obtain ⟨hu1, hv1, huv, huv4⟩ := hconsec
    refine ⟨β * u + m, β * v, ?_, ?_⟩
    · refine ⟨RepN.step (n + 1) m u (by omega) (by omega) hu1,
        rep_shift0 (by omega) hv1, ?_, ?_⟩
      · -- r < s：β*u + m < β*v
        have h1 : β * (u + 1) ≤ β * v := mul_le (by omega) (by omega)
        have h2 : β * (u + 1) = β * u + β := mul_succ_eq β u
        omega
      · intro t ht
        cases ht with
        | step _ c w hc hcw hw =>
          have hw4 := huv4 w hw
          have hcm : c ≤ m := hcw
          cases hw4 with
          | inl hwle =>
            have h1 : β * w ≤ β * u := mul_le hwle (by omega)
            exact Or.inl (by omega)
          | inr hwle =>
            have h1 : β * v ≤ β * w := mul_le hwle (by omega)
            exact Or.inr (by omega)
    · rw [Def_succ]
      have hX : β * (v - u) = β * Def β m n := by rw [hgap]
      have hms := Int.mul_sub β v u
      omega

#print axioms rep1_digit
#print axioms rep_shift0
#print axioms rep_le_Rmax
#print axioms Rmax_rep
#print axioms rep1_iff
#print axioms def_pos
#print axioms gap_le
#print axioms gap_attain
