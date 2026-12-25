/-!
# τ0π 新引理探针：单边无缝定理 + 精确缝传递

来源：Z3 参数空间扫描（2026-12-08，b=2..6、数码盒 [-3,9] 全 unsat），
手推论证为 telescoping。本文件在纯 core（无 Mathlib）下形式化两条候选引理：

**引理一（单边无缝定理）**：基 b ≥ 2、数码 d 0 … d (b-1) ∈ ℤ，
M = d (b-1) - d 0。只需「无缝单边」条件——
(b-1)·(d (i+1) - d i) ≤ M 对所有 i（允许重叠），即推出数码等差；
对称地，只需「不重叠单边」条件——(b-1)·(d (i+1) - d i) ≥ M
（允许留缝），也推出等差。
比 T0pi_general_b.lean 的 `seam_iff_arith`（双向夹逼）更强：
两个方向各自单独都是充分条件。
论证：Σ (b-1)·g_i = (b-1)·M（telescoping），每项 ≤ M 而 (b-1) 项
之和恰为 (b-1)·M，故每项取等。

**引理二（精确缝传递 / b-2 不可能）**：缺陷 δ_i = (b-1)·g_i - M 满足
Σ δ_i = 0。故若除 j 外所有缝精确，则第 j 条缝也精确——
「恰好 b-2 条精确缝」的数码组不存在（Z3 谱扫描：b=3 无 1 缝、
b=4 无 2 缝、b=5 无 3 缝，Σδ=0 零违例）。
-/

/-- 前缀和：sumF f n = Σ_{i<n} f i。 -/
def sumF (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumF f k + f k

/-- telescoping（缩放版）：Σ_{i<k} a·(d (i+1) - d i) = a·(d k - d 0)。 -/
theorem gapSum_scaled (d : Nat → Int) (a : Int) : ∀ k,
    sumF (fun i => a * (d (i+1) - d i)) k = a * (d k - d 0) := by
  intro k
  induction k with
  | zero =>
    have h1 : sumF (fun i => a * (d (i+1) - d i)) 0 = 0 := rfl
    have h2 : d 0 - d 0 = 0 := by omega
    rw [h1, h2, Int.mul_zero]
  | succ n ih =>
    have h1 : sumF (fun i => a * (d (i+1) - d i)) (n+1)
            = sumF (fun i => a * (d (i+1) - d i)) n + a * (d (n+1) - d n) := rfl
    rw [h1, ih]
    simp only [Int.mul_sub]
    omega

/-- 逐项上界求和：每项 ≤ c 则 Σ ≤ n·c。 -/
theorem sumF_le (f : Nat → Int) (c : Int) : ∀ n,
    (∀ i, i < n → f i ≤ c) → sumF f n ≤ (n : Int) * c := by
  intro n
  induction n with
  | zero =>
    intro _
    refine Int.le_of_eq ?_
    have h1 : sumF f 0 = 0 := rfl
    have h2 : ((0 : Nat) : Int) = 0 := by omega
    rw [h1, h2, Int.zero_mul]
  | succ n ih =>
    intro h
    have hcast : (((n+1 : Nat) : Int)) * c = ((n : Nat) : Int) * c + c := by
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 from by omega, Int.add_mul, Int.one_mul]
    have h1 : sumF f (n+1) = sumF f n + f n := rfl
    have h2 := ih (fun i hi => h i (by omega))
    have h3 := h n (by omega)
    rw [h1, hcast]
    omega

/-- 逐项下界求和：每项 ≥ c 则 Σ ≥ n·c。 -/
theorem sumF_ge (f : Nat → Int) (c : Int) : ∀ n,
    (∀ i, i < n → f i ≥ c) → sumF f n ≥ (n : Int) * c := by
  intro n
  induction n with
  | zero =>
    intro _
    refine Int.le_of_eq ?_
    have h1 : sumF f 0 = 0 := rfl
    have h2 : ((0 : Nat) : Int) = 0 := by omega
    rw [h2, Int.zero_mul, h1]
  | succ n ih =>
    intro h
    have hcast : (((n+1 : Nat) : Int)) * c = ((n : Nat) : Int) * c + c := by
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 from by omega, Int.add_mul, Int.one_mul]
    have h1 : sumF f (n+1) = sumF f n + f n := rfl
    have h2 := ih (fun i hi => h i (by omega))
    have h3 := h n (by omega)
    rw [h1, hcast]
    omega

/-- **和钉死引理（上界版）**：n 项每项 ≤ c 且 Σ = n·c，则每项 = c。 -/
theorem sum_eq_const_each_le (f : Nat → Int) : ∀ n c,
    (∀ i, i < n → f i ≤ c) → sumF f n = (n : Int) * c →
    ∀ i, i < n → f i = c := by
  intro n
  induction n with
  | zero => intro c _ _ i hi; omega
  | succ n ih =>
    intro c h1 h2 i hi
    have hcast : (((n+1 : Nat) : Int)) * c = ((n : Nat) : Int) * c + c := by
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 from by omega, Int.add_mul, Int.one_mul]
    rw [hcast] at h2
    have hsum : sumF f n + f n = ((n : Nat) : Int) * c + c := h2
    have hle : sumF f n ≤ ((n : Nat) : Int) * c :=
      sumF_le f c n (fun i hin => h1 i (by omega))
    have hfn : f n ≤ c := h1 n (by omega)
    have hSA : sumF f n = ((n : Nat) : Int) * c := by omega
    rcases Nat.lt_or_ge i n with hi' | hi'
    · exact ih c (fun j hj => h1 j (by omega)) hSA i hi'
    · have hin : i = n := by omega
      subst hin
      omega

/-- **和钉死引理（下界版）**：n 项每项 ≥ c 且 Σ = n·c，则每项 = c。 -/
theorem sum_eq_const_each_ge (f : Nat → Int) : ∀ n c,
    (∀ i, i < n → f i ≥ c) → sumF f n = (n : Int) * c →
    ∀ i, i < n → f i = c := by
  intro n
  induction n with
  | zero => intro c _ _ i hi; omega
  | succ n ih =>
    intro c h1 h2 i hi
    have hcast : (((n+1 : Nat) : Int)) * c = ((n : Nat) : Int) * c + c := by
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 from by omega, Int.add_mul, Int.one_mul]
    rw [hcast] at h2
    have hsum : sumF f n + f n = ((n : Nat) : Int) * c + c := h2
    have hge : sumF f n ≥ ((n : Nat) : Int) * c :=
      sumF_ge f c n (fun i hin => h1 i (by omega))
    have hfn : f n ≥ c := h1 n (by omega)
    have hSA : sumF f n = ((n : Nat) : Int) * c := by omega
    rcases Nat.lt_or_ge i n with hi' | hi'
    · exact ih c (fun j hj => h1 j (by omega)) hSA i hi'
    · have hin : i = n := by omega
      subst hin
      omega

/-! ### 引理一：单边无缝定理 -/

/-- **单边无缝定理（无缝方向）**：只需 (b-1)·g_i ≤ M 对所有 i
（允许重叠），即推出数码等差。 -/
theorem nogap_arith (b : Nat) (hb : 2 ≤ b) (d : Nat → Int)
    (h : ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) ≤ d (b-1) - d 0) :
    ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t := by
  have hb1 : ((b : Int) - 1) = ((b - 1 : Nat) : Int) := by omega
  rw [hb1] at h
  have hsum : sumF (fun i => ((b - 1 : Nat) : Int) * (d (i+1) - d i)) (b-1)
            = ((b - 1 : Nat) : Int) * (d (b-1) - d 0) :=
    gapSum_scaled d ((b - 1 : Nat) : Int) (b-1)
  have hM : ∀ i, i < b - 1 →
      ((b - 1 : Nat) : Int) * (d (i+1) - d i) = d (b-1) - d 0 := by
    intro i hi
    exact sum_eq_const_each_le _ (b-1) (d (b-1) - d 0)
      (fun j hj => h j (by omega)) hsum i hi
  refine ⟨d 1 - d 0, fun i hi => ?_⟩
  have e1 := hM 0 (by omega)
  have ei := hM i (by omega)
  have hnz : ((b - 1 : Nat) : Int) ≠ 0 := by omega
  have hdiff : ((b - 1 : Nat) : Int) * ((d (i+1) - d i) - (d 1 - d 0)) = 0 := by
    have e : ((b - 1 : Nat) : Int) * ((d (i+1) - d i) - (d 1 - d 0))
          = ((b - 1 : Nat) : Int) * (d (i+1) - d i) - ((b - 1 : Nat) : Int) * (d 1 - d 0) := by
      rw [Int.mul_sub]
    rw [e, e1, ei]
    omega
  rcases Int.mul_eq_zero.mp hdiff with hz | hz
  · exact absurd hz hnz
  · omega

/-- **单边无缝定理（不重叠方向）**：只需 (b-1)·g_i ≥ M 对所有 i
（允许留缝），也推出数码等差。 -/
theorem nooverlap_arith (b : Nat) (hb : 2 ≤ b) (d : Nat → Int)
    (h : ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) ≥ d (b-1) - d 0) :
    ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t := by
  have hb1 : ((b : Int) - 1) = ((b - 1 : Nat) : Int) := by omega
  rw [hb1] at h
  have hsum : sumF (fun i => ((b - 1 : Nat) : Int) * (d (i+1) - d i)) (b-1)
            = ((b - 1 : Nat) : Int) * (d (b-1) - d 0) :=
    gapSum_scaled d ((b - 1 : Nat) : Int) (b-1)
  have hM : ∀ i, i < b - 1 →
      ((b - 1 : Nat) : Int) * (d (i+1) - d i) = d (b-1) - d 0 := by
    intro i hi
    exact sum_eq_const_each_ge _ (b-1) (d (b-1) - d 0)
      (fun j hj => h j (by omega)) hsum i hi
  refine ⟨d 1 - d 0, fun i hi => ?_⟩
  have e1 := hM 0 (by omega)
  have ei := hM i (by omega)
  have hnz : ((b - 1 : Nat) : Int) ≠ 0 := by omega
  have hdiff : ((b - 1 : Nat) : Int) * ((d (i+1) - d i) - (d 1 - d 0)) = 0 := by
    have e : ((b - 1 : Nat) : Int) * ((d (i+1) - d i) - (d 1 - d 0))
          = ((b - 1 : Nat) : Int) * (d (i+1) - d i) - ((b - 1 : Nat) : Int) * (d 1 - d 0) := by
      rw [Int.mul_sub]
    rw [e, e1, ei]
    omega
  rcases Int.mul_eq_zero.mp hdiff with hz | hz
  · exact absurd hz hnz
  · omega

/-! ### 引理二：精确缝传递（b-2 不可能） -/

/-- 缺陷和引理：Σ_{i<n} (f i - c) = Σ f i - n·c。 -/
theorem sumF_sub (f : Nat → Int) (c : Int) : ∀ n,
    sumF (fun i => f i - c) n = sumF f n - (n : Int) * c := by
  intro n
  induction n with
  | zero =>
    have h2 : ((0 : Nat) : Int) = 0 := by omega
    have h1 : sumF (fun i => f i - c) 0 = 0 := rfl
    rw [h1, h2, Int.zero_mul, Int.sub_zero]
    rfl
  | succ n ih =>
    have hcast : (((n+1 : Nat) : Int)) * c = ((n : Nat) : Int) * c + c := by
      rw [show ((n+1 : Nat) : Int) = (n : Int) + 1 from by omega, Int.add_mul, Int.one_mul]
    have h1 : sumF (fun i => f i - c) (n+1)
            = sumF (fun i => f i - c) n + (f n - c) := rfl
    have h2' : sumF f (n+1) = sumF f n + f n := rfl
    rw [h1, ih, hcast, h2']
    omega

/-- 全零前缀和。 -/
theorem sumF_zero_of_all (f : Nat → Int) : ∀ n,
    (∀ i, i < n → f i = 0) → sumF f n = 0 := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have h1 : sumF f (n+1) = sumF f n + f n := rfl
    have h2 := ih (fun i hi => h i (by omega))
    have h3 := h n (by omega)
    rw [h1, h2, h3]
    omega

/-- **除一个零则和即该元素**：n 项和为零，除 j 外全零，则 f j = 0。 -/
theorem sum_zero_except (f : Nat → Int) : ∀ n j, j < n →
    sumF f n = 0 → (∀ i, i < n → i ≠ j → f i = 0) → f j = 0 := by
  intro n
  induction n with
  | zero => intro j hj _ _; omega
  | succ n ih =>
    intro j hj hsum h
    have h1 : sumF f (n+1) = sumF f n + f n := rfl
    rcases Nat.lt_or_ge j n with hj' | hj'
    · have hn : f n = 0 := h n (by omega) (by omega)
      have h2 := ih j (by omega) (by rw [h1, hn] at hsum; omega)
        (fun i hi hne => h i (by omega) hne)
      rw [h1, hn] at hsum
      omega
    · have hjn : j = n := by omega
      rw [hjn]
      have hall : sumF f n = 0 :=
        sumF_zero_of_all f n (fun i hi => h i (by omega) (by omega))
      rw [h1, hall] at hsum
      omega

/-- **引理二（精确缝传递）**：除第 j 条缝外全部精确，则第 j 条也精确。
推论：恰好 b-2 条精确缝的数码组不存在——若恰有 b-2 条精确，
则恰有一条不精确，与传递矛盾。 -/
theorem exact_seams_trans (b : Nat) (hb : 2 ≤ b) (d : Nat → Int)
    (j : Nat) (hj : j + 1 < b)
    (h : ∀ i, i + 1 < b → i ≠ j →
      ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0) :
    ((b : Int) - 1) * (d (j+1) - d j) = d (b-1) - d 0 := by
  have hb1 : ((b : Int) - 1) = ((b - 1 : Nat) : Int) := by omega
  have hsum0 : sumF (fun i => ((b : Int) - 1) * (d (i+1) - d i) - (d (b-1) - d 0))
      (b-1) = 0 := by
    rw [sumF_sub, hb1, gapSum_scaled d ((b - 1 : Nat) : Int) (b-1)]
    omega
  have hdelta := sum_zero_except
    (fun i => ((b : Int) - 1) * (d (i+1) - d i) - (d (b-1) - d 0))
    (b-1) j (by omega) hsum0
    (fun i hi hne => by have e := h i (by omega) hne; omega)
  omega

/-! ### 与既有定理的对接 -/

/-- 单边定理与 `seam_iff_arith` 一致：无缝方向的单边条件弱于
`Seamless`（后者要求取等），故结论相容且更强。 -/
example (b : Nat) (hb : 2 ≤ b) (d : Nat → Int)
    (h : ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0) :
    ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t :=
  nogap_arith b hb d (fun i hi => by have e := h i hi; omega)
