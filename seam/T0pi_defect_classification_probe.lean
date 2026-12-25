/-!
# τ0π 新候选探针：缺陷向量完全分类 + 最小强制集刻画

来源：Z3 扫描二轮（2026-12-08，scan2.py）两条新候选，双向手推核过。
本文件在纯 core（无 Mathlib）下形式化，承接 T0pi_one_sided_probe.lean 的引理库。

**候选一（缺陷向量完全分类）**：缺陷 δ_i = (b-1)·g_i - M（g_i = d(i+1)-d i，
M = d(b-1)-d 0）。数码组可实现 δ 的充要条件——
- Z（整数数码）：Σδ = 0 **且** 全体 δ_i 模 (b-1) 同余；
- Q（有理数数码）：Σδ = 0 即可（必要性与 Z 共享，充分性不再需要同余）。
Z3 证据：δ=(1,-1,0) 在 Z unsat / Q sat（模型 (0,1/3,0,0)）。

**候选二（最小强制集刻画）**：b-1 条缝中，恰 b-2 条精确即强制全部（等差）；
少于 b-2 不强制——任意指定两条缝 j≠k 不精确，存在非等差数码组使其余
b-3 条缝全部精确。b-2 是精确阈值。

论证（手推）：
- 必要性：Σδ = (b-1)·M - (b-1)·M = 0（telescoping）；δ_i - δ_j = (b-1)(g_i - g_j)。
- Z 充分性：由同余取 k_i = (δ_i - δ_0)/(b-1)，令 g = k，则 Σk = -δ_0
  （对 (b-1)·Σk = Σδ - (b-1)·δ_0 = 0 消去 (b-1)），数码取前缀和。
- Q 充分性：取分子 e = δ 的前缀和、公共分母 c = b-1，则
  (b-1)(e(i+1)-e i) - (e(b-1)-e 0) = (b-1)·δ_i - Σδ = (b-1)·δ_i = c·δ_i。
- 阈值：b-2 条精确 ⟹ 第 b-2 条由 Σδ=0 传递（exact_seams_trans）⟹ 全部精确
  ⟹ 等差（nogap_arith）；反例取 g 在 j 处 +1、k 处 -1、其余 0，M = 0。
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

/-! ### 单边无缝定理（承接上一探针，此处作为阈值正方向的依赖） -/

/-- **单边无缝定理（无缝方向）**：只需 (b-1)·g_i ≤ M 对所有 i，即推出数码等差。 -/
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

/-- **精确缝传递**：除第 j 条缝外全部精确，则第 j 条也精确。 -/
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

/-! ### 本轮新增引理库 -/

/-- 缩放：c·Σ f = Σ (c·f)。 -/
theorem sumF_scale (f : Nat → Int) (c : Int) : ∀ n,
    c * sumF f n = sumF (fun i => c * f i) n := by
  intro n
  induction n with
  | zero =>
    have h1 : sumF f 0 = 0 := rfl
    have h2 : sumF (fun i => c * f i) 0 = 0 := rfl
    rw [h1, h2, Int.mul_zero]
  | succ n ih =>
    have h1 : sumF (fun i => c * f i) (n+1) = sumF (fun i => c * f i) n + c * f n := rfl
    have h2 : sumF f (n+1) = sumF f n + f n := rfl
    rw [h2, Int.mul_add, ih, h1]

/-- 逐点和。 -/
theorem sumF_add (f h : Nat → Int) : ∀ n,
    sumF (fun i => f i + h i) n = sumF f n + sumF h n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : sumF (fun i => f i + h i) (n+1)
            = sumF (fun i => f i + h i) n + (f n + h n) := rfl
    have h2 : sumF f (n+1) = sumF f n + f n := rfl
    have h3 : sumF h (n+1) = sumF h n + h n := rfl
    rw [h1, ih, h2, h3]
    omega

/-- 前缀和逐项相等则和相等。 -/
theorem sumF_congr (f h : Nat → Int) : ∀ n,
    (∀ i, i < n → f i = h i) → sumF f n = sumF h n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro hcon
    have h1 : sumF f (m+1) = sumF f m + f m := rfl
    have h2 : sumF h (m+1) = sumF h m + h m := rfl
    rw [h1, ih (fun i hi => hcon i (by omega)), h2, hcon m (by omega)]

/-- 除 j 外全零则和 = f j。 -/
theorem sumF_eq_of_except (f : Nat → Int) : ∀ n j, j < n →
    (∀ i, i < n → i ≠ j → f i = 0) → sumF f n = f j := by
  intro n
  induction n with
  | zero => intro j hj _; omega
  | succ n ih =>
    intro j hj h
    have h1 : sumF f (n+1) = sumF f n + f n := rfl
    rcases Nat.lt_or_ge j n with hj' | hj'
    · have hfn : f n = 0 := h n (by omega) (by omega)
      rw [h1, hfn]
      have h2 := ih j hj' (fun i hi hne => h i (by omega) hne)
      omega
    · have hjn : j = n := by omega
      rw [hjn]
      have hz : sumF f n = 0 :=
        sumF_zero_of_all f n (fun i hi => h i (by omega) (by omega))
      rw [h1, hz]
      omega

/-- 双尖峰和为零：仅 j、k 两处非零且 g j + g k = 0，则 Σ = 0。 -/
theorem sumF_two_spikes (g : Nat → Int) : ∀ n j k, j < n → k < n → j ≠ k →
    (∀ i, i < n → i ≠ j → i ≠ k → g i = 0) → g j + g k = 0 → sumF g n = 0 := by
  intro n
  induction n with
  | zero => intro j k hj _ _ _ _; omega
  | succ m ih =>
    intro j k hj hk hne hzero hsum
    have h1 : sumF g (m+1) = sumF g m + g m := rfl
    rcases Decidable.em (j = m) with hjm | hjm
    · have hk' : k < m := by omega
      have hrest : sumF g m = g k := sumF_eq_of_except g m k hk'
        (fun i hi hik => hzero i (by omega) (by omega) hik)
      rw [h1, hrest, ← hjm]
      omega
    · rcases Decidable.em (k = m) with hkm | hkm
      · have hj' : j < m := by omega
        have hrest : sumF g m = g j := sumF_eq_of_except g m j hj'
          (fun i hi hij => hzero i (by omega) hij (by omega))
        rw [h1, hrest, ← hkm]
        omega
      · have hgm : g m = 0 := hzero m (by omega) (Ne.symm hjm) (Ne.symm hkm)
        rw [h1, hgm, ih j k (by omega) (by omega) hne
          (fun i hi hij hik => hzero i (by omega) hij hik) hsum]
        omega

/-- 由步长序列 g 生成数码：d 0 = 0，d (n+1) = d n + g n。 -/
def digitsOf (g : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => digitsOf g n + g n

/-- 数码即前缀和。 -/
theorem digitsOf_prefix (g : Nat → Int) : ∀ n, digitsOf g n = sumF g n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : digitsOf g (n+1) = digitsOf g n + g n := rfl
    have h2 : sumF g (n+1) = sumF g n + g n := rfl
    rw [h1, ih, h2]

/-! ### 候选一：缺陷向量完全分类 -/

/-- 第 i 条缝的缺陷：δ_i = (b-1)·(d (i+1) - d i) - (d (b-1) - d 0)。 -/
def Defect (b : Nat) (d : Nat → Int) (i : Nat) : Int :=
  ((b : Int) - 1) * (d (i+1) - d i) - (d (b-1) - d 0)

/-- **必要性一（共享）**：任何数码组的缺陷和为零（telescoping）。 -/
theorem defect_sum_zero (b : Nat) (hb : 2 ≤ b) (d : Nat → Int) :
    sumF (Defect b d) (b-1) = 0 := by
  have hb1 : ((b : Int) - 1) = ((b - 1 : Nat) : Int) := by omega
  have h2 : sumF (Defect b d) (b-1)
      = sumF (fun i => ((b:Int)-1) * (d (i+1) - d i) - (d (b-1) - d 0)) (b-1) := rfl
  rw [h2, sumF_sub, hb1, gapSum_scaled d ((b-1:Nat):Int) (b-1)]
  omega

/-- **必要性二（Z 专属）**：整数数码的缺陷两两模 (b-1) 同余。 -/
theorem defect_cong (b : Nat) (_hb : 2 ≤ b) (d : Nat → Int) (i j : Nat)
    (_hi : i + 1 < b) (_hj : j + 1 < b) :
    (Defect b d i - Defect b d j) % ((b : Int) - 1) = 0 := by
  have e : Defect b d i - Defect b d j
      = ((b : Int) - 1) * ((d (i+1) - d i) - (d (j+1) - d j)) := by
    show ((b:Int)-1)*(d (i+1) - d i) - (d (b-1) - d 0)
        - (((b:Int)-1)*(d (j+1) - d j) - (d (b-1) - d 0))
        = ((b : Int) - 1) * ((d (i+1) - d i) - (d (j+1) - d j))
    rw [Int.mul_sub ((b : Int) - 1) (d (i+1) - d i) (d (j+1) - d j)]
    omega
  rw [e, Int.mul_emod_right]

/-- **Z 充分性构造核**：给定步长 g 满足 (b-1)·g_i = δ_i - δ_0 与 Σδ = 0，
则前缀和数码实现 δ。 -/
theorem realize_aux (b : Nat) (_hb : 2 ≤ b) (δ g : Nat → Int) (c : Int) (hc : c ≠ 0)
    (hc1 : ((b : Int) - 1) = c)
    (hkey : ∀ i, i < b - 1 → c * g i = δ i - δ 0)
    (hsum : sumF δ (b-1) = 0) :
    ∀ i, i + 1 < b → δ i = Defect b (digitsOf g) i := by
  intro i hi
  have hK : sumF g (b-1) = -δ 0 := by
    have h1 : c * sumF g (b-1) = sumF δ (b-1) - ((b-1:Nat):Int) * δ 0 := by
      rw [sumF_scale g c (b-1),
          sumF_congr (fun i => c * g i) (fun i => δ i - δ 0) (b-1) (fun i hi => hkey i hi),
          sumF_sub δ (δ 0) (b-1)]
    rw [hsum, show ((b-1:Nat):Int) = c from by have := hc1; omega] at h1
    have h2 : c * (sumF g (b-1) + δ 0) = 0 := by
      have h3 : c * (sumF g (b-1) + δ 0) = c * sumF g (b-1) + c * δ 0 := Int.mul_add _ _ _
      omega
    rcases Int.mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 hc
    · omega
  have hd0 : digitsOf g 0 = 0 := rfl
  have hdp : digitsOf g (b-1) = sumF g (b-1) := digitsOf_prefix g (b-1)
  have hstep : digitsOf g (i+1) - digitsOf g i = g i := by
    have h5 : digitsOf g (i+1) = digitsOf g i + g i := rfl
    omega
  show δ i = ((b : Int) - 1) * (digitsOf g (i+1) - digitsOf g i)
      - (digitsOf g (b-1) - digitsOf g 0)
  rw [hc1, hstep, hdp, hd0, hK, hkey i (by omega)]
  omega

/-- **Z 充分性**：Σδ = 0 且全体 δ_i 模 (b-1) 同余（与 δ_0 同余即可）
⟹ 存在整数数码组实现 δ。 -/
theorem defect_realize_Z (b : Nat) (hb : 2 ≤ b) (δ : Nat → Int)
    (hsum : sumF δ (b-1) = 0)
    (hcong : ∀ i, i < b - 1 → (δ i - δ 0) % ((b : Int) - 1) = 0) :
    ∃ d : Nat → Int, ∀ i, i + 1 < b → δ i = Defect b d i := by
  refine ⟨digitsOf (fun i => (δ i - δ 0) / ((b : Int) - 1)), ?_⟩
  exact realize_aux b hb δ _ ((b : Int) - 1) (by omega) rfl
    (fun i hi => Int.mul_ediv_cancel_of_emod_eq_zero (hcong i hi)) hsum

/-- **缺陷向量完全分类（Z 版）**：δ 可由整数数码组实现
⟺ Σδ = 0 且 δ 两两模 (b-1) 同余。 -/
theorem defect_classify_Z (b : Nat) (hb : 2 ≤ b) (δ : Nat → Int) :
    (∃ d : Nat → Int, ∀ i, i + 1 < b → δ i = Defect b d i) ↔
    (sumF δ (b-1) = 0 ∧ ∀ i j, i < b - 1 → j < b - 1 →
      (δ i - δ j) % ((b : Int) - 1) = 0) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨?_, fun i j hi hj => ?_⟩
    · rw [sumF_congr δ (Defect b d) (b-1) (fun i hi => hd i (by omega))]
      exact defect_sum_zero b hb d
    · rw [hd i (by omega), hd j (by omega)]
      exact defect_cong b hb d i j (by omega) (by omega)
  · rintro ⟨hsum, hcong⟩
    exact defect_realize_Z b hb δ hsum (fun i hi => hcong i 0 hi (by omega))

/-- **Q 充分性**：Σδ = 0 ⟹ 存在有理数数码组实现 δ
（公共分母编码：分子 e、分母 c ≠ 0，缺陷按 c·δ_i 匹配）。 -/
theorem defect_realize_Q (b : Nat) (hb : 2 ≤ b) (δ : Nat → Int)
    (hsum : sumF δ (b-1) = 0) :
    ∃ (e : Nat → Int) (c : Int), c ≠ 0 ∧
      ∀ i, i + 1 < b → ((b : Int) - 1) * (e (i+1) - e i) - (e (b-1) - e 0) = c * δ i := by
  refine ⟨digitsOf δ, (b : Int) - 1, by omega, fun i hi => ?_⟩
  have hdp : digitsOf δ (b-1) = sumF δ (b-1) := digitsOf_prefix δ (b-1)
  have hd0 : digitsOf δ 0 = 0 := rfl
  have hstep : digitsOf δ (i+1) - digitsOf δ i = δ i := by
    have h5 : digitsOf δ (i+1) = digitsOf δ i + δ i := rfl
    omega
  rw [hstep, hdp, hsum, hd0]
  omega

/-! ### 候选二：最小强制集刻画（b-2 是精确阈值） -/

/-- **阈值正方向**：恰 b-2 条精确缝（除 j 外全部）即强制等差。 -/
theorem b_minus_2_forces_arith (b : Nat) (hb : 2 ≤ b) (d : Nat → Int) (j : Nat)
    (hj : j + 1 < b)
    (h : ∀ i, i + 1 < b → i ≠ j →
      ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0) :
    ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t := by
  have htrans : ((b : Int) - 1) * (d (j+1) - d j) = d (b-1) - d 0 :=
    exact_seams_trans b hb d j hj h
  have hall : ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0 := by
    intro i hi
    rcases Decidable.em (i = j) with rfl | hne
    · exact htrans
    · exact h i hi hne
  exact nogap_arith b hb d (fun i hi => by have e := hall i hi; omega)

/-- 双尖峰步长：j 处 +1、k 处 -1、其余 0。 -/
def spike2 (j k : Nat) : Nat → Int
  | i => if i = j then (1 : Int) else if i = k then -(1 : Int) else 0

/-- **阈值负方向（反例）**：任意指定两条缝 j ≠ k 不精确，存在非等差数码组
使其余全部精确——少于 b-2 条精确缝不强制。 -/
theorem two_defects_realize (b : Nat) (hb : 3 ≤ b) (j k : Nat)
    (hj : j + 1 < b) (hk : k + 1 < b) (hne : j ≠ k) :
    ∃ d : Nat → Int,
      (∀ i, i + 1 < b → i ≠ j → i ≠ k →
        ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0) ∧
      ((b : Int) - 1) * (d (j+1) - d j) ≠ d (b-1) - d 0 ∧
      ((b : Int) - 1) * (d (k+1) - d k) ≠ d (b-1) - d 0 := by
  have hz : sumF (spike2 j k) (b-1) = 0 :=
    sumF_two_spikes (spike2 j k) (b-1) j k (by omega) (by omega) hne
      (fun i _ hij hik => by simp [spike2, hij, hik])
      (by have e1 : spike2 j k j = 1 := by simp [spike2]
          have e2 : spike2 j k k = -1 := by simp [spike2, Ne.symm hne]
          omega)
  have hd0 : digitsOf (spike2 j k) 0 = 0 := rfl
  have hdp : digitsOf (spike2 j k) (b-1) = sumF (spike2 j k) (b-1) :=
    digitsOf_prefix _ (b-1)
  have hM : digitsOf (spike2 j k) (b-1) - digitsOf (spike2 j k) 0 = 0 := by
    rw [hdp, hd0, hz]
    omega
  have hstep : ∀ i, digitsOf (spike2 j k) (i+1) - digitsOf (spike2 j k) i
      = spike2 j k i := by
    intro i
    have h5 : digitsOf (spike2 j k) (i+1) = digitsOf (spike2 j k) i + spike2 j k i := rfl
    omega
  refine ⟨digitsOf (spike2 j k), ?_, ?_, ?_⟩
  · intro i hi hij hik
    rw [hstep i, hM]
    have hgi : spike2 j k i = 0 := by simp [spike2, hij, hik]
    rw [hgi]
    omega
  · rw [hstep j, hM]
    have hgj : spike2 j k j = 1 := by simp [spike2]
    rw [hgj]
    omega
  · rw [hstep k, hM]
    have hgk : spike2 j k k = -1 := by simp [spike2, Ne.symm hne]
    rw [hgk]
    omega

/-! ### 与既有定理的对接 -/

/-- 反例数码组确非等差：spike2 构造的步长在 j、k 两处取 1 与 -1，
不可能恒等于同一 t——与 b_minus_2_forces_arith 的正方向合起来，
「最小强制集 = b-2」的刻画完整。 -/
example (b : Nat) (_hb : 3 ≤ b) (j k : Nat)
    (hj : j + 1 < b) (hk : k + 1 < b) (hne : j ≠ k) :
    ¬ ∃ t : Int, ∀ i, i + 1 < b →
      digitsOf (spike2 j k) (i+1) = digitsOf (spike2 j k) i + t := by
  rintro ⟨t, ht⟩
  have hj2 : spike2 j k j = t := by
    have h1 := ht j hj
    have hstep : digitsOf (spike2 j k) (j+1) - digitsOf (spike2 j k) j = spike2 j k j := by
      have h5 : digitsOf (spike2 j k) (j+1) = digitsOf (spike2 j k) j + spike2 j k j := rfl
      omega
    omega
  have hk2 : spike2 j k k = t := by
    have h1 := ht k hk
    have hstep : digitsOf (spike2 j k) (k+1) - digitsOf (spike2 j k) k = spike2 j k k := by
      have h5 : digitsOf (spike2 j k) (k+1) = digitsOf (spike2 j k) k + spike2 j k k := rfl
      omega
    omega
  have e1 : spike2 j k j = 1 := by simp [spike2]
  have e2 : spike2 j k k = -1 := by simp [spike2, Ne.symm hne]
  omega
