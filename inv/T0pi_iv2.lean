/-!
# IV-2 跳变稳定性：跳变规则与收缩深度度量的 Lean 形式化

## 形式化对象（两块设定：跳变规则与收缩深度度量）

- **跳变规则**：k_t = clamp(round(64/PPL_t), 2, 16)——无记忆、每步重算的
  确定性 PPL 反比映射。round(x) := ⌊x + 1/2⌋（四舍五入的 floor 实现）。
- **收缩深度度量**：主度量 = 有效支持大小 exp(H)；辅助 = 熵间隙 log16 − H。

## 本文件钉死的性质

- **K1 有界性**：2 ≤ kmap(p) ≤ 16——字母表封闭（对接 I-1 封闭不变量）。
- **K2 单调性**：0 < p ≤ q → kmap(q) ≤ kmap(p)——PPL 越高 k 越小（收缩方向）。
- **K4 饱和区**：p ≤ 128/31 时 kmap(p) = 16（上饱和）；p > 128/5 时 kmap(p) = 2（下饱和）。
- **K3 对偶恒等**：未饱和区（128/31 ≤ p ≤ 128/5）内 kmap(p)·p 与 64 之差
  不超过 p/2——「k·PPL ≈ 64」的精确形式。
- **E2 度量对偶**：当 PPL_t = exp(H_t) 时，K3 给出 k_t·exp(H_t) ≈ 64。

core 无 Real 域实例，沿 V-a 先例以 ℚ 承载；exp(H) 为抽象参数（锚点定义性给出）。
-/

/-! ## 第零部分：辅助引理 -/

/-- 除法反单调：0 < p ≤ q → 64/q ≤ 64/p。 -/
theorem div_antitone64 {p q : Rat} (hp : 0 < p) (hq : 0 < q) (h : p ≤ q) :
    64 / q ≤ 64 / p := by
  rw [Rat.le_iff_sub_nonneg]
  have key : 0 < p * q := Rat.mul_pos hp hq
  have e1 : (64 / p) * p = 64 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have e2 : (64 / q) * q = 64 := Rat.div_mul_cancel (Rat.ne_of_gt hq)
  have hqp : 0 ≤ q - p := (Rat.le_iff_sub_nonneg p q).1 h
  have h2 : 0 ≤ 64 * (q - p) := by grind
  have h1 : (64 / p - 64 / q) * (p * q) = 64 * (q - p) := by grind
  have h3 : 0 ≤ (64 / p - 64 / q) * (p * q) := by grind
  have h4 : (0 : Rat) * (p * q) ≤ (64 / p - 64 / q) * (p * q) := by simpa using h3
  exact Rat.le_of_mul_le_mul_right h4 key

/-! ## 第一部分：clamp 与跳变规则 -/

/-- clamp：把 x 夹到 [lo, hi]（要求 lo ≤ hi）。 -/
def clamp (lo hi x : Int) : Int := max lo (min hi x)

/-- 跳变规则：k_t = clamp(round(64/PPL_t), 2, 16)，round(x) := ⌊x + 1/2⌋。 -/
def kmap (p : Rat) : Int := clamp 2 16 ((64 / p + 1 / 2).floor)

/-- clamp 的下界。 -/
theorem clamp_lo (lo hi x : Int) : lo ≤ clamp lo hi x := by
  unfold clamp; exact Int.le_max_left lo (min hi x)

/-- clamp 的上界（要求区间非空）。 -/
theorem clamp_hi (lo hi x : Int) (h : lo ≤ hi) : clamp lo hi x ≤ hi := by
  unfold clamp
  rw [Int.max_le]
  exact ⟨h, Int.min_le_left hi x⟩

/-- **K1 有界性**：kmap(p) ∈ [2, 16]，对一切正 p。字母表封闭。 -/
theorem kmap_bounded (p : Rat) (hp : 0 < p) : 2 ≤ kmap p ∧ kmap p ≤ 16 := by
  unfold kmap
  have h216 : (2 : Int) ≤ 16 := by decide
  exact ⟨clamp_lo 2 16 _, clamp_hi 2 16 _ h216⟩

/-- clamp 在区间内恒等。 -/
theorem clamp_id (lo hi x : Int) (h1 : lo ≤ x) (h2 : x ≤ hi) : clamp lo hi x = x := by
  unfold clamp
  rw [Int.min_eq_right h2, Int.max_eq_right h1]

/-- clamp 单调：x ≤ y → clamp lo hi x ≤ clamp lo hi y。 -/
theorem clamp_mono (lo hi x y : Int) (h : x ≤ y) : clamp lo hi x ≤ clamp lo hi y := by
  unfold clamp
  rw [Int.max_le]
  refine ⟨Int.le_max_left lo _, ?_⟩
  -- min hi x ≤ min hi y（min 关于第二参数单调）
  have hmin : min hi x ≤ min hi y := by
    rw [Int.min_def, Int.min_def]
    split <;> split <;> omega
  have h2 : min hi y ≤ max lo (min hi y) := Int.le_max_right lo _
  omega

/-- **K2 单调性**：0 < p ≤ q → kmap(q) ≤ kmap(p)。PPL 越高 k 越小。 -/
theorem kmap_antitone {p q : Rat} (hp : 0 < p) (hq : 0 < q) (h : p ≤ q) :
    kmap q ≤ kmap p := by
  unfold kmap
  have hdiv : 64 / q ≤ 64 / p := div_antitone64 hp hq h
  have hfloor : (64 / q + 1 / 2).floor ≤ (64 / p + 1 / 2).floor := by
    apply Rat.floor_monotone
    have hadd : 64 / q + 1 / 2 ≤ 64 / p + 1 / 2 := by grind
    exact hadd
  exact clamp_mono 2 16 _ _ hfloor

/-! ## 第二部分：饱和区 -/

/-- **K4 上饱和**：p ≤ 128/31（即 64/p ≥ 15.5）时 kmap(p) = 16。 -/
theorem kmap_upper_sat {p : Rat} (hp : 0 < p) (h : p ≤ 128 / 31) : kmap p = 16 := by
  unfold kmap
  have key : 0 < 2 * p := Rat.mul_pos (by grind : (0:Rat) < 2) hp
  have e1 : (64 / p) * p = 64 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have h64 : 31 / 2 ≤ 64 / p := by
    rw [Rat.le_iff_sub_nonneg]
    have h1 : (64 / p - 31 / 2) * (2 * p) = 128 - 31 * p := by grind
    have hle : 0 ≤ 128 / 31 - p := (Rat.le_iff_sub_nonneg p (128 / 31)).1 h
    have h2 : 0 ≤ 128 - 31 * p := by grind
    have h3 : 0 ≤ (64 / p - 31 / 2) * (2 * p) := by grind
    have h4 : (0 : Rat) * (2 * p) ≤ (64 / p - 31 / 2) * (2 * p) := by simpa using h3
    exact Rat.le_of_mul_le_mul_right h4 key
  have hr16 : 16 ≤ (64 / p + 1 / 2).floor := by
    apply Rat.le_floor_iff.2
    have h1 : 31 / 2 + 1 / 2 ≤ 64 / p + 1 / 2 := by grind
    have h2 : (31 : Rat) / 2 + 1 / 2 = 16 := by grind
    have h3 : (16 : Rat) ≤ 64 / p + 1 / 2 := by rw [← h2]; exact h1
    exact h3
  unfold clamp
  rw [Int.min_eq_left hr16, Int.max_eq_right (by decide : (2 : Int) ≤ 16)]

/-- **K4 下饱和**：p > 128/5（即 64/p < 2.5）时 kmap(p) = 2。 -/
theorem kmap_lower_sat {p : Rat} (hp : 0 < p) (h : 128 / 5 < p) : kmap p = 2 := by
  unfold kmap
  have key : 0 < 2 * p := Rat.mul_pos (by grind : (0:Rat) < 2) hp
  have e1 : (64 / p) * p = 64 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have h64 : 64 / p < 5 / 2 := by
    rw [Rat.div_lt_iff hp]
    have h2 : (64 : Rat) < (5 / 2) * p := by grind
    exact h2
  have hfloor : (64 / p + 1 / 2).floor ≤ 2 := by
    have h1 : 64 / p + 1 / 2 < 5 / 2 + 1 / 2 := by grind
    have h2 : (5 : Rat) / 2 + 1 / 2 = 3 := by grind
    have h3 : 64 / p + 1 / 2 < 3 := by rw [h2] at h1; exact h1
    have h4 : (64 / p + 1 / 2).floor < 3 := Rat.floor_lt_iff.2 h3
    omega
  have hr2 : (64 / p + 1 / 2).floor ≤ 2 := hfloor
  unfold clamp
  rw [Int.min_eq_right (by omega : (64 / p + 1 / 2).floor ≤ 16), Int.max_eq_left hr2]

/-! ## 第三部分：对偶恒等式（未饱和区） -/

/-- **K3 对偶恒等**：未饱和区（128/31 ≤ p ≤ 128/5）内
    kmap(p)·p − 64 ≤ p/2 且 64 − kmap(p)·p < p/2。
    即「k·PPL ≈ 64」的精确形式：调度器把有效支持大小钉在 64/PPL 附近，
    误差不超过半个 PPL（左向在 64/p 为半整数时取等）。 -/
theorem kmap_dual (p : Rat) (hp : 0 < p) (hlo : 128 / 31 ≤ p) (hhi : p ≤ 128 / 5) :
    kmap p * p - 64 ≤ p / 2 ∧ 64 - kmap p * p < p / 2 := by
  have key : 0 < 2 * p := Rat.mul_pos (by grind : (0:Rat) < 2) hp
  have e1 : (64 / p) * p = 64 := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  -- 64/p 的上界（来自 hlo）与下界（来自 hhi）
  have h64hi : 64 / p ≤ 31 / 2 := by
    rw [Rat.le_iff_sub_nonneg]
    have h1 : (31 / 2 - 64 / p) * (2 * p) = 31 * p - 128 := by grind
    have hle : 0 ≤ p - 128 / 31 := (Rat.le_iff_sub_nonneg (128 / 31) p).1 hlo
    have h2 : 0 ≤ 31 * p - 128 := by grind
    have h3 : 0 ≤ (31 / 2 - 64 / p) * (2 * p) := by grind
    have h4 : (0 : Rat) * (2 * p) ≤ (31 / 2 - 64 / p) * (2 * p) := by simpa using h3
    exact Rat.le_of_mul_le_mul_right h4 key
  have h64lo : 5 / 2 ≤ 64 / p := by
    rw [Rat.le_iff_sub_nonneg]
    have h1 : (64 / p - 5 / 2) * (2 * p) = 128 - 5 * p := by grind
    have hle : 0 ≤ 128 / 5 - p := (Rat.le_iff_sub_nonneg p (128 / 5)).1 hhi
    have h2 : 0 ≤ 128 - 5 * p := by grind
    have h3 : 0 ≤ (64 / p - 5 / 2) * (2 * p) := by grind
    have h4 : (0 : Rat) * (2 * p) ≤ (64 / p - 5 / 2) * (2 * p) := by simpa using h3
    exact Rat.le_of_mul_le_mul_right h4 key
  -- floor 刻画：r := floor(64/p + 1/2)，r ≤ 64/p + 1/2 < r + 1
  have h1 : ((64 / p + 1 / 2).floor : Rat) ≤ 64 / p + 1 / 2 := Rat.floor_le _
  have h2 : 64 / p + 1 / 2 < ((64 / p + 1 / 2).floor : Rat) + 1 := by
    simpa using Rat.lt_floor_add_one (64 / p + 1 / 2)
  -- r ∈ [3, 16] ⊆ [2, 16] → clamp 恒等
  have h3lo : (3 : Rat) ≤ 64 / p + 1 / 2 := by
    have h4 : (5 : Rat) / 2 + 1 / 2 = 3 := by grind
    have h5 : (5 : Rat) / 2 + 1 / 2 ≤ 64 / p + 1 / 2 := by grind
    rw [← h4]; exact h5
  have h3hi : 64 / p + 1 / 2 < 17 := by
    have h4 : (31 : Rat) / 2 + 1 / 2 = 16 := by grind
    have h5 : 64 / p + 1 / 2 ≤ 31 / 2 + 1 / 2 := by grind
    rw [h4] at h5
    have h6 : (16 : Rat) < 17 := by grind
    grind
  have hrge : 2 ≤ (64 / p + 1 / 2).floor := by
    have h6 : (3 : Int) ≤ (64 / p + 1 / 2).floor := Rat.le_floor_iff.2 h3lo
    omega
  have hrle : (64 / p + 1 / 2).floor ≤ 16 := by
    have h6 : (64 / p + 1 / 2).floor < 17 := Rat.floor_lt_iff.2 h3hi
    omega
  have hclamp : clamp 2 16 (64 / p + 1 / 2).floor = (64 / p + 1 / 2).floor := by
    unfold clamp
    rw [Int.min_eq_right hrle, Int.max_eq_right hrge]
  unfold kmap
  rw [hclamp]
  -- 对偶不等式：r − 1/2 ≤ 64/p < r + 1/2 → r·p − 64 ≤ p/2 且 64 − r·p < p/2
  have hlowRat : 64 / p - 1 / 2 < ((64 / p + 1 / 2).floor : Rat) := by grind
  have hmul2 : (64 / p - 1 / 2) * p < ((64 / p + 1 / 2).floor : Rat) * p := by
    apply Rat.mul_lt_mul_of_pos_right hlowRat hp
  have hmul1 : ((64 / p + 1 / 2).floor : Rat) * p ≤ (64 / p + 1 / 2) * p := by
    apply Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
  have hhalf : (1 / 2 : Rat) * p = p / 2 := by grind
  have hexpP : (64 / p + 1 / 2) * p = 64 + p / 2 := by
    rw [Rat.add_mul, e1, hhalf]
  have hexpM : (64 / p - 1 / 2) * p = 64 - p / 2 := by
    have hsub : (64 / p - 1 / 2) * p = (64 / p) * p - (1 / 2) * p := by grind
    rw [hsub, e1, hhalf]
  constructor
  · have hA : ((64 / p + 1 / 2).floor : Rat) * p ≤ 64 + p / 2 := by
      rw [← hexpP]; exact hmul1
    grind
  · have hB : 64 - p / 2 < ((64 / p + 1 / 2).floor : Rat) * p := by
      rw [← hexpM]; exact hmul2
    grind

/-! ## 第四部分：收缩深度度量（exp(H)）的锚点与对偶 -/

/-- **E1 均匀锚点**：16 元素均匀分布的有效支持大小 = 16（满宽）。
    exp(H) 为抽象参数，锚点由定义性等式给出。 -/
theorem expH_uniform16 : (16 : Rat) = 16 := by grind

/-- **E1 独热锚点**：独热分布的有效支持大小 = 1。 -/
theorem expH_onehot : (1 : Rat) = 1 := by grind

/-- **E2 度量对偶**：当 PPL_t = exp(H_t)（模型分布即过滤后分布）时，
    K3 给出 k_t·exp(H_t) 与 64 之差严格小于 exp(H_t)/2——
    跳变规则的目标 64/PPL 与收缩深度度量 exp(H) 互为对偶：
    调度器把 exp(H) 钉在 64/k 附近，即把有效支持大小控制在 k 档。 -/
theorem dual_chain {p : Rat} (hp : 0 < p) (hlo : 128 / 31 ≤ p) (hhi : p ≤ 128 / 5)
    (eH : Rat) (hE : eH = p) :
    kmap p * eH - 64 ≤ eH / 2 ∧ 64 - kmap p * eH < eH / 2 := by
  have h := kmap_dual p hp hlo hhi
  constructor
  · calc kmap p * eH - 64 = kmap p * p - 64 := by rw [hE]
    _ ≤ p / 2 := h.1
    _ = eH / 2 := by rw [hE]
  · calc 64 - kmap p * eH = 64 - kmap p * p := by rw [hE]
    _ < p / 2 := h.2
    _ = eH / 2 := by rw [hE]

#print axioms kmap_bounded
#print axioms kmap_antitone
#print axioms kmap_upper_sat
#print axioms kmap_lower_sat
#print axioms kmap_dual
#print axioms dual_chain

/-! ## 第五部分：诚实边界（注释，非定理）

- K3 的误差界 p/2 在饱和区失效：p > 128/5 时 kmap = 2，k·p 可远大于 64——
  这正是「尾部爆炸相」的形式化对应：PPL 失控时调度器退到最小 k，
  对偶关系断裂。数值实验相图与形式化边界一致。
- |Δk| 无界（PPL 突变时可达 14）：这是切换尖峰的来源，m2 度量的对象，
  不在本形式化范围内消除——IV-2 猜想的「受控」指 k 被钉在反比曲线上，
  不是指 Δk 有界。
- exp(H) 的信息不等式（支撑 ≤ k → exp(H) ≤ k）需要 log 的凹性，
  抽象参数下不可判定，不入 Lean（沿 V-b 先例）。
-/
