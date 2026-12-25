/-!
# T0pi 永久 gap 判据探针（R2 第二轮 L¹ 对接的 Lean 化）

纯 core Lean 4.36，无 Mathlib，预计零 sorry。
纯 core 无 Finset，层谱用 `List Nat` 编码（元素顺序即构造顺序）。

数学内容（β = p/q，1 ≤ q ≤ p，即 1 ≤ β ≤ …）：
  层谱 D_N = {Σ_{i=0}^{N} a_i β^i : a_i ∈ {0,1}}，分子编码 Dnum p q N ⊆ ℕ，
  元素 s 对应谱值 s / q^N。递归对应第 N+1 位数码 a_{N+1} ∈ {0,1}：
    Dnum 0 = [0,1]；Dnum (N+1) = q·Dnum N ++ (q·Dnum N + p^{N+1})。

定理：
  T1 Dnum_mono      值集嵌套：m ≤ N → s/q^m ∈ D_m → (s·q^{N-m})/q^N ∈ D_N
  T2 D_stable       核心稳定性引理：N ≤ m 且 t/q^m < β^{N+1} 时，
                    t ∈ Dnum(m) ↔ t = s·q^{m-N}, s ∈ Dnum(N)
                    （D_m ∩ [0, β^{N+1}) = D_N ∩ [0, β^{N+1}) 的分子形式）
  T3 permanent_gap  永久 gap：u < v，开区间 (u/q^N, v/q^N) 与 D_N 无交，
                    且 v/q^N ≤ β^{N+1}（v·q < p^{N+1}）
                    → 该区间是无穷谱 ∪_m D_m 的永久 gap（任何层都不落入）
  T4 two_mem        β=2 对照：t ∈ Dnum(2,1,N) ↔ t < 2^{N+1}，
                    且 (2^{N+1}-2, 2^{N+1}-1) 对每个 N 都是永久 gap
                    （宽度 1、位置 → ∞，即 L¹(2)=1 的探针形态）
  T5 具体实例：β=3/2，N=2 层 [0,4,6,10,9,13,15,19]（权重 4,6,9 的子集和），
     gap (0,4)（v·q = 8 < 27 = 3³）为永久 gap；数值抽查 5 ∉ Dnum(3,2,3)。
-/

/-- 层谱分子集（List 编码，顺序为构造顺序）。 -/
def Dnum (p q : Nat) : Nat → List Nat
  | 0 => [0, 1]
  | N + 1 =>
      (Dnum p q N).map (· * q) ++
        (Dnum p q N).map (fun s => s * q + p ^ (N + 1))

/-! ### 基础引理 -/

theorem pow_succ_l (q k : Nat) : q ^ (k + 1) = q ^ k * q := by
  have h : q ^ (k + 1) = q ^ (1 + k) := by rw [Nat.add_comm]
  rw [h, Nat.pow_add, Nat.pow_one, Nat.mul_comm]

theorem lt_of_mul_lt_right {q a b : Nat} (h : a * q < b * q) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exfalso
    have h' : b * q ≤ a * q := Nat.mul_le_mul_right q hge
    exact absurd (Nat.lt_of_lt_of_le h h') (Nat.lt_irrefl _)

theorem mul_lt_mul_right_nat {a b c : Nat} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  have h2 : (a + 1) * c ≤ b * c := Nat.mul_le_mul_right c h
  have h3 : a * c + c = (a + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
  calc a * c < a * c + c := Nat.lt_add_of_pos_right hc
    _ = (a + 1) * c := h3
    _ ≤ b * c := h2

theorem one_le_powq (q : Nat) (hq : 1 ≤ q) : ∀ m, 1 ≤ q ^ m := by
  intro m
  induction m with
  | zero => exact Nat.le_refl _
  | succ n ihn =>
    have h1 : q * 1 ≤ q * q ^ n := Nat.mul_le_mul_left q ihn
    rw [pow_succ_l, Nat.mul_comm]
    have h0 : (1:Nat) ≤ q * 1 := by rw [Nat.mul_one]; exact hq
    exact Nat.le_trans h0 h1

theorem pow_posq (q : Nat) (hq : 1 ≤ q) : ∀ m, 0 < q ^ m := fun m =>
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_powq q hq m)

theorem pow_cross_le (p q N k : Nat) (hpq : q ≤ p) (h : N ≤ k) :
    p ^ (N + 1) * q ^ (k + 1) ≤ p ^ (k + 1) * q ^ (N + 1) := by
  have h1 : p ^ (k + 1) = p ^ (N + 1) * p ^ (k - N) := by
    have he : k + 1 = N + 1 + (k - N) := by omega
    rw [he, Nat.pow_add]
  have h2 : q ^ (k + 1) = q ^ (N + 1) * q ^ (k - N) := by
    have he : k + 1 = N + 1 + (k - N) := by omega
    rw [he, Nat.pow_add]
  have h3 : q ^ (k - N) ≤ p ^ (k - N) := Nat.pow_le_pow_left hpq _
  calc p ^ (N + 1) * q ^ (k + 1)
      = p ^ (N + 1) * (q ^ (N + 1) * q ^ (k - N)) := by rw [h2]
    _ = p ^ (N + 1) * (q ^ (k - N) * q ^ (N + 1)) :=
        by rw [Nat.mul_comm (q ^ (N + 1)) (q ^ (k - N))]
    _ ≤ p ^ (N + 1) * (p ^ (k - N) * q ^ (N + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = (p ^ (N + 1) * p ^ (k - N)) * q ^ (N + 1) := (Nat.mul_assoc _ _ _).symm
    _ = p ^ (k + 1) * q ^ (N + 1) := by rw [h1]

/-! ### T1 值集嵌套 -/

theorem Dnum_mono (p q : Nat) :
    ∀ (N m s : Nat), m ≤ N → s ∈ Dnum p q m → s * q ^ (N - m) ∈ Dnum p q N := by
  intro N
  induction N with
  | zero =>
    intro m s hm hs
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    exact hs
  | succ n ih =>
    intro m s hm hs
    rcases Nat.eq_or_lt_of_le hm with rfl | hmn
    · simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      exact hs
    · have hle : m ≤ n := by omega
      have h1 := ih m s hle hs
      have he : s * q ^ (n + 1 - m) = s * q ^ (n - m) * q := by
        have hq2 : n + 1 - m = (n - m) + 1 := by omega
        rw [hq2, pow_succ_l q (n - m), Nat.mul_assoc]
      rw [he]
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem h1))

/-! ### T2 核心稳定性引理 -/

theorem D_stable (p q : Nat) (_hq : 1 ≤ q) (hpq : q ≤ p) :
    ∀ (m N : Nat), N ≤ m → ∀ t : Nat,
      t * q ^ (N + 1) < p ^ (N + 1) * q ^ m →
      (t ∈ Dnum p q m ↔ ∃ s ∈ Dnum p q N, s * q ^ (m - N) = t) := by
  intro m
  induction m with
  | zero =>
    intro N hN t ht
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    constructor
    · exact fun h => ⟨t, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  | succ k ih =>
    intro N hN t ht
    rcases Nat.eq_or_lt_of_le hN with rfl | hNk
    · -- N = k+1：平凡
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
      constructor
      · exact fun h => ⟨t, h, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
    · -- N ≤ k：用归纳假设
      have hNle : N ≤ k := by omega
      rw [Dnum]
      simp only [List.mem_append, List.mem_map]
      constructor
      · -- 正向：t = u·q 走下移；t = u·q + p^{k+1} 被阈值排除
        rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · -- 阈值换层：u·q^{N+1} < p^{N+1}·q^k
          have hth : u * q ^ (N + 1) < p ^ (N + 1) * q ^ k := by
            have e1 : u * q * q ^ (N + 1) = u * q ^ (N + 1) * q := by
              simp only [Nat.mul_comm, Nat.mul_assoc]
            have e2 : p ^ (N + 1) * q ^ (k + 1) = p ^ (N + 1) * q ^ k * q := by
              rw [pow_succ_l q k, Nat.mul_assoc]
            rw [e1, e2] at ht
            exact lt_of_mul_lt_right ht
          obtain ⟨s, hs, hst⟩ := (ih N hNle u hth).mp hu
          refine ⟨s, hs, ?_⟩
          -- s·q^{k+1-N} = u·q = t
          have he : k + 1 - N = (k - N) + 1 := by omega
          rw [he, pow_succ_l q (k - N), ← hst, Nat.mul_assoc]
        · -- 第二支：值 ≥ β^{k+1} ≥ β^{N+1}，与阈值矛盾
          exfalso
          have hA : p ^ (k + 1) * q ^ (N + 1) ≤ (u * q + p ^ (k + 1)) * q ^ (N + 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          have hB := pow_cross_le p q N k hpq hNle
          -- ht : t·q^{N+1} < p^{N+1}·q^{k+1}
          exact absurd (Nat.le_trans hB hA) (Nat.not_le.mpr ht)
      · -- 反向：Dnum N 经 Dnum_mono 上移后落在第一支
        rintro ⟨s, hs, hst⟩
        have hu : s * q ^ (k - N) ∈ Dnum p q k := Dnum_mono p q k N s hNle hs
        refine Or.inl ⟨s * q ^ (k - N), hu, ?_⟩
        have he : k + 1 - N = (k - N) + 1 := by omega
        rw [he, pow_succ_l q (k - N)] at hst
        rw [Nat.mul_assoc]
        exact hst

/-! ### T3 永久 gap -/

theorem permanent_gap (p q : Nat) (hq : 1 ≤ q) (hpq : q ≤ p)
    (N u v : Nat) (_huv : u < v)
    (hgap : ∀ t ∈ Dnum p q N, ¬ (u < t ∧ t < v))
    (hbelow : v * q < p ^ (N + 1)) :
    ∀ (m t : Nat), u * q ^ m < t * q ^ N → t * q ^ N < v * q ^ m → t ∉ Dnum p q m := by
  have hqpos : 0 < q := Nat.lt_of_lt_of_le Nat.zero_lt_one hq
  intro m t h1 h2 hmem
  rcases Nat.le_total N m with h | h
  · -- N ≤ m：稳定性 + 归纳层无交
    have hbelow2 : t * q ^ (N + 1) < p ^ (N + 1) * q ^ m := by
      have hqmpos : 0 < q ^ m := pow_posq q hq m
      have e1 : t * q ^ (N + 1) = t * q ^ N * q := by
        rw [pow_succ_l q N, Nat.mul_assoc]
      have e2 : v * q ^ (m + 1) = v * q ^ m * q := by
        rw [pow_succ_l q m, Nat.mul_assoc]
      calc t * q ^ (N + 1) = t * q ^ N * q := e1
        _ < v * q ^ m * q := mul_lt_mul_right_nat h2 hqpos
        _ = v * q ^ (m + 1) := e2.symm
        _ = v * q * q ^ m := by
            simp only [pow_succ_l, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
        _ < p ^ (N + 1) * q ^ m := mul_lt_mul_right_nat hbelow hqmpos
    obtain ⟨s, hs, hst⟩ := (D_stable p q hq hpq m N h t hbelow2).mp hmem
    -- s·q^m = t·q^N
    have hsqm : s * q ^ m = t * q ^ N := by
      have he : (m - N) + N = m := by omega
      have hpowsplit : q ^ m = q ^ (m - N) * q ^ N := by
        rw [← Nat.pow_add, he]
      rw [hpowsplit, ← Nat.mul_assoc, hst]
    have hus : u < s := by
      refine lt_of_mul_lt_right (q := q ^ m) ?_
      rw [hsqm]; exact h1
    have hsv : s < v := by
      refine lt_of_mul_lt_right (q := q ^ m) ?_
      rw [hsqm]; exact h2
    exact hgap s hs ⟨hus, hsv⟩
  · -- m ≤ N：单调性 + 归纳层无交
    have hmono := Dnum_mono p q N m t h hmem
    have hposN : 0 < q ^ (N - m) := pow_posq q hq (N - m)
    have he' : m + (N - m) = N := by omega
    have hu : u < t * q ^ (N - m) := by
      refine lt_of_mul_lt_right (q := q ^ N) ?_
      -- u·q^N < (t·q^{N-m})·q^N
      have e1 : u * q ^ m * q ^ (N - m) = u * q ^ N := by
        rw [Nat.mul_assoc, ← Nat.pow_add, he']
      have e2 : t * q ^ N * q ^ (N - m) = t * q ^ (N - m) * q ^ N := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      calc u * q ^ N = u * q ^ m * q ^ (N - m) := e1.symm
        _ < t * q ^ N * q ^ (N - m) := mul_lt_mul_right_nat h1 hposN
        _ = t * q ^ (N - m) * q ^ N := e2
    have hv : t * q ^ (N - m) < v := by
      refine lt_of_mul_lt_right (q := q ^ N) ?_
      -- (t·q^{N-m})·q^N < v·q^N
      have e2 : t * q ^ N * q ^ (N - m) = t * q ^ (N - m) * q ^ N := by
        simp only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      have e3 : v * q ^ m * q ^ (N - m) = v * q ^ N := by
        rw [Nat.mul_assoc, ← Nat.pow_add, he']
      calc t * q ^ (N - m) * q ^ N = t * q ^ N * q ^ (N - m) := e2.symm
        _ < v * q ^ m * q ^ (N - m) := mul_lt_mul_right_nat h2 hposN
        _ = v * q ^ N := e3
    exact hgap _ hmono ⟨hu, hv⟩

/-! ### T4 β=2 对照 -/

theorem two_le_pow_two (N : Nat) : 2 ≤ 2 ^ (N + 1) := by
  have h1 : 1 ≤ 2 ^ N := one_le_powq 2 (by omega) N
  have h2 : 2 * 1 ≤ 2 * 2 ^ N := Nat.mul_le_mul_left 2 h1
  rw [Nat.mul_one] at h2
  rw [pow_succ_l 2 N, Nat.mul_comm]
  exact h2

theorem two_mem : ∀ (N t : Nat), t ∈ Dnum 2 1 N ↔ t < 2 ^ (N + 1) := by
  intro N
  induction N with
  | zero =>
    intro t
    have h2 : 2 ^ (0 + 1) = 2 := by decide
    simp only [Dnum, List.mem_cons, List.not_mem_nil, h2]
    constructor
    · rintro (rfl | rfl | h)
      · exact Nat.zero_lt_two
      · exact Nat.succ_lt_succ Nat.zero_lt_one
      · exact absurd h (by simp)
    · intro h
      rcases Nat.lt_or_ge t 1 with h1 | h1
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
  | succ n ih =>
    intro t
    have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [pow_succ_l 2 (n + 1), Nat.mul_two]
    rw [Dnum, hpow]
    simp only [List.mem_append, List.mem_map, Nat.mul_one, ih]
    constructor
    · rintro (h | h2)
      · obtain ⟨s, hs, hst⟩ := h
        subst hst
        omega
      · obtain ⟨s, hs, hst⟩ := h2
        subst hst
        omega
    · intro h
      rcases Nat.lt_or_ge t (2 ^ (n + 1)) with h1 | h1
      · exact Or.inl ⟨t, h1, rfl⟩
      · exact Or.inr ⟨t - 2 ^ (n + 1), by omega, by omega⟩

/-- β=2：宽度 1 的 gap 在任意高度永久存在（L¹(2)=1 的探针形态）。 -/
theorem two_permanent_gap (N : Nat) :
    ∀ (m t : Nat), (2 ^ (N + 1) - 2) * 1 ^ m < t * 1 ^ N →
      t * 1 ^ N < (2 ^ (N + 1) - 1) * 1 ^ m → t ∉ Dnum 2 1 m := by
  have hX := two_le_pow_two N
  refine permanent_gap 2 1 (by omega) (by omega) N (2 ^ (N + 1) - 2) (2 ^ (N + 1) - 1)
    (by omega) ?_ (by omega)
  intro t ht
  have h2 := (two_mem N t).mp ht
  omega

/-! ### T5 具体实例：β = 3/2 -/

/-- β=3/2 第 2 层：权重 4,6,9 的子集和（List 构造顺序）。 -/
theorem Dnum_3_2_2 : Dnum 3 2 2 = [0, 4, 6, 10, 9, 13, 15, 19] := by decide

/-- β=3/2：gap (0, 4)（v·q = 8 < 27 = 3³）是永久 gap。 -/
theorem gap_3_2_permanent :
    ∀ (m t : Nat), (0:Nat) * 2 ^ m < t * 2 ^ 2 → t * 2 ^ 2 < 4 * 2 ^ m → t ∉ Dnum 3 2 m := by
  refine permanent_gap 3 2 (by omega) (by omega) 2 0 4 (by omega) ?_ (by decide)
  intro t ht
  rw [Dnum_3_2_2] at ht
  simp only [List.mem_cons, List.not_mem_nil] at ht
  rintro ⟨h1, h2⟩
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- 数值抽查：5 在第 3 层仍未落入（与永久 gap 一致）。 -/
example : (5:Nat) ∉ Dnum 3 2 3 := by decide

/-- 数值抽查：编码正确性（10 = 4+6, 13 = 4+9, 19 = 4+6+9）。 -/
example : (10:Nat) ∈ Dnum 3 2 2 := by decide
example : (13:Nat) ∈ Dnum 3 2 2 := by decide
example : (19:Nat) ∈ Dnum 3 2 2 := by decide

#print axioms Dnum_mono
#print axioms D_stable
#print axioms permanent_gap
#print axioms two_mem
#print axioms two_permanent_gap
#print axioms gap_3_2_permanent
