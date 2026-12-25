/-!
# τ0π 一般基 b 无缝⟺等差定理（缝隙和论证，修正定义版）

论文草稿（缝隙公式 / 基 b 无缝⟺等差）定义 2.2 的区间右端点有误：
I_i = [d_i/b, (d_i+M)/b] 应为 I_i = [d_i/b, d_i/b + M/(b(b-1))]——
尾项和上界 M·Σ_{n≥2} b⁻ⁿ = M/(b(b-1))，非 M/b（论文公式仅 b=2 凑巧成立）。

本文件在整数消分母口径下形式化修正后的主定理：

- 数码 d 0 … d (b-1) ∈ Int（基 b ≥ 2），M = d (b-1) - d 0；
- 修正后区间（×b 缩放）：I_i = [d i, d i + M/(b-1)]；
- 无缝（相邻区间精确相接）×(b-1) 消分母即 `Seamless`：
  (b-1)·(d (i+1) - d i) = M 对所有 i+1 < b。

主定理 `seam_iff_arith`：无缝 ⟺ 数码等差。
- 必要性：所有缝被同一条件 (b-1)·g_i = M 钉死，g_i 两两相等（b-1 ≠ 0）——
  这补上了原论文「d_{i+1}-d_i ≤ M 推出线性分布」缺失的一步；
- 充分性：等差时 M = (b-1)·t（telescoping），每缝精确归零。

配套：
- `seam_iff_touch`：接缝条件 ⟺ 缩放区间端点相接（钉死修正定义的来源）；
- `arith_seamless`：标准等差数码满足无缝（健全性）；
- `third_digit_seam`：b=3、数码 {0,1,v} 时无缝 ⟺ v=2，与 T0pi_IIIa.lean 一致。
-/

/-- **telescoping 引理**：若数码从第 0 步到第 n-1 步每步加 t，
则 d n = d 0 + n·t。 -/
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

/-- **无缝条件（修正定义 2.2，整数消分母口径）**。
修正后区间（×b 缩放）：I_i = [d i, d i + M/(b-1)]，M = d (b-1) - d 0。
I_i 右端与 I_{i+1} 左端精确相接，×(b-1) 消分母即本条件。 -/
def Seamless (b : Nat) (d : Nat → Int) : Prop :=
  ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0

/-- **数码等差**：存在公差 t，相邻数码每步加 t。 -/
def Arith (b : Nat) (d : Nat → Int) : Prop :=
  ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t

/-- **接缝条件 ⟺ 缩放区间端点相接**。
钉死修正定义的来源：I_i 右端 = I_{i+1} 左端
（×b(b-1) 缩放后 (b-1)·d i + M = (b-1)·d (i+1)）当且仅当无缝条件。 -/
theorem seam_iff_touch (b : Nat) (d : Nat → Int) (i : Nat) :
    (((b : Int) - 1) * d i + (d (b-1) - d 0) = ((b : Int) - 1) * d (i+1))
      ↔ (((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0) := by
  constructor
  · intro h
    have e : ((b : Int) - 1) * (d (i+1) - d i)
        = ((b : Int) - 1) * d (i+1) - ((b : Int) - 1) * d i := by
      rw [Int.mul_sub]
    rw [e]
    omega
  · intro h
    have e : ((b : Int) - 1) * d (i+1)
        = ((b : Int) - 1) * (d (i+1) - d i) + ((b : Int) - 1) * d i := by
      rw [Int.mul_sub]
      omega
    rw [e]
    omega

/-! ### 主定理：无缝 ⟺ 等差 -/

/-- **一般基 b 无缝⟺等差定理（修正定义版）**。
基 b ≥ 2、数码 d 0 … d (b-1) ∈ Int：修正后区间族无缝
（相邻区间精确相接）当且仅当数码等差。

必要性（缝隙和论证的修正版）：每缝被同一条件 (b-1)·g_i = M 钉死，
b-1 ≠ 0 故 g_i 两两相等——原论文「d_{i+1}-d_i ≤ M 可严格推导出线性分布」
的界太弱推不出线性，修正定义下等式条件直接给出。
充分性：等差时 M = (b-1)·t（telescoping），每缝精确归零。 -/
theorem seam_iff_arith (b : Nat) (hb : 2 ≤ b) (d : Nat → Int) :
    Seamless b d ↔ Arith b d := by
  constructor
  · -- 必要性：无缝 ⟹ 等差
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

/-! ### 健全性：标准等差数码满足无缝 -/

/-- 标准等差数码（每步加 t）满足修正定义的无缝条件：
此时区间族精确铺满 [0, (b-1)·t]（×b(b-1) 缩放），
即吸引子是 [0, M/(b-1)]（标准进制即 [0,1]），不是 [0, ∞)。 -/
theorem arith_seamless (b : Nat) (d : Nat → Int) (t : Int)
    (h : ∀ i, d (i+1) = d i + t) :
    Seamless b d := by
  intro i hi
  have hgap : d (i+1) - d i = t := by rw [h i]; omega
  have hterm : d (b-1) = d 0 + ((b-1 : Nat) : Int) * t :=
    arith_term d t (b-1) (fun j _ => h j)
  have hb1 : ((b-1 : Nat) : Int) = (b : Int) - 1 := by omega
  rw [hgap, hterm, hb1]
  omega

/-! ### 与命题 III-a 的对接 -/

/-- **III-a 对接**：b = 3、数码 {0, 1, v}（d 0 = 0, d 1 = 1, d 2 = v）时，
无缝 ⟺ v = 2。第一缝 2·(1-0) = v 与第二缝 2·(v-1) = v 同时钉死 v = 2，
与 T0pi_IIIa.lean 的 `cover_iff_two` 夹逼结论一致。 -/
theorem third_digit_seam (d : Nat → Int) (v : Int)
    (hd0 : d 0 = 0) (hd1 : d 1 = 1) (hd2 : d 2 = v) :
    (∀ i, i + 1 < 3 → ((3 : Int) - 1) * (d (i+1) - d i) = d 2 - d 0) ↔ v = 2 := by
  constructor
  · intro h
    have h0 := h 0 (by omega)
    simp [hd0, hd1, hd2] at h0
    omega
  · intro hv
    subst hv
    intro i hi
    have his : i = 0 ∨ i = 1 := by omega
    rcases his with rfl | rfl
    · simp [hd0, hd1, hd2]
    · simp [hd0, hd1, hd2]
