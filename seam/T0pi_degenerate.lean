/-!
# τ0π 缝隙公式线：退化情形测试（纯 Lean 4 core，零依赖）

对应审查清单第 9 项（退化情形测试）：对边界情况逐一验证
主定理要么明确不适用、要么结论依然成立。每条 `example` 编译通过即测试通过。

覆盖的退化情形：
1. b = 1：无缝与等差两侧均为空真（主定理平凡成立）；
2. b = 2：任意两个数码都无缝且等差（单缝恒精确相接）；
3. 常值数码（公差 t = 0）：M = 0，每缝 = 0，无缝成立；
4. 递减等差（公差 t < 0）：形式化陈述下无缝成立——
   论文的 Δ > 0 假设在有序数码下自动满足，形式化陈述更一般；
5. 命题 III-a 的两侧失效：v = 1 留缝、v = 3 重叠（v = 2 唯一）；
6. b = 3、数码 {0, 1, v}：v = 2 无缝，v = 1、v = 3 不无缝。
-/

/-- 无缝条件（与 T0pi_general_b.lean 逐字一致）。 -/
def Seamless (b : Nat) (d : Nat → Int) : Prop :=
  ∀ i, i + 1 < b → ((b : Int) - 1) * (d (i+1) - d i) = d (b-1) - d 0

/-- 数码等差（与 T0pi_general_b.lean 逐字一致）。 -/
def Arith (b : Nat) (d : Nat → Int) : Prop :=
  ∃ t : Int, ∀ i, i + 1 < b → d (i+1) = d i + t

/-! ### 1. b = 1：两侧空真 -/

/-- b = 1 时不存在相邻数码对，无缝与等差均为空真。 -/
example (d : Nat → Int) : Seamless 1 d ∧ Arith 1 d := by
  constructor
  · intro i hi; omega
  · exact ⟨0, fun i hi => absurd hi (by omega)⟩

/-! ### 2. b = 2：任意数码对都无缝且等差 -/

/-- b = 2 时唯一的一缝条件 (b-1)·(d1 - d0) = d1 - d0 恒等式成立。 -/
example (d : Nat → Int) : Seamless 2 d ∧ Arith 2 d := by
  refine ⟨fun i hi => ?_, ⟨d 1 - d 0, fun i hi => ?_⟩⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    show ((2 : Int) - 1) * (d 1 - d 0) = d 1 - d 0
    omega
  · have hi0 : i = 0 := by omega
    subst hi0
    show d 1 = d 0 + (d 1 - d 0)
    omega

/-! ### 3. 常值数码：公差 t = 0 -/

/-- 常值数码列：M = 0，每缝 = 0，无缝成立；等差（t = 0）成立。 -/
example (b : Nat) (c : Int) : Seamless b (fun _ => c) ∧ Arith b (fun _ => c) := by
  constructor
  · intro i hi
    show ((b : Int) - 1) * (c - c) = c - c
    omega
  · exact ⟨0, fun i hi => by show c = c + 0; omega⟩

/-! ### 4. 递减等差：公差 t < 0 -/

/-- 数码 {2, 1, 0}（公差 -1）：形式化陈述下无缝成立。
论文的 Δ > 0 在有序数码假设下自动满足；形式化陈述不含有序性，更一般。 -/
example : Seamless 3 (fun i => (2 : Int) - i) := by
  intro i hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · show ((3 : Int) - 1) * (1 - 2) = 0 - 2
    omega
  · show ((3 : Int) - 1) * (0 - 1) = 0 - 2
    omega

/-- 同列等差（t = -1）。 -/
example : Arith 3 (fun i => (2 : Int) - i) := by
  refine ⟨-1, fun i hi => ?_⟩
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · show (2 : Int) - 1 = 2 + -1
    omega
  · show (2 : Int) - 2 = 1 + -1
    omega

/-! ### 5. 命题 III-a 的两侧失效（v = 2 唯一） -/

/-- 区间与无缝/不重叠定义（与 T0pi_IIIa.lean 逐字一致，端点 ×6 缩放）。 -/
def Sealed (a b : Int × Int) : Prop := a.2 ≥ b.1
def Nonoverlap (a b : Int × Int) : Prop := a.2 ≤ b.1
def I0 (v : Int) : Int × Int := (0, v)
def I1 (v : Int) : Int × Int := (2, 2 + v)
def Iv (v : Int) : Int × Int := (2 * v, 3 * v)

/-- v = 1：I₀ 与 I₁ 之间留缝（覆盖失效的「散」方向）。 -/
example : ¬ Sealed (I0 1) (I1 1) := by
  unfold Sealed I0 I1; omega

/-- v = 3：I₀ 与 I₁ 重叠（覆盖失效的「挤」方向）。 -/
example : ¬ Nonoverlap (I0 3) (I1 3) := by
  unfold Nonoverlap I0 I1; omega

/-- v = 2：四条件全部成立（健全性）。 -/
example : Sealed (I0 2) (I1 2) ∧ Sealed (I1 2) (Iv 2)
    ∧ Nonoverlap (I0 2) (I1 2) ∧ Nonoverlap (I1 2) (Iv 2) := by
  unfold Sealed Nonoverlap I0 I1 Iv
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### 6. b = 3、数码 {0, 1, v}：v = 2 唯一 -/

/-- v = 2（标准三进制 {0,1,2}）：无缝成立。 -/
example : Seamless 3 (fun i => (i : Int)) := by
  intro i hi
  have hi01 : i = 0 ∨ i = 1 := by omega
  rcases hi01 with rfl | rfl
  · show ((3 : Int) - 1) * (1 - 0) = 2 - 0
    omega
  · show ((3 : Int) - 1) * (2 - 1) = 2 - 0
    omega

/-- v = 1（数码 {0,1,1}）：不无缝（第二缝 2·(1-1) = 0 ≠ M = 1）。 -/
example : ¬ Seamless 3 (fun i => if i = 0 then (0 : Int) else 1) := by
  intro h
  have h1 := h 1 (by omega)
  simp at h1

/-- v = 3（数码 {0,1,3}）：不无缝（第一缝 2·(1-0) = 2 ≠ M = 3）。 -/
example : ¬ Seamless 3 (fun i => if i = 2 then (3 : Int) else i) := by
  intro h
  have h1 := h 0 (by omega)
  simp at h1
