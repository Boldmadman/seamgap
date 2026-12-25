/-!
# τ0π 命题 VI-1：对偶不变性（18 表穷举实验的 Lean 定理化）

## 背景

一次穷举（2026-11-24）在 S₃ 全部 6 个重命名 × 3 种对偶构造
共 18 张运算表上机器检验，两项预设条款 K1/K2 均通过：

- K1 存活：共轭对偶 6/6 全过群公理，且对偶读法仍是「代表元相加取模 3」；
- K2 存活：朴素对偶与输入对偶各只有 3/6 存活，存活的恰是平移 σ: x ↦ x+d。

本文件把穷举升级为定理：**不枚举 6 个置换，而是对任意双射 σ 证明**。
σ 的双射性由一对互逆函数承载：
`hfg : ∀ x, σ' (σ x) = x`（σ' 是左逆）与 `hf : ∀ y, σ (σ' y) = y`（σ' 是右逆）。

## 主要定理

- `VI_1_conjugate_duality`：对任意双射 σ，共轭对偶
  a ⊕_σ b := σ⁻¹(σ(a) ⊕ σ(b)) 是交换群：结合、幺元 σ⁻¹(0)、
  每元可逆、交换、每元三次归零（含阶 3 生成元 σ⁻¹(τ) ≠ σ⁻¹(0)），
  且对偶读法满足 rep 一致性 rep(σ(a ⊕_σ b)) = (rep(σ a) + rep(σ b)) mod 3。
- `conj_tau_cubed` / `conj_tau_id_iff`：τ 在对偶表下恒有 τ³ = e；
  τ = e 当且仅当 σ(τ) = 0——「生成元角色是不变量，τ 这个名字不是」。
- `naive_translation_of_assoc`：朴素对偶 a ⊕~ b := σ(a ⊕ b) 若满足结合律，
  则 σ 必为平移 σ(x) = x ⊕ σ(0)——「存活者恰为平移」的定理化。
- `in_translation_of_assoc`：输入对偶 a ⊕~ b := σ(a) ⊕ σ(b) 同理。
- `naive_group_of_translation` / `in_group_of_translation`：平移情形的
  健全性——平移对偶确实给出群（幺元分别为 ⊖d 与 d）。
- `naive_neg3_not_assoc` / `in_neg3_not_assoc`：σ = 对合（τ↔π 对调）时
  结合律失效的具体见证——非共轭对偶确实散架。
-/

/-! ## 地基：三态代数（沿用 T0pi_invariants.lean） -/

/-- T0π 三态：0、τ、π。 -/
inductive State3 where
  | zero | tau | pi
  deriving DecidableEq

/-- 三态加法 ⊕：即 F₃ 加法（模 3 剩余类群的加法）。 -/
def oplus : State3 → State3 → State3
  | .zero, .zero => .zero
  | .zero, .tau  => .tau
  | .zero, .pi   => .pi
  | .tau,  .zero => .tau
  | .tau,  .tau  => .pi
  | .tau,  .pi   => .zero
  | .pi,   .zero => .pi
  | .pi,   .tau  => .zero
  | .pi,   .pi   => .tau

/-- 三态到 ℤ 代表元的嵌入：0↦0，τ↦1，π↦2。 -/
def rep : State3 → Int
  | .zero => 0
  | .tau  => 1
  | .pi   => 2

/-- ℤ 层面的模 3 加法。 -/
def tadd (a b : Int) : Int := (a + b) % 3

/-- F₃ 的取负：0↦0，τ↦π，π↦τ。 -/
def neg3 : State3 → State3
  | .zero => .zero
  | .tau  => .pi
  | .pi   => .tau

theorem oplus_zero_left : ∀ a : State3, oplus State3.zero a = a := by
  intro a; cases a <;> rfl

theorem oplus_zero_right : ∀ a : State3, oplus a State3.zero = a := by
  intro a; cases a <;> rfl

theorem oplus_assoc : ∀ a b c : State3, oplus (oplus a b) c = oplus a (oplus b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem oplus_comm : ∀ a b : State3, oplus a b = oplus b a := by
  intro a b; cases a <;> cases b <;> rfl

theorem oplus_neg3_right : ∀ a : State3, oplus a (neg3 a) = State3.zero := by
  intro a; cases a <;> rfl

theorem oplus_neg3_left : ∀ a : State3, oplus (neg3 a) a = State3.zero := by
  intro a; cases a <;> rfl

/-- F₃ 特性：任何元素自加三次归零（右结合形式）。 -/
theorem oplus_triple : ∀ a : State3, oplus a (oplus a a) = State3.zero := by
  intro a; cases a <;> rfl

/-- F₃ 特性：任何元素自加三次归零（左结合形式）。 -/
theorem oplus_triple_left : ∀ a : State3, oplus (oplus a a) a = State3.zero := by
  intro a; rw [oplus_assoc, oplus_triple]

theorem oplus_rep : ∀ a b : State3, rep (oplus a b) = tadd (rep a) (rep b) := by
  intro a b; cases a <;> cases b <;> simp [rep, oplus, tadd]

/-- 双射 σ 的右逆 σ' 存在则 σ 单射。 -/
theorem sigma_injective (σ σ' : State3 → State3) (hfg : ∀ x, σ' (σ x) = x) :
    ∀ x y : State3, σ x = σ y → x = y := by
  intro x y hxy
  have h1 := hfg x
  have h2 := hfg y
  rw [← hxy] at h2
  rw [h1] at h2
  exact h2

/-! ## 第一部分：共轭对偶——对任意双射成群（K1 的定理化） -/

/-- **共轭对偶表**：a ⊕_σ b := σ⁻¹(σ(a) ⊕ σ(b))。 -/
def conjOp (σ σ' : State3 → State3) (a b : State3) : State3 :=
  σ' (oplus (σ a) (σ b))

theorem conj_assoc (σ σ' : State3 → State3) (hf : ∀ y, σ (σ' y) = y) :
    ∀ a b c : State3,
      conjOp σ σ' (conjOp σ σ' a b) c = conjOp σ σ' a (conjOp σ σ' b c) := by
  intro a b c
  unfold conjOp
  simp only [hf, oplus_assoc]

theorem conj_id (σ σ' : State3 → State3) (hfg : ∀ x, σ' (σ x) = x)
    (hf : ∀ y, σ (σ' y) = y) :
    ∀ a : State3,
      conjOp σ σ' (σ' State3.zero) a = a ∧ conjOp σ σ' a (σ' State3.zero) = a := by
  intro a
  constructor
  · unfold conjOp; rw [hf, oplus_zero_left, hfg]
  · unfold conjOp; rw [hf, oplus_zero_right, hfg]

theorem conj_inv (σ σ' : State3 → State3) (_hfg : ∀ x, σ' (σ x) = x)
    (hf : ∀ y, σ (σ' y) = y) :
    ∀ a : State3, conjOp σ σ' a (σ' (neg3 (σ a))) = σ' State3.zero := by
  intro a
  unfold conjOp
  rw [hf, oplus_neg3_right]

theorem conj_comm (σ σ' : State3 → State3) :
    ∀ a b : State3, conjOp σ σ' a b = conjOp σ σ' b a := by
  intro a b
  unfold conjOp
  rw [oplus_comm]

/-- 共轭对偶下任何元素三次归零（F₃ 指数 3 的共轭像）。 -/
theorem conj_cube (σ σ' : State3 → State3) (hf : ∀ y, σ (σ' y) = y) :
    ∀ a : State3, conjOp σ σ' a (conjOp σ σ' a a) = σ' State3.zero := by
  intro a
  unfold conjOp
  rw [hf, oplus_triple]

/-- 共轭对偶下 τ 恒有 τ³ = e——无论 σ 把 τ 重命名成什么。 -/
theorem conj_tau_cubed (σ σ' : State3 → State3) (hf : ∀ y, σ (σ' y) = y) :
    conjOp σ σ' State3.tau (conjOp σ σ' State3.tau State3.tau) = σ' State3.zero :=
  conj_cube σ σ' hf State3.tau

/-- **τ 的名字不是不变量**：对偶表中 τ 成为幺元当且仅当 σ(τ) = 0。
    σ 不动 0 时（6 个重命名中的 4 个）τ 仍是阶 3 生成元；
    σ(τ) = 0 时（2 个）τ 降为阶 1——但阶 3 生成元始终存在
    （`conj_generator`：σ⁻¹(τ) 接棒）。 -/
theorem conj_tau_id_iff (σ σ' : State3 → State3)
    (hfg : ∀ x, σ' (σ x) = x) (hf : ∀ y, σ (σ' y) = y) :
    State3.tau = σ' State3.zero ↔ σ State3.tau = State3.zero := by
  constructor
  · intro h
    rw [h, hf]
  · intro h
    have h1 := hfg State3.tau
    rw [h] at h1
    exact h1.symm

/-- **生成元角色是不变量**：σ⁻¹(τ) 在对偶表中是阶 3 生成元——
    三次归零且非幺元，与 σ 无关。 -/
theorem conj_generator (σ σ' : State3 → State3)
    (_hfg : ∀ x, σ' (σ x) = x) (hf : ∀ y, σ (σ' y) = y) :
    conjOp σ σ' (σ' State3.tau) (conjOp σ σ' (σ' State3.tau) (σ' State3.tau))
      = σ' State3.zero
    ∧ σ' State3.tau ≠ σ' State3.zero := by
  constructor
  · unfold conjOp
    simp only [hf, oplus_triple]
  · intro h
    have h1 := hf State3.tau
    have h2 := hf State3.zero
    rw [h] at h1
    have h3 : State3.tau = State3.zero := h1.symm.trans h2
    exact State3.noConfusion h3

/-- **rep 一致性**：对偶读法仍是「代表元相加取模 3」——
    共轭对偶没有逃出三进制算术。 -/
theorem conj_rep_consistent (σ σ' : State3 → State3) (hf : ∀ y, σ (σ' y) = y) :
    ∀ a b : State3, rep (σ (conjOp σ σ' a b)) = tadd (rep (σ a)) (rep (σ b)) := by
  intro a b
  unfold conjOp
  rw [hf, oplus_rep]

/-- **命题 VI-1（对偶不变性，共轭支）**：对任意双射 σ，
共轭对偶 (State3, ⊕_σ) 是交换群，幺元 σ⁻¹(0)，含阶 3 生成元 σ⁻¹(τ)，
且对偶读法满足 rep 一致性。这是实验 K1 条款「共轭对偶 6/6 全过」的
定理化——对全部双射成立，强于 6 个置换的穷举。 -/
theorem VI_1_conjugate_duality (σ σ' : State3 → State3)
    (hfg : ∀ x, σ' (σ x) = x) (hf : ∀ y, σ (σ' y) = y) :
    (∀ a b c : State3,
        conjOp σ σ' (conjOp σ σ' a b) c = conjOp σ σ' a (conjOp σ σ' b c))
    ∧ (∀ a : State3,
        conjOp σ σ' (σ' State3.zero) a = a ∧ conjOp σ σ' a (σ' State3.zero) = a)
    ∧ (∀ a : State3, ∃ b : State3, conjOp σ σ' a b = σ' State3.zero)
    ∧ (∀ a b : State3, conjOp σ σ' a b = conjOp σ σ' b a)
    ∧ (∀ a : State3, conjOp σ σ' a (conjOp σ σ' a a) = σ' State3.zero)
    ∧ (σ' State3.tau ≠ σ' State3.zero)
    ∧ (∀ a b : State3, rep (σ (conjOp σ σ' a b)) = tadd (rep (σ a)) (rep (σ b))) := by
  refine ⟨conj_assoc σ σ' hf, conj_id σ σ' hfg hf, ?_, conj_comm σ σ',
    conj_cube σ σ' hf, ?_, conj_rep_consistent σ σ' hf⟩
  · intro a
    exact ⟨σ' (neg3 (σ a)), conj_inv σ σ' hfg hf a⟩
  · exact (conj_generator σ σ' hfg hf).2

/-! ## 第二部分：朴素对偶——存活者恰为平移（K2 的定理化） -/

/-- **朴素对偶表**：a ⊕~ b := σ(a ⊕ b)——只翻输出，不共轭输入。 -/
def naiveOp (σ : State3 → State3) (a b : State3) : State3 := σ (oplus a b)

/-- 四元加法重排（朴素对偶结合律的纯 F₃ 代数内核）。 -/
theorem oplus_quad_outer (a b c d : State3) :
    oplus (oplus (oplus (oplus a b) d) c) d = oplus (oplus a (oplus (oplus b c) d)) d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem oplus_neg3_cancel_naive (a d : State3) :
    oplus (oplus a (neg3 d)) d = a := by
  rw [oplus_assoc, oplus_neg3_left, oplus_zero_right]

/-- **必要性**：朴素对偶若满足结合律，则 σ 必为平移 σ(x) = x ⊕ σ(0)。
    证明只用结合律在 b = c = 0 处的实例 + σ 的单射性。 -/
theorem naive_translation_of_assoc (σ σ' : State3 → State3)
    (hfg : ∀ x, σ' (σ x) = x)
    (hassoc : ∀ a b c : State3,
      naiveOp σ (naiveOp σ a b) c = naiveOp σ a (naiveOp σ b c)) :
    ∀ x : State3, σ x = oplus x (σ State3.zero) := by
  intro x
  have key := hassoc x State3.zero State3.zero
  unfold naiveOp at key
  -- key : σ (oplus (σ (oplus x 0)) 0) = σ (oplus x (σ (oplus 0 0)))
  simp only [oplus_zero_right] at key
  -- key : σ (σ x) = σ (oplus x (σ 0))
  have h2 := congrArg σ' key
  rw [hfg, hfg] at h2
  exact h2

/-- **健全性**：σ 为平移时朴素对偶确实是群——结合，幺元 ⊖d。 -/
theorem naive_group_of_translation (σ : State3 → State3) (d : State3)
    (htr : ∀ x : State3, σ x = oplus x d) :
    (∀ a b c : State3,
      naiveOp σ (naiveOp σ a b) c = naiveOp σ a (naiveOp σ b c))
    ∧ (∀ a : State3, naiveOp σ a (neg3 d) = a ∧ naiveOp σ (neg3 d) a = a) := by
  constructor
  · intro a b c
    show σ (oplus (σ (oplus a b)) c) = σ (oplus a (σ (oplus b c)))
    have e1 : σ (oplus a b) = oplus (oplus a b) d := htr _
    have e2 : σ (oplus (oplus (oplus a b) d) c)
        = oplus (oplus (oplus (oplus a b) d) c) d := htr _
    have e3 : σ (oplus b c) = oplus (oplus b c) d := htr _
    have e4 : σ (oplus a (oplus (oplus b c) d))
        = oplus (oplus a (oplus (oplus b c) d)) d := htr _
    rw [e1, e2, e3, e4]
    exact oplus_quad_outer a b c d
  · intro a
    constructor
    · unfold naiveOp
      rw [htr, oplus_neg3_cancel_naive]
    · unfold naiveOp
      rw [htr, oplus_comm (neg3 d) a, oplus_neg3_cancel_naive]

/-- **见证**：σ = 对合（τ↔π 对调，即 neg3）时朴素对偶结合律失效。
    非平移的重命名确实让偷懒的对偶散架。 -/
theorem naive_neg3_not_assoc :
    naiveOp neg3 (naiveOp neg3 State3.zero State3.zero) State3.tau
    ≠ naiveOp neg3 State3.zero (naiveOp neg3 State3.zero State3.tau) := by
  decide

/-! ## 第三部分：输入对偶——存活者同样恰为平移 -/

/-- **输入对偶表**：a ⊕~ b := σ(a) ⊕ σ(b)——只翻输入，不共轭输出。 -/
def inOp (σ : State3 → State3) (a b : State3) : State3 := oplus (σ a) (σ b)

/-- 四元加法重排（输入对偶结合律的纯 F₃ 代数内核）。 -/
theorem in_quad (a b c d : State3) :
    oplus (oplus (oplus (oplus a d) (oplus b d)) d) (oplus c d)
    = oplus (oplus a d) (oplus (oplus (oplus b d) (oplus c d)) d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem oplus_triple_cancel (a d : State3) :
    oplus (oplus a d) (oplus d d) = a := by
  rw [oplus_assoc, oplus_triple, oplus_zero_right]

theorem oplus_triple_cancel_left (a d : State3) :
    oplus (oplus d d) (oplus a d) = a := by
  rw [oplus_comm (oplus d d) (oplus a d), oplus_triple_cancel]

/-- **必要性**：输入对偶若满足结合律，则 σ 必为平移
    σ(x) = x ⊕ (⊖σ(0) ⊕ σ(σ(0)))。证明路线：结合律 →
    代换 a ↦ σ⁻¹(a)、c ↦ σ⁻¹(c) → 取 b = 0、c = 0 → 逐点平移公式。 -/
theorem in_translation_of_assoc (σ σ' : State3 → State3)
    (hf : ∀ y, σ (σ' y) = y)
    (hassoc : ∀ a b c : State3,
      inOp σ (inOp σ a b) c = inOp σ a (inOp σ b c)) :
    ∀ x : State3,
      σ x = oplus x (oplus (neg3 (σ State3.zero)) (σ (σ State3.zero))) := by
  have A' : ∀ a b c : State3,
      oplus (σ (oplus a (σ b))) c = oplus a (σ (oplus (σ b) c)) := by
    intro a b c
    have h1 := hassoc (σ' a) b (σ' c)
    unfold inOp at h1
    simp only [hf] at h1
    exact h1
  have A3 : ∀ a : State3,
      σ (oplus a (σ State3.zero)) = oplus a (σ (σ State3.zero)) := by
    intro a
    have h2 := A' a State3.zero State3.zero
    simp only [oplus_zero_right] at h2
    exact h2
  intro x
  have hx : oplus (oplus x (neg3 (σ State3.zero))) (σ State3.zero) = x := by
    rw [oplus_assoc, oplus_neg3_left, oplus_zero_right]
  calc σ x
      = σ (oplus (oplus x (neg3 (σ State3.zero))) (σ State3.zero)) := by rw [hx]
    _ = oplus (oplus x (neg3 (σ State3.zero))) (σ (σ State3.zero)) := A3 _
    _ = oplus x (oplus (neg3 (σ State3.zero)) (σ (σ State3.zero))) :=
      oplus_assoc _ _ _

/-- **健全性**：σ 为平移时输入对偶确实是群——结合，幺元 d 自身
    （因 3d = 0，故 d = ⊖(2d)）。 -/
theorem in_group_of_translation (σ : State3 → State3) (d : State3)
    (htr : ∀ x : State3, σ x = oplus x d) :
    (∀ a b c : State3,
      inOp σ (inOp σ a b) c = inOp σ a (inOp σ b c))
    ∧ (∀ a : State3, inOp σ a d = a ∧ inOp σ d a = a) := by
  constructor
  · intro a b c
    show oplus (σ (oplus (σ a) (σ b))) (σ c) = oplus (σ a) (σ (oplus (σ b) (σ c)))
    have e1 : σ a = oplus a d := htr a
    have e2 : σ b = oplus b d := htr b
    have e3 : σ c = oplus c d := htr c
    have e4 : σ (oplus (oplus a d) (oplus b d))
        = oplus (oplus (oplus a d) (oplus b d)) d := htr _
    have e5 : σ (oplus (oplus b d) (oplus c d))
        = oplus (oplus (oplus b d) (oplus c d)) d := htr _
    rw [e1, e2, e3, e4, e5]
    exact in_quad a b c d
  · intro a
    constructor
    · unfold inOp
      rw [htr, htr, oplus_triple_cancel]
    · unfold inOp
      rw [htr, htr, oplus_triple_cancel_left]

/-- **见证**：σ = 对合（neg3）时输入对偶结合律同样失效。 -/
theorem in_neg3_not_assoc :
    inOp neg3 (inOp neg3 State3.zero State3.zero) State3.tau
    ≠ inOp neg3 State3.zero (inOp neg3 State3.zero State3.tau) := by
  decide

/-! ## 判读

1. **K1 定理化**：`VI_1_conjugate_duality` 对任意双射 σ 成立——
   共轭对偶不但 6/6 全过群公理，而且对偶读法始终是模 3 算术
   （`conj_rep_consistent`）。对偶不变性从穷举证据升级为定理。
2. **K2 定理化**：`naive_translation_of_assoc` 与
   `in_translation_of_assoc` 钉死——偷懒对偶（只翻一半）要想成群，
   σ 必须是平移；`naive_neg3_not_assoc` / `in_neg3_not_assoc`
   给出非平移情形散架的具体见证。「对偶族 = 共轭轨道 ∪ 平移退化」。
3. **角色 vs 名字**：`conj_generator` 钉死「存在阶 3 生成元」对一切
   双射成立；`conj_tau_id_iff` 钉死 τ 这个名字在对偶下可降为幺元。
   回到最初的 Ω/γ 提议：新符号若接管 0 的位置，继承的是幺元的
   **角色**，不是「0」这个标签。
-/

-- 公理检查：全部定理应为纯构造性证明，不依赖任何经典公理。
#print axioms VI_1_conjugate_duality
#print axioms conj_tau_id_iff
#print axioms naive_translation_of_assoc
#print axioms in_translation_of_assoc
