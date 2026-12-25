/-!
# T0π 五不变量：v = 2 钉死后的 Lean 体检

## 地基：命题 III-a（已机器验证，2026-11-24）

第一部分原样引入 III-a 的区间覆盖证明（详见 T0pi_IIIa.lean），
并把其结论钉成常量 `v_star = 2`：此后所有证明不再携带自由变量 v。

## 本文件新证

- **I-1 封闭性**：ℤ 层面 `tadd a b = (a+b) % 3` 把 {0,1,2} 映回 {0,1,2}（omega）；
  三态层面 `oplus` 按定义封闭，且与 ℤ 层面运算一致。
- **II-1 可逆性**：每个态存在唯一逆元（九格逐点验证）；
  循环性：τ 的阶为 3（τ⊕τ⊕τ = 0 且 τ ≠ 0），即 (S,⊕,0) 为三阶循环群。
- **V-a 熵换底不变性**：H_b := S / log b（S 为自然熵）。
  core 无 Real.log，以 ℚ 承载换底代数——log 值为抽象参数，
  恒等式 H₃ = H₂ / log₂3 归结为纯域代数（log₂3 := l3/l2）。
  这正是草案的判词：V-a 的价值不在证明难度，在把「语法信息层面
  三进制不比二进制多装一比特」钉成定理。

## 不入 Lean 的两条（状态备注）

- **IV-1 稳定性猜想**：在 2026-11-24 的数值检验中未获支持（A 臂对 D1
  死循环 p=0.0012、切换尖峰 p<0.0001）。其反例是经验性的（具体模型上的
  发散观测），不是形式化构造，故不进 Lean；如未来给出抽象反例
  （无洞字母表 + 收缩步长 + 发散分布的可执行实例），可再行形式化。
- **V-b 语义信息守恒**：缺可操作的语义信息度量，命题尚不可写，
  保持未形式化。
-/

/-! ## 第一部分：地基 III-a（v = 2 唯一性） -/

/-- 区间用端点对表示：`(left, right)`。 -/
abbrev Interval := Int × Int

/-- 区间 a 与 b **无缝**：a 的右端不低于 b 的左端。 -/
def Sealed (a b : Interval) : Prop := a.2 ≥ b.1

/-- 区间 a 与 b **不重叠**：a 的右端不超过 b 的左端。 -/
def Nonoverlap (a b : Interval) : Prop := a.2 ≤ b.1

/-- 第一层迭代区间（端点 ×6 缩放）：首位数码 0。 -/
def I0 (v : Int) : Interval := (0, v)

/-- 第一层迭代区间（端点 ×6 缩放）：首位数码 1。 -/
def I1 (v : Int) : Interval := (2, 2 + v)

/-- 第一层迭代区间（端点 ×6 缩放）：首位数码 v。 -/
def Iv (v : Int) : Interval := (2 * v, 3 * v)

/-- **命题 III-a（模型内唯一性）**：无缝 + 不重叠夹出 v = 2。 -/
theorem third_digit_unique (v : Int)
    (h_seam_lo  : Sealed (I0 v) (I1 v))
    (_h_seam_hi : Sealed (I1 v) (Iv v))
    (h_nolap_lo : Nonoverlap (I0 v) (I1 v))
    (_h_nolap_hi : Nonoverlap (I1 v) (Iv v)) :
    v = 2 := by
  unfold Sealed Nonoverlap I0 I1 Iv at *
  exact Int.le_antisymm h_nolap_lo h_seam_lo

/-- v = 2 时覆盖条件确实成立（健全性）。 -/
theorem cover_holds_at_two :
    Sealed (I0 2) (I1 2) ∧ Sealed (I1 2) (Iv 2)
    ∧ Nonoverlap (I0 2) (I1 2) ∧ Nonoverlap (I1 2) (Iv 2) := by
  unfold Sealed Nonoverlap I0 I1 Iv
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- 覆盖条件成立当且仅当 v = 2（双向重述）。 -/
theorem cover_iff_two (v : Int) :
    (Sealed (I0 v) (I1 v) ∧ Nonoverlap (I0 v) (I1 v)) ↔ v = 2 := by
  constructor
  · intro h
    unfold Sealed Nonoverlap I0 I1 at h
    omega
  · intro h; subst h
    unfold Sealed Nonoverlap I0 I1
    exact ⟨by omega, by omega⟩

/-! ### 钉死 v = 2 -/

/-- **v⋆ = 2**：由 III-a 钉死的唯一合法取值。后续证明以它为常量。 -/
def v_star : Int := 2

/-- v⋆ 合法：覆盖条件在 v⋆ 处成立。 -/
theorem v_star_legal :
    Sealed (I0 v_star) (I1 v_star) ∧ Sealed (I1 v_star) (Iv v_star)
    ∧ Nonoverlap (I0 v_star) (I1 v_star) ∧ Nonoverlap (I1 v_star) (Iv v_star) :=
  cover_holds_at_two

/-- v⋆ 唯一：任何满足第一接缝覆盖条件的 v 都等于 v⋆。
    这是「钉死」的精确含义——后续证明中 v 不再是自由变量。 -/
theorem v_star_only (v : Int)
    (h1 : Sealed (I0 v) (I1 v)) (h2 : Nonoverlap (I0 v) (I1 v)) :
    v = v_star :=
  (cover_iff_two v).1 ⟨h1, h2⟩

/-! ## 第二部分：T0π 三态代数（I-1 封闭、II-1 可逆） -/

/-- T0π 三态：0、τ、π（沿用三份推演文档收敛的定义）。 -/
inductive State3 where
  | zero | tau | pi

/-- 三态加法 ⊕：即 F₃ 加法（模 3 剩余类环的加法群）。 -/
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

/-- ℤ 层面的三进制加法：模 3 余数。 -/
def tadd (a b : Int) : Int := (a + b) % 3

/-! ### 命题 I-1：封闭性 -/

/-- **I-1（ℤ 层面）**：{0,1,2} 对模 3 加法封闭。
    乘 3 的余数落回 [0, 3)，对 [0,2] 内的输入即落回 [0,2]。 -/
theorem tadd_closed (a b : Int)
    (_ha : 0 ≤ a ∧ a ≤ 2) (_hb : 0 ≤ b ∧ b ≤ 2) :
    0 ≤ tadd a b ∧ tadd a b ≤ 2 := by
  unfold tadd
  omega

/-- **I-1（三态层面）**：⊕ 按定义封闭——值域就是 State3 本身。
    这里把它与 ℤ 层面对接：⊕ 恰是「代表元相加取模 3」。 -/
theorem oplus_rep : ∀ a b : State3, rep (oplus a b) = tadd (rep a) (rep b) := by
  intro a b
  cases a <;> cases b <;> simp [rep, oplus, tadd]

/-! ### 命题 II-1：可逆性 -/

/-- **II-1**：每个态存在唯一逆元。0 的逆是 0，τ 的逆是 π，π 的逆是 τ；
    唯一性由运算表逐行验证。（core 无 ∃! 记号，拆成存在 + 唯一合取。） -/
theorem inv_exists_unique : ∀ a : State3,
    ∃ b : State3, oplus a b = State3.zero
      ∧ ∀ c : State3, oplus a c = State3.zero → c = b := by
  intro a
  cases a with
  | zero =>
    exact ⟨.zero, rfl, by
      intro c hc
      cases c with
      | zero => rfl
      | tau => simp [oplus] at hc
      | pi => simp [oplus] at hc⟩
  | tau =>
    exact ⟨.pi, rfl, by
      intro c hc
      cases c with
      | zero => simp [oplus] at hc
      | tau => simp [oplus] at hc
      | pi => rfl⟩
  | pi =>
    exact ⟨.tau, rfl, by
      intro c hc
      cases c with
      | zero => simp [oplus] at hc
      | tau => rfl
      | pi => simp [oplus] at hc⟩

/-- **II-1 强化**：循环性——τ 的阶为 3。τ⊕τ⊕τ = 0 且 τ ≠ 0，
    故 τ 生成的子群含全部三态，(S, ⊕, 0) 为三阶循环群。
    （与 ℤ/3 的同构由「三阶循环群彼此同构」给出，core 无 ℤ/3 环，
    循环性即其全部群论内容。） -/
theorem tau_order_three :
    oplus State3.tau (oplus State3.tau State3.tau) = State3.zero
    ∧ ¬(State3.tau = State3.zero) := by
  refine ⟨rfl, ?_⟩
  intro h
  exact State3.noConfusion h

/-! ## 第三部分：V-a 熵换底不变性 -/

/-! core 无 Real.log（ℝ 在 core 中连域实例都没有），故以 ℚ 承载换底代数：
    log 值为抽象参数 l2 = log 2、l3 = log 3，换底关系体现在
    log₂3 := l3 / l2 的定义里。恒等式的证明是纯域代数——
    这与草案判词一致：V-a 平凡，价值在划界。 -/

/-- 逆元引理：(a·b⁻¹)⁻¹ = b·a⁻¹（a、b ≠ 0）。 -/
theorem rat_inv_mul_inv (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b⁻¹)⁻¹ = b * a⁻¹ := by
  have hprod : (a * b⁻¹) * (b * a⁻¹) = 1 := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc b⁻¹ b a⁻¹, Rat.inv_mul_cancel b hb,
        Rat.one_mul, Rat.mul_comm a a⁻¹, Rat.inv_mul_cancel a ha]
  have hx : a * b⁻¹ ≠ 0 := by
    intro hzero
    have h1 : (a * b⁻¹) * b = a := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel b hb, Rat.mul_one]
    rw [hzero, Rat.zero_mul] at h1
    exact ha h1.symm
  calc (a * b⁻¹)⁻¹
      = (a * b⁻¹)⁻¹ * 1 := (Rat.mul_one _).symm
    _ = (a * b⁻¹)⁻¹ * ((a * b⁻¹) * (b * a⁻¹)) := by rw [hprod]
    _ = ((a * b⁻¹)⁻¹ * (a * b⁻¹)) * (b * a⁻¹) := (Rat.mul_assoc _ _ _).symm
    _ = 1 * (b * a⁻¹) := by rw [Rat.inv_mul_cancel (a * b⁻¹) hx]
    _ = b * a⁻¹ := Rat.one_mul _

/-- **命题 V-a（换底恒等式）**：设 S 为同一分布的自然熵
    S = -Σ pᵢ·ln pᵢ，H_b := S / log b 为 b 底熵。
    则 H₃ = H₂ / log₂3，其中 log₂3 := l3 / l2。
    编码双射下信息量不变——底只贡献一个常数因子。 -/
theorem entropy_change_of_base (S l2 l3 : Rat) (h2 : l2 ≠ 0) (h3 : l3 ≠ 0) :
    S / l3 = (S / l2) / (l3 / l2) := by
  simp only [Rat.div_def]
  rw [rat_inv_mul_inv l3 l2 h3 h2]
  rw [Rat.mul_assoc, ← Rat.mul_assoc l2⁻¹ l2 l3⁻¹,
      Rat.inv_mul_cancel l2 h2, Rat.one_mul]

/-! ## 状态备注（不入 Lean）

- IV-1 稳定性猜想：在 2026-11-24 的数值检验中未获支持（Wilcoxon 检验，
  双侧 α=0.05；A 对 D1 死循环 p=0.0012、切换尖峰 p<0.0001）。
  反例为经验性的，非形式化构造。
- V-b 语义信息守恒：缺可操作度量，未形式化。
- III-b 模型无关唯一性：已证伪（反例：平衡三进制 {−1,0,+1}），
  反例即墓碑，无需 Lean。
-/
