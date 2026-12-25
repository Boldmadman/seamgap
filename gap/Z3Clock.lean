/- Z₃ 时钟模型 · 有限群骨架（Lean 侧）
   纯 core Lean 4.36.0，无外部依赖。
   内容：Z/3 加法群公理（结合、交换、单位元、负元）、
   中心对称（abelian）、生成元 g=1 的阶恰为 3。
   用途：最小可计算格的有限群骨架，供后续承载标度律陈述。 -/

namespace Z3Clock

/-- 载体：Z/3 的三个元素（Fin 3） -/
def E : Type := Fin 3

@[inherit_doc] notation "𝕫" => E

def add (a b : 𝕫) : 𝕫 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

infixl:65 " ⊕₃ " => add

def zero : 𝕫 := ⟨0, by omega⟩

notation "𝟘" => zero

def neg (a : 𝕫) : 𝕫 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩

prefix:75 "⊖₃" => neg

theorem val_add (a b : 𝕫) : (a ⊕₃ b).val = (a.val + b.val) % 3 := rfl

theorem ext {a b : 𝕫} (h : a.val = b.val) : a = b := Fin.ext h

/-- 结合律 -/
theorem add_assoc (a b c : 𝕫) : (a ⊕₃ b) ⊕₃ c = a ⊕₃ (b ⊕₃ c) := by
  apply ext
  show ((a.val + b.val) % 3 + c.val) % 3 = (a.val + (b.val + c.val) % 3) % 3
  omega

/-- 交换律：Z₃ 的中心对称性 -/
theorem add_comm (a b : 𝕫) : a ⊕₃ b = b ⊕₃ a := by
  apply ext
  show (a.val + b.val) % 3 = (b.val + a.val) % 3
  omega

/-- 右单位元 -/
theorem add_zero (a : 𝕫) : a ⊕₃ 𝟘 = a := by
  apply ext
  show (a.val + 0) % 3 = a.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]

/-- 左单位元 -/
theorem zero_add (a : 𝕫) : 𝟘 ⊕₃ a = a := by
  apply ext
  show (0 + a.val) % 3 = a.val
  rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]

/-- 负元：⊖₃a ⊕₃ a = 𝟘 -/
theorem add_neg (a : 𝕫) : ⊖₃a ⊕₃ a = 𝟘 := by
  apply ext
  show ((3 - a.val) % 3 + a.val) % 3 = 0
  have : a.val < 3 := a.isLt
  omega

/-- 生成元 g = 1 -/
def g : 𝕫 := ⟨1, by omega⟩

theorem g_sq_val : (g ⊕₃ g).val = 2 := by
  show (1 + 1) % 3 = 2
  omega

theorem g_cube : g ⊕₃ g ⊕₃ g = 𝟘 := by
  apply ext
  show ((1 + 1) % 3 + 1) % 3 = 0
  omega

theorem g_ne_zero : g ≠ 𝟘 := by
  intro h
  have h2 : (1 : Nat) = (0 : Nat) := congrArg Fin.val h
  omega

theorem g_sq_ne_zero : g ⊕₃ g ≠ 𝟘 := by
  intro h
  have h2 : (2 : Nat) = (0 : Nat) := by
    have h3 : (g ⊕₃ g).val = 𝟘.val := congrArg Fin.val h
    rw [g_sq_val] at h3
    exact h3
  omega

/-- 生成性：每个元素是 𝟘、g 或 g⊕g 之一（按 val 分派） -/
theorem gen (a : 𝕫) : a = 𝟘 ∨ a = g ∨ a = g ⊕₃ g := by
  have h3 : a.val < 3 := a.isLt
  have h0 : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases h0 with h | h | h
  · exact Or.inl (ext h)
  · exact Or.inr (Or.inl (ext h))
  · exact Or.inr (Or.inr (ext (by rw [g_sq_val]; exact h)))

end Z3Clock

-- 公理面检查：纯 core 应无新增公理依赖
#print axioms Z3Clock.add_assoc
#print axioms Z3Clock.add_comm
#print axioms Z3Clock.add_neg
#print axioms Z3Clock.g_cube
#print axioms Z3Clock.gen
