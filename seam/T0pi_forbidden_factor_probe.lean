/-! ### 探针三：禁止因子刻画（R2 第八轮 Lean 化）

对应 mult_law_missing.py：H_p（缺失模式集）⟺ σ_1..σ_p 含因子 00001 或 11110。
本探针形式化：
1. isF5 / hasF5 / good：5 位禁止因子（00001 与 11110）的递归识别；
2. trim4：末 4 位截取，追加不变性 trim4 (s ++ [b]) = trim4 (trim4 s ++ [b])；
3. 追加规则：good (s ++ [b]) = good s && 末 4 位不封口
   （追加 true 被封口 ⟺ 末 4 位 = 0000；追加 false 对偶 ⟺ 1111）；
4. allBools / admCount：长度 p、末位为 1 的容许词计数；
5. decide 数值验证：admCount 1..8 = 1,2,4,8,15,28,52,96，
   且 p=5..8 满足 tribonacci+1 递推 f(p) = f(p−1)+f(p−2)+f(p−3)+1。

与 mult 律对应（注释）：层 N=2p 的 max-gap 词数 = f(⌊(N+1)/2⌋)，即
mult(8)=8=f(4)、mult(10)=15=f(5)、mult(12)=28=f(6)、mult(14)=52=f(7)、
mult(16)=96=f(8)，逐一等于 admCount p。
-/

/-! ### 一、禁止因子识别 -/

/-- 5 位窗口是否为禁止因子（00001 或 11110）。 -/
def isF5 (w : List Bool) : Bool :=
  (w == [false, false, false, false, true]) || (w == [true, true, true, true, false])

/-- 词中是否含 5 位禁止因子（以当前位开头的窗口 + 余下部分）。 -/
def hasF5 : List Bool → Bool
  | [] => false
  | a :: t => isF5 (a :: t.take 4) || hasF5 t

/-- 容许词：不含禁止因子。 -/
def good (s : List Bool) : Bool := !hasF5 s

/-- 长度不足 5 的词不含禁止因子。 -/
theorem isF5_len_lt (w : List Bool) (h : w.length < 5) : isF5 w = false := by
  cases w with
  | nil => rfl
  | cons x w' => cases w' with
    | nil => cases x <;> rfl
    | cons y w'' => cases w'' with
      | nil => cases x <;> cases y <;> rfl
      | cons z w3 => cases w3 with
        | nil => cases x <;> cases y <;> cases z <;> rfl
        | cons v w4 => cases w4 with
          | nil => cases x <;> cases y <;> cases z <;> cases v <;> rfl
          | cons _ _ =>
            simp only [List.length_cons] at h
            exact absurd h (by omega)

/-! ### 二、末 4 位截取 -/

/-- 末 4 位：长度 ≤ 4 原样保留，否则从头部丢弃至剩 4 位。 -/
def trim4 : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | [a, b] => [a, b]
  | [a, b, c] => [a, b, c]
  | [a, b, c, d] => [a, b, c, d]
  | _ :: t => trim4 t

theorem trim4_self (t : List Bool) (h : t.length ≤ 3) : trim4 t = t := by
  cases t with
  | nil => rfl
  | cons c t' => cases t' with
    | nil => rfl
    | cons d t'' => cases t'' with
      | nil => rfl
      | cons e t3 => cases t3 with
        | nil => rfl
        | cons _ _ => simp at h

theorem trim4_cons_le3 (a : Bool) (t : List Bool) (h : t.length ≤ 3) :
    trim4 (a :: t) = a :: t := by
  cases t with
  | nil => rfl
  | cons c t' => cases t' with
    | nil => rfl
    | cons d t'' => cases t'' with
      | nil => rfl
      | cons e t3 => cases t3 with
        | nil => rfl
        | cons _ _ => simp at h

theorem trim4_cons_ge4 (a : Bool) (t : List Bool) (h : 4 ≤ t.length) :
    trim4 (a :: t) = trim4 t := by
  rcases t with _ | ⟨c, t'⟩
  · simp at h
  rcases t' with _ | ⟨d, t''⟩
  · simp at h
  rcases t'' with _ | ⟨e, t3⟩
  · simp at h
  rcases t3 with _ | ⟨f, t4⟩
  · simp at h
  simp only [trim4]

/-- 追加不变性：trim4 对追加封闭。 -/
theorem trim4_append (s : List Bool) (b : Bool) :
    trim4 (s ++ [b]) = trim4 (trim4 s ++ [b]) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rcases Nat.lt_or_ge t.length 4 with h | h
    · rw [trim4_cons_le3 a t (by omega)]
    · rw [List.cons_append, trim4_cons_ge4 a (t ++ [b]) (by simp; omega),
        trim4_cons_ge4 a t h]
      exact ih

theorem trim4_len (s : List Bool) : (trim4 s).length ≤ 4 := by
  induction s with
  | nil => decide
  | cons a t ih =>
    rcases Nat.lt_or_ge t.length 4 with h | h
    · rw [trim4_cons_le3 a t (by omega)]
      simp only [List.length_cons]
      omega
    · rw [trim4_cons_ge4 a t h]
      exact ih

/-! ### 三、追加规则 -/

theorem take4_append_small (t : List Bool) (b : Bool) (h : t.length < 4) :
    (t ++ [b]).take 4 = t ++ [b] :=
  List.take_of_length_le (by simp; omega)

theorem take4_append_big (t : List Bool) (b : Bool) (h : 4 ≤ t.length) :
    (t ++ [b]).take 4 = t.take 4 := by
  rw [List.take_append]
  have h0 : 4 - t.length = 0 := by omega
  rw [h0, List.take_zero, List.append_nil]

theorem take4_self (t : List Bool) (h : t.length ≤ 3) : t.take 4 = t :=
  List.take_of_length_le (by omega)

/-- 关键引理：追加一位后，新窗口只有以新位结尾的那一个。 -/
theorem hasF5_append (s : List Bool) (b : Bool) :
    hasF5 (s ++ [b]) = (hasF5 s || isF5 (trim4 s ++ [b])) := by
  induction s with
  | nil => cases b <;> decide
  | cons a t ih =>
    rw [List.cons_append, hasF5, hasF5, ih]
    rcases Nat.lt_or_ge t.length 4 with h | h
    · rw [take4_append_small t b h, take4_self t (by omega),
        trim4_cons_le3 a t (by omega), trim4_self t (by omega), List.cons_append,
        isF5_len_lt (t ++ [b]) (by simp; omega),
        isF5_len_lt (a :: t) (by simp; omega),
        Bool.or_false, Bool.false_or, Bool.or_comm]
    · rw [take4_append_big t b h, trim4_cons_ge4 a t h, Bool.or_assoc]

theorem good_append (s : List Bool) (b : Bool) :
    good (s ++ [b]) = (good s && !isF5 (trim4 s ++ [b])) := by
  unfold good
  rw [hasF5_append s b]
  cases hasF5 s <;> cases isF5 (trim4 s ++ [b]) <;> rfl

theorem isF5_append_true (l : List Bool) (h : l.length ≤ 4) :
    isF5 (l ++ [true]) = (l == [false, false, false, false]) := by
  cases l with
  | nil => rfl
  | cons x l' => cases l' with
    | nil => cases x <;> rfl
    | cons y l'' => cases l'' with
      | nil => cases x <;> cases y <;> rfl
      | cons z l3 => cases l3 with
        | nil => cases x <;> cases y <;> cases z <;> rfl
        | cons w l4 => cases l4 with
          | nil => cases x <;> cases y <;> cases z <;> cases w <;> rfl
          | cons _ _ => simp at h

theorem isF5_append_false (l : List Bool) (h : l.length ≤ 4) :
    isF5 (l ++ [false]) = (l == [true, true, true, true]) := by
  cases l with
  | nil => rfl
  | cons x l' => cases l' with
    | nil => cases x <;> rfl
    | cons y l'' => cases l'' with
      | nil => cases x <;> cases y <;> rfl
      | cons z l3 => cases l3 with
        | nil => cases x <;> cases y <;> cases z <;> rfl
        | cons w l4 => cases l4 with
          | nil => cases x <;> cases y <;> cases z <;> cases w <;> rfl
          | cons _ _ => simp at h

/-- 追加规则（true 侧）：good s 时，追加 true 仍容许 ⟺ 末 4 位 ≠ 0000。 -/
theorem good_append_true (s : List Bool) :
    good (s ++ [true]) = (good s && !(trim4 s == [false, false, false, false])) := by
  rw [good_append s true, isF5_append_true (trim4 s) (trim4_len s)]

/-- 追加规则（false 侧）：good s 时，追加 false 仍容许 ⟺ 末 4 位 ≠ 1111。 -/
theorem good_append_false (s : List Bool) :
    good (s ++ [false]) = (good s && !(trim4 s == [true, true, true, true])) := by
  rw [good_append s false, isF5_append_false (trim4 s) (trim4_len s)]

/-! ### 四、容许词计数 -/

/-- 长度 p 的全部 Bool 词（末尾追加生成）。 -/
def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | p + 1 => (allBools p).flatMap fun s => [s ++ [false], s ++ [true]]

/-- 长度 p、末位为 1 的容许词（对应 σ_p = 1 的模式集 L_p）。 -/
def admWords (p : Nat) : List (List Bool) :=
  (allBools p).filter (fun s => good s && (s.getLastD false == true))

/-- 容许词计数：admCount p = |L_p|。 -/
def admCount (p : Nat) : Nat := (admWords p).length

/-- 数值验证：admCount 1..8 = 1,2,4,8,15,28,52,96。 -/
theorem admCount_seq :
    admCount 1 = 1 ∧ admCount 2 = 2 ∧ admCount 3 = 4 ∧ admCount 4 = 8 ∧
      admCount 5 = 15 ∧ admCount 6 = 28 ∧ admCount 7 = 52 ∧ admCount 8 = 96 := by
  decide

/-- tribonacci+1 递推：f(p) = f(p−1)+f(p−2)+f(p−3)+1（p=5..8 区间内核验）。 -/
theorem admCount_tribonacci :
    admCount 5 = admCount 4 + admCount 3 + admCount 2 + 1 ∧
      admCount 6 = admCount 5 + admCount 4 + admCount 3 + 1 ∧
      admCount 7 = admCount 6 + admCount 5 + admCount 4 + 1 ∧
      admCount 8 = admCount 7 + admCount 6 + admCount 5 + 1 := by
  decide

/-- 阴性对照：不筛末位时计数不同（p=5 全部容许词 30 ≠ 15）。 -/
def admCountAll (p : Nat) : Nat := (allBools p).filter good |>.length

theorem neg_control :
    admCountAll 5 = 30 ∧ admCountAll 5 ≠ admCount 5 := by
  decide

#print axioms trim4_append
#print axioms hasF5_append
#print axioms good_append
#print axioms good_append_true
#print axioms good_append_false
#print axioms admCount_seq
#print axioms admCount_tribonacci
#print axioms neg_control
