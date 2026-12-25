-- T0pi_one_sided_probe_agda.agda
-- 缝隙公式线跨验证器：单边无缝定理 + 精确缝传递（Agda 版）
-- 移植自 T0pi_one_sided_probe.lean（2026-12-08，纯 core）。
-- 约定：Lean 版 b 个数码 d 0 … d (b-1)、b-1 条缝，此处记缝数 k = suc k'（即 b-1），
--       数码 d 0 … d (suc k')，与 Lean 版逐条对应。
-- 编译：agda T0pi_one_sided_probe_agda.agda（EXIT=0 即全部命题成立）

{-# OPTIONS --safe #-}

module T0pi_one_sided_probe_agda where

open import Data.Nat using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Nat.Properties
  using (_≟_; +-suc; ≤∧≢⇒<; <-irrefl; ≤-step)
open import Data.Integer
  using (ℤ; _+_; -_; _*_; _≤_; _≥_; +_; -[1+_]; +0; _-_; +≤+)
open import Data.Integer.Properties
  using (+-assoc; +-comm; +-identityˡ; +-identityʳ; +-inverseˡ; +-inverseʳ;
         +-injective; *-comm; *-distribˡ-+; *-distribʳ-+; *-identityˡ; *-zeroʳ;
         *-cancelʳ-≡; ≤-antisym; ≤-refl; ≤-reflexive; +-mono-≤; neg-mono-≤;
         neg-distrib-+; neg-distribʳ-*; neg-involutive; pos-+-commute)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans; subst)
import Relation.Binary.PropositionalEquality as Eq
open Eq.≡-Reasoning
open import Relation.Nullary using (yes; no; Dec)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥)
open import Function using (_∘_)

_≢_ : {A : Set} → A → A → Set
x ≢ y = x ≡ y → ⊥
infix 4 _≢_

-- Dec 值的分情形组合子（--safe 下扩展 λ 需显式类型，故用此形式）
dec-case : ∀ {A B : Set} → Dec A → (A → B) → ((A → ⊥) → B) → B
dec-case (yes p) f g = f p
dec-case (no ¬p) f g = g ¬p

-- 剥一层后继：suc m ≤ suc n → m ≤ n
≤-pred : ∀ {m n : ℕ} → Data.Nat._≤_ (suc m) (suc n) → Data.Nat._≤_ m n
≤-pred (s≤s m≤n) = m≤n

-- §0 基础引理 ---------------------------------------------------------------

-- 嵌入引理：+ (suc n) ≡ + n + 1
↑suc : ∀ n → + (suc n) ≡ + n + + 1
↑suc n = trans (cong +_ (sym (trans (+-suc n 0)
                        (cong suc (Data.Nat.Properties.+-identityʳ n)))))
               (pos-+-commute n 1)

-- 乘法右分配的步进形式：+ (suc k) · c ≡ + k · c + c
cast-mul : ∀ (k : ℕ) (c : ℤ) → + (suc k) * c ≡ + k * c + c
cast-mul k c = trans (cong (_* c) (↑suc k))
                     (trans (*-distribʳ-+ c (+ k) (+ 1))
                            (cong (λ v → (+ k * c) + v) (*-identityˡ c)))

-- 三项重排：(p+q)+s ≡ q+(p+s)
rot : ∀ (p q s : ℤ) → (p + q) + s ≡ q + (p + s)
rot p q s = begin
  (p + q) + s      ≡⟨ +-assoc p q s ⟩
  p + (q + s)      ≡⟨ trans (sym (+-assoc p q s))
                     (trans (cong (λ v → v + s) (+-comm p q))
                            (+-assoc q p s)) ⟩
  q + (p + s)      ∎

-- 四项重排：(p+q)+(r+s) ≡ (r+q)+(p+s)
shuf : ∀ (p q r s : ℤ) → (p + q) + (r + s) ≡ (r + q) + (p + s)
shuf p q r s = begin
  (p + q) + (r + s)              ≡⟨ +-assoc p q (r + s) ⟩
  p + (q + (r + s))              ≡⟨ cong (λ v → p + v) (sym (+-assoc q r s)) ⟩
  p + ((q + r) + s)              ≡⟨ cong (λ v → p + (v + s)) (+-comm q r) ⟩
  p + ((r + q) + s)              ≡⟨ sym (+-assoc p (r + q) s) ⟩
  (p + (r + q)) + s              ≡⟨ cong (λ v → v + s) (trans (sym (+-assoc p r q))
                                        (trans (cong (λ v → v + q) (+-comm p r))
                                               (+-assoc r p q))) ⟩
  (r + (p + q)) + s              ≡⟨ +-assoc r (p + q) s ⟩
  r + ((p + q) + s)              ≡⟨ cong (λ v → r + v) (rot p q s) ⟩
  r + (q + (p + s))              ≡⟨ sym (+-assoc r q (p + s)) ⟩
  (r + q) + (p + s)              ∎

-- 四项重排（另一形态）：(A+B)+(C+D) ≡ (A+C)+(B+D)
shuf2 : ∀ (a b c d : ℤ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
shuf2 a b c d = begin
  (a + b) + (c + d)              ≡⟨ +-assoc a b (c + d) ⟩
  a + (b + (c + d))              ≡⟨ cong (λ v → a + v) (sym (+-assoc b c d)) ⟩
  a + ((b + c) + d)              ≡⟨ cong (λ v → a + (v + d)) (+-comm b c) ⟩
  a + ((c + b) + d)              ≡⟨ cong (λ v → a + v) (+-assoc c b d) ⟩
  a + (c + (b + d))              ≡⟨ sym (+-assoc a c (b + d)) ⟩
  (a + c) + (b + d)              ∎

-- 缩放步进恒等式：a·(u−w) + a·(x−u) ≡ a·(x−w)
gap-step : ∀ (a x u w : ℤ) → a * (u - w) + a * (x - u) ≡ a * (x - w)
gap-step a x u w = begin
  a * (u - w) + a * (x - u)                 ≡⟨ cong₂ _+_
        (*-distribˡ-+ a u (- w)) (*-distribˡ-+ a x (- u)) ⟩
  (a * u + a * (- w)) + (a * x + a * (- u)) ≡⟨ shuf (a * u) (a * (- w)) (a * x) (a * (- u)) ⟩
  (a * x + a * (- w)) + (a * u + a * (- u)) ≡⟨ cong (λ v → (a * x + a * (- w)) + v)
        (sym (*-distribˡ-+ a u (- u))) ⟩
  (a * x + a * (- w)) + a * (u + (- u))     ≡⟨ cong (λ v → (a * x + a * (- w)) + a * v)
        (+-inverseʳ u) ⟩
  (a * x + a * (- w)) + a * +0              ≡⟨ cong (λ v → (a * x + a * (- w)) + v) (*-zeroʳ a) ⟩
  (a * x + a * (- w)) + +0                  ≡⟨ +-identityʳ (a * x + a * (- w)) ⟩
  a * x + a * (- w)                         ≡⟨ sym (*-distribˡ-+ a x (- w)) ⟩
  a * (x + (- w))                           ≡⟨ refl ⟩
  a * (x - w)                               ∎

-- 减法消去：x + (−y) ≡ t → x ≡ y + t
cancel-sub : ∀ (x y t : ℤ) → x + (- y) ≡ t → x ≡ y + t
cancel-sub x y t hxy = begin
  x                       ≡⟨ sym (+-identityʳ x) ⟩
  x + +0                  ≡⟨ cong (λ v → x + v) (sym (+-inverseˡ y)) ⟩
  x + ((- y) + y)         ≡⟨ sym (+-assoc x (- y) y) ⟩
  (x + (- y)) + y         ≡⟨ cong (_+ y) hxy ⟩
  t + y                   ≡⟨ +-comm t y ⟩
  y + t                   ∎

-- 和拆分：a + b ≡ 0 且 b ≤ 0 → a ≥ 0
sum-split-pos : ∀ (a b : ℤ) → a + b ≡ +0 → b ≤ +0 → a ≥ +0
sum-split-pos a b hab hb0 =
  -- a ≡ − b
  let a≡-b = begin
        a                    ≡⟨ sym (+-identityʳ a) ⟩
        a + +0               ≡⟨ cong (λ v → a + v) (sym (+-inverseʳ b)) ⟩
        a + (b + (- b))      ≡⟨ sym (+-assoc a b (- b)) ⟩
        (a + b) + (- b)      ≡⟨ cong (_+ (- b)) hab ⟩
        +0 + (- b)           ≡⟨ +-identityˡ (- b) ⟩
        - b                  ∎ in
  subst (λ v → v ≥ +0) (sym a≡-b) (neg-mono-≤ hb0)

-- 和拆分：a + b ≡ 0 且 a ≡ 0 → b ≡ 0
sum-split-neg : ∀ (a b : ℤ) → a + b ≡ +0 → a ≡ +0 → b ≡ +0
sum-split-neg a b hab ha0 =
  -- b ≡ − a
  let b≡-a = begin
        b                    ≡⟨ sym (+-identityʳ b) ⟩
        b + +0               ≡⟨ cong (λ v → b + v) (sym (+-inverseʳ a)) ⟩
        b + (a + (- a))      ≡⟨ sym (+-assoc b a (- a)) ⟩
        (b + a) + (- a)      ≡⟨ cong (_+ (- a)) (+-comm b a) ⟩
        (a + b) + (- a)      ≡⟨ cong (_+ (- a)) hab ⟩
        +0 + (- a)           ≡⟨ +-identityˡ (- a) ⟩
        - a                  ∎ in
  trans b≡-a (cong -_ ha0)

-- §1 前缀和与求和引理 ---------------------------------------------------------

sumF : (ℕ → ℤ) → ℕ → ℤ
sumF f zero = +0
sumF f (suc k) = sumF f k + f k

-- telescoping（缩放版）：Σ_{i<k} a·(d(i+1) − d i) ≡ a·(d k − d 0)
gapSum : ∀ (d : ℕ → ℤ) (a : ℤ) k →
  sumF (λ i → a * (d (suc i) - d i)) k ≡ a * (d k - d zero)
gapSum d a zero = sym (trans (cong (a *_) (+-inverseʳ (d zero))) (*-zeroʳ a))
gapSum d a (suc k) = begin
  sumF (λ i → a * (d (suc i) - d i)) (suc k)
    ≡⟨ refl ⟩
  sumF (λ i → a * (d (suc i) - d i)) k + a * (d (suc k) - d k)
    ≡⟨ cong (_+ (a * (d (suc k) - d k))) (gapSum d a k) ⟩
  a * (d k - d zero) + a * (d (suc k) - d k)
    ≡⟨ gap-step a (d (suc k)) (d k) (d zero) ⟩
  a * (d (suc k) - d zero)
    ∎

-- 逐项平移求和：Σ_{i<n} (f i + e) ≡ Σ f i + n·e
sumF+ : ∀ (f : ℕ → ℤ) (e : ℤ) n →
  sumF (λ i → f i + e) n ≡ sumF f n + (+ n) * e
sumF+ f e zero = refl
sumF+ f e (suc k) = begin
  sumF (λ i → f i + e) (suc k)
    ≡⟨ refl ⟩
  sumF (λ i → f i + e) k + (f k + e)
    ≡⟨ cong (_+ (f k + e)) (sumF+ f e k) ⟩
  (sumF f k + (+ k) * e) + (f k + e)
    ≡⟨ shuf2 (sumF f k) ((+ k) * e) (f k) e ⟩
  (sumF f k + f k) + ((+ k) * e + e)
    ≡⟨ cong (λ v → (sumF f k + f k) + v) (sym (cast-mul k e)) ⟩
  (sumF f k + f k) + (+ suc k) * e
    ≡⟨ refl ⟩
  sumF f (suc k) + (+ suc k) * e
    ∎

-- 逐项上界求和：每项 ≤ c 则 Σ ≤ n·c
sumF≤ : ∀ (f : ℕ → ℤ) (c : ℤ) n → (∀ i → i < n → f i ≤ c) → sumF f n ≤ + n * c
sumF≤ f c zero h = +≤+ z≤n
sumF≤ f c (suc k) h =
  subst (λ v → sumF f (suc k) ≤ v) (sym (cast-mul k c))
    (+-mono-≤ (sumF≤ f c k (λ i hi → h i (≤-step hi))) (h k Data.Nat.Properties.≤-refl))

-- 前缀和取负
sumF-neg : ∀ (f : ℕ → ℤ) n → sumF (λ i → - f i) n ≡ - (sumF f n)
sumF-neg f zero = refl
sumF-neg f (suc k) = trans (cong (_+ (- f k)) (sumF-neg f k))
                           (sym (neg-distrib-+ (sumF f k) (f k)))

-- 逐项下界求和：每项 ≥ c 则 Σ ≥ n·c（经取负对偶）
sumF≥ : ∀ (f : ℕ → ℤ) (c : ℤ) n → (∀ i → i < n → f i ≥ c) → sumF f n ≥ + n * c
sumF≥ f c n h =
  let step1 = sumF≤ (λ i → - f i) (- c) n (λ i hi → neg-mono-≤ (h i hi)) in
  let step2 = subst (λ v → sumF (λ i → - f i) n ≤ v)
                    (sym (neg-distribʳ-* (+ n) c)) step1 in
  let step3 = subst (λ v → v ≤ - (+ n * c)) (sumF-neg f n) step2 in
  let step4 = neg-mono-≤ step3 in
  subst (λ v → + n * c ≤ v) (neg-involutive (sumF f n))
    (subst (λ v → v ≤ - (- (sumF f n))) (neg-involutive (+ n * c)) step4)

-- 非正项和为零则逐项为零
≤0-sum0-each : ∀ (f : ℕ → ℤ) n → (∀ i → i < n → f i ≤ +0) →
  sumF f n ≡ +0 → ∀ i → i < n → f i ≡ +0
≤0-sum0-each f zero h hs i ()
≤0-sum0-each f (suc k) h hs i hi =
  let hle = subst (λ v → sumF f k ≤ v) (*-zeroʳ (+ k))
             (sumF≤ f +0 k (λ j hj → h j (≤-step hj))) in
  let hge = sum-split-pos (sumF f k) (f k) hs (h k Data.Nat.Properties.≤-refl) in
  let hsk = ≤-antisym hle hge in
  let hfk = sum-split-neg (sumF f k) (f k) hs hsk in
  dec-case (i ≟ k)
    (λ i≡k → subst (λ v → f v ≡ +0) (sym i≡k) hfk)
    (λ i≢k → ≤0-sum0-each f k (λ j hj → h j (≤-step hj)) hsk i
                     (≤∧≢⇒< (≤-pred hi) i≢k))

-- 和钉死：n 项每项 ≤ c 且 Σ = n·c，则每项 = c
sum=c-each : ∀ (f : ℕ → ℤ) n c → (∀ i → i < n → f i ≤ c) →
  sumF f n ≡ + n * c → ∀ i → i < n → f i ≡ c
sum=c-each f n c h hsum i hi =
  -- f j − c ≤ 0 对所有 j < n
  let h' = λ j hj → subst (λ v → f j + (- c) ≤ v) (+-inverseʳ c)
                     (+-mono-≤ (h j hj) ≤-refl) in
  -- Σ (f j − c) ≡ 0
  let hs' = trans (sumF+ f (- c) n)
            (trans (cong (λ v → sumF f n + v) (sym (neg-distribʳ-* (+ n) c)))
            (trans (cong (_+ (- ((+ n) * c))) hsum) (+-inverseʳ ((+ n) * c)))) in
  let fi0 = ≤0-sum0-each (λ j → f j - c) n h' hs' i hi in
  begin
    f i                       ≡⟨ sym (+-identityʳ (f i)) ⟩
    f i + +0                  ≡⟨ cong (λ v → f i + v) (sym (+-inverseˡ c)) ⟩
    f i + ((- c) + c)         ≡⟨ sym (+-assoc (f i) (- c) c) ⟩
    (f i + (- c)) + c         ≡⟨ cong (_+ c) fi0 ⟩
    +0 + c                    ≡⟨ +-identityˡ c ⟩
    c                         ∎

-- 全零前缀和
sum-zero-all : ∀ (f : ℕ → ℤ) n → (∀ i → i < n → f i ≡ +0) → sumF f n ≡ +0
sum-zero-all f zero hall = refl
sum-zero-all f (suc k) hall =
  trans (cong₂ _+_ (sum-zero-all f k (λ i hi → hall i (≤-step hi)))
                   (hall k Data.Nat.Properties.≤-refl))
        refl

-- 除一个零则和即该元素：n 项和为零，除 j 外全零，则 f j = 0
sum-zero-except : ∀ (f : ℕ → ℤ) n j → j < n → sumF f n ≡ +0 →
  (∀ i → i < n → i ≢ j → f i ≡ +0) → f j ≡ +0
sum-zero-except f zero j () hs hall
sum-zero-except f (suc k) j hj hs hall =
  dec-case (j ≟ k)
    (λ j≡k ->
         let hsk = sum-zero-all f k (λ i hi → hall i (≤-step hi)
                     (λ p → <-irrefl (trans p j≡k) hi)) in
         let hfk = sum-split-neg (sumF f k) (f k) hs hsk in
         subst (λ v → f v ≡ +0) (sym j≡k) hfk)
    (λ j≢k ->
         let j<k = ≤∧≢⇒< (≤-pred hj) j≢k in
         let hfk = hall k Data.Nat.Properties.≤-refl (λ p → j≢k (sym p)) in
         let hsk = sum-split-neg (f k) (sumF f k)
                     (trans (sym (+-comm (sumF f k) (f k))) hs) hfk in
         sum-zero-except f k j j<k hsk (λ i hi hne → hall i (≤-step hi) hne))

-- §2 主定理一：单边无缝定理 -----------------------------------------------------

-- 无缝方向：只需 (b−1)·g_i ≤ M 对所有 i（允许重叠），即推出数码等差
nogap : ∀ (k' : ℕ) (d : ℕ → ℤ) →
  (∀ i → i < suc k' → + suc k' * (d (suc i) - d i) ≤ d (suc k') - d zero) →
  Σ ℤ (λ t → ∀ i → i < suc k' → d (suc i) ≡ d i + t)
nogap k' d h =
  let hsum = gapSum d (+ suc k') (suc k') in
  let hM = sum=c-each (λ i → + suc k' * (d (suc i) - d i)) (suc k')
                     (d (suc k') - d zero) h hsum in
  let hM0 = hM zero (s≤s z≤n) in
  -- (d (suc i) − d i)·(suc k') ≡ (d 1 − d 0)·(suc k')
  let gi≡g0 = λ i hi → trans (sym (*-comm (+ suc k') (d (suc i) - d i)))
                      (trans (hM i hi)
                      (trans (sym hM0) (*-comm (+ suc k') (d 1 - d zero)))) in
  let cancel = λ i hi → *-cancelʳ-≡ (d (suc i) - d i) (d 1 - d zero) (+ suc k')
                     (λ ()) (gi≡g0 i hi) in
  (d 1 - d zero , λ i hi → cancel-sub (d (suc i)) (d i) (d 1 - d zero) (cancel i hi))

-- 不重叠方向：只需 (b−1)·g_i ≥ M 对所有 i（允许留缝），也推出数码等差
nooverlap : ∀ (k' : ℕ) (d : ℕ → ℤ) →
  (∀ i → i < suc k' → + suc k' * (d (suc i) - d i) ≥ d (suc k') - d zero) →
  Σ ℤ (λ t → ∀ i → i < suc k' → d (suc i) ≡ d i + t)
nooverlap k' d h =
  let d' = λ i → - d i in
  let h' = λ i hi →
            -- (−x) − (−y) ≡ −(x − y)
            let neg-sub = λ x y → sym (neg-distrib-+ x (- y)) in
            let lhs≡ = begin
                    + suc k' * ((- d (suc i)) - (- d i))
                      ≡⟨ cong ((+ suc k') *_) (neg-sub (d (suc i)) (d i)) ⟩
                    + suc k' * (- (d (suc i) - d i))
                      ≡⟨ sym (neg-distribʳ-* (+ suc k') (d (suc i) - d i)) ⟩
                    - (+ suc k' * (d (suc i) - d i))
                  ∎ in
            let rhs≡ = neg-sub (d (suc k')) (d zero) in
            subst (λ v → v ≤ (- d (suc k')) - (- d zero)) (sym lhs≡)
              (subst (λ v → - (+ suc k' * (d (suc i) - d i)) ≤ v) (sym rhs≡)
                (neg-mono-≤ (h i hi))) in
  let (t' , hdi) = nogap k' d' h' in
  (- t' , λ i hi →
    trans (sym (neg-involutive (d (suc i))))
    (trans (cong -_ (hdi i hi))
    (trans (neg-distrib-+ (- d i) t') (cong (_+ (- t')) (neg-involutive (d i))))))

-- §3 主定理二：精确缝传递（b−2 不可能） -----------------------------------------

-- 除第 j 条缝外全部精确，则第 j 条也精确
exact-trans : ∀ (k' : ℕ) (d : ℕ → ℤ) (j : ℕ) → j < suc k' →
  (∀ i → i < suc k' → i ≢ j →
    + suc k' * (d (suc i) - d i) ≡ d (suc k') - d zero) →
  + suc k' * (d (suc j) - d j) ≡ d (suc k') - d zero
exact-trans k' d j hj h =
  let g = λ i → + suc k' * (d (suc i) - d i) in
  let M = d (suc k') - d zero in
  let hδ0 = trans (sumF+ g (- M) (suc k'))
            (trans (cong (λ v → sumF g (suc k') + v) (sym (neg-distribʳ-* (+ suc k') M)))
            (trans (cong (_+ (- ((+ suc k') * M)))
                     (gapSum d (+ suc k') (suc k')))
                   (+-inverseʳ ((+ suc k') * M)))) in
  let hδi = λ i hi hne → subst (_≡ +0) (sym (cong (_+ (- M)) (h i hi hne)))
                              (+-inverseʳ M) in
  let hδj = sum-zero-except (λ i → g i - M) (suc k') j hj hδ0 hδi in
  trans (cancel-sub (g j) M +0 hδj) (+-identityʳ M)

-- §4 与既有定理的对接 -----------------------------------------------------------

-- 单边定理与双向夹逼（seam_iff_arith）一致：取等条件弱于双向夹逼的等式一侧
seam-iff-cor : ∀ (k' : ℕ) (d : ℕ → ℤ) →
  (∀ i → i < suc k' → + suc k' * (d (suc i) - d i) ≡ d (suc k') - d zero) →
  Σ ℤ (λ t → ∀ i → i < suc k' → d (suc i) ≡ d i + t)
seam-iff-cor k' d h = nogap k' d (λ i hi → ≤-reflexive (h i hi))
