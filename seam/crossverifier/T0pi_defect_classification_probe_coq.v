(* T0pi_defect_classification_probe_coq.v
   缺陷向量完全分类 + 最小强制集刻画的 Coq 移植探针（2026-12-08）
   对应 Lean: T0pi_defect_classification_probe.lean
   （exp_seam_crossverifier/）
   纯 stdlib（ZArith + Lia），自包含（引理库沿用 T0pi_one_sided_probe_coq.v）。
   构造性证明：核心论证只用前缀和归纳、Z.mul_eq_0 / Z.div_mod（对 Z 可判定）
   与 ring/lia 线性步骤，不依赖排中律或经典选择。 *)

Require Import ZArith Lia.
Open Scope Z_scope.

(* ===== 前缀和与基本引理（沿用首探针，已验证） ===== *)

Fixpoint sumF (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => sumF f k + f k
  end.

Lemma gapSum_scaled : forall (d : nat -> Z) (a : Z) (k : nat),
  sumF (fun i => a * (d (S i) - d i)) k = a * (d k - d 0%nat).
Proof.
  intros d a k; induction k as [|n IH]; cbn [sumF].
  - ring.
  - rewrite IH; ring.
Qed.

Lemma sumF_le : forall (f : nat -> Z) (c : Z) (n : nat),
  (forall i, (i < n)%nat -> f i <= c) -> sumF f n <= Z.of_nat n * c.
Proof.
  intros f c n; induction n as [|m IH]; intros H; cbn [sumF].
  - lia.
  - assert (H1 : sumF f m <= Z.of_nat m * c) by (apply IH; intros; apply H; lia).
    assert (H2 : f m <= c) by (apply H; lia).
    lia.
Qed.

Lemma sum_eq_const_each_le : forall (f : nat -> Z) (n : nat) (c : Z),
  (forall i, (i < n)%nat -> f i <= c) -> sumF f n = Z.of_nat n * c ->
  forall i, (i < n)%nat -> f i = c.
Proof.
  intros f n; induction n as [|m IH]; intros c H1 H2 i Hi.
  - lia.
  - cbn [sumF] in H2.
    assert (Hm : f m <= c) by (apply H1; lia).
    assert (Hs : sumF f m <= Z.of_nat m * c)
      by (apply sumF_le; intros; apply H1; lia).
    destruct (Nat.eq_dec i m) as [Heq|Hne].
    + subst i; lia.
    + assert (Heq2 : sumF f m = Z.of_nat m * c) by lia.
      apply (IH c); [intros j Hj; apply H1; lia | exact Heq2 | lia].
Qed.

Theorem nogap_arith : forall (b : nat) (d : nat -> Z), (2 <= b)%nat ->
  (forall i, (S i < b)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) <= d (b-1)%nat - d 0%nat) ->
  exists t : Z, forall i, (S i < b)%nat -> d (S i) = d i + t.
Proof.
  intros b d hb h.
  assert (hB1 : (Z.of_nat b - 1) = Z.of_nat (b-1)) by lia.
  assert (hB0 : (Z.of_nat b - 1) <> 0) by lia.
  assert (hM : forall i, (i < b - 1)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat).
  { intros i Hi.
    assert (Hsum : sumF (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)%nat
             = Z.of_nat (b-1) * (d (b-1)%nat - d 0%nat)).
    { rewrite hB1. apply gapSum_scaled. }
    apply (sum_eq_const_each_le
      (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)%nat
      (d (b-1)%nat - d 0%nat) (fun j Hj => h j (ltac:(lia))) Hsum i Hi). }
  exists (d 1%nat - d 0%nat).
  intros i Hi.
  assert (e0 := hM O (ltac:(lia))).
  assert (ei := hM i (ltac:(lia))).
  assert (hd : (Z.of_nat b - 1) * ((d (S i) - d i) - (d 1%nat - d 0%nat)) = 0).
  { rewrite Z.mul_sub_distr_l. rewrite e0, ei. ring. }
  apply Z.mul_eq_0 in hd.
  destruct hd as [H0|H0].
  - exfalso; exact (hB0 H0).
  - lia.
Qed.

Lemma sumF_sub : forall (f : nat -> Z) (c : Z) (n : nat),
  sumF (fun i => f i - c) n = sumF f n - Z.of_nat n * c.
Proof.
  intros f c n; induction n as [|m IH]; cbn [sumF].
  - lia.
  - rewrite IH; lia.
Qed.

Lemma sumF_zero_all : forall (f : nat -> Z) (n : nat),
  (forall i, (i < n)%nat -> f i = 0) -> sumF f n = 0.
Proof.
  intros f n; induction n as [|m IH]; intros H; cbn [sumF].
  - reflexivity.
  - rewrite IH by (intros; apply H; lia).
    rewrite (H m (ltac:(lia))); ring.
Qed.

Lemma sum_zero_except : forall (f : nat -> Z) (n : nat) (j : nat), (j < n)%nat ->
  sumF f n = 0 -> (forall i, (i < n)%nat -> (i <> j)%nat -> f i = 0) -> f j = 0.
Proof.
  intros f n; induction n as [|m IH]; intros j Hj Hsum H.
  - lia.
  - cbn [sumF] in Hsum.
    destruct (Nat.eq_dec j m) as [Heq|Hne].
    + subst j.
      rewrite sumF_zero_all in Hsum by (intros i Hi; apply H; lia).
      lia.
    + assert (Hjm : (j < m)%nat) by lia.
      assert (Hfm : f m = 0) by (apply H; lia).
      apply (IH j Hjm); [lia | intros i Hi Hine; apply H; lia].
Qed.

Theorem exact_seams_trans : forall (b : nat) (d : nat -> Z) (j : nat),
  (2 <= b)%nat -> (S j < b)%nat ->
  (forall i, (S i < b)%nat -> (i <> j)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat) ->
  (Z.of_nat b - 1) * (d (S j) - d j) = d (b-1)%nat - d 0%nat.
Proof.
  intros b d j hb hj h.
  assert (hB1 : (Z.of_nat b - 1) = Z.of_nat (b-1)) by lia.
  assert (hsum0 : sumF
            (fun i => (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat))
            (b-1)%nat = 0).
  { rewrite sumF_sub, hB1.
    rewrite (gapSum_scaled d (Z.of_nat (b-1)) (b-1)%nat).
    ring. }
  assert (hexc : forall i, (i < b - 1)%nat -> (i <> j)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat) = 0).
  { intros i Hi Hne. assert (H := h i (ltac:(lia)) Hne). lia. }
  assert (hdelta := sum_zero_except
    (fun i => (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat))
    (b-1)%nat j (ltac:(lia)) hsum0 hexc).
  cbv beta in hdelta.
  lia.
Qed.

(* ===== 本轮新增引理库 ===== *)

(* 缩放：c·Σ f = Σ (c·f) *)
Lemma sumF_scale : forall (f : nat -> Z) (c : Z) (n : nat),
  c * sumF f n = sumF (fun i => c * f i) n.
Proof.
  intros f c n; induction n as [|m IH]; cbn [sumF].
  - ring.
  - rewrite Z.mul_add_distr_l, IH. ring.
Qed.

(* 逐点和 *)
Lemma sumF_add : forall (f h : nat -> Z) (n : nat),
  sumF (fun i => f i + h i) n = sumF f n + sumF h n.
Proof.
  intros f h n; induction n as [|m IH]; cbn [sumF].
  - ring.
  - rewrite IH; ring.
Qed.

(* 前缀和逐项相等则和相等 *)
Lemma sumF_congr : forall (f h : nat -> Z) (n : nat),
  (forall i, (i < n)%nat -> f i = h i) -> sumF f n = sumF h n.
Proof.
  intros f h n; induction n as [|m IH]; intros H; cbn [sumF].
  - reflexivity.
  - rewrite (IH (fun i Hi => H i (ltac:(lia)))), (H m (ltac:(lia))).
    reflexivity.
Qed.

(* 除 j 外全零则和 = f j *)
Lemma sumF_eq_of_except : forall (f : nat -> Z) (n : nat) (j : nat), (j < n)%nat ->
  (forall i, (i < n)%nat -> (i <> j)%nat -> f i = 0) -> sumF f n = f j.
Proof.
  intros f n; induction n as [|m IH]; intros j Hj H.
  - lia.
  - cbn [sumF].
    destruct (Nat.eq_dec j m) as [Heq|Hne].
    + subst j.
      rewrite sumF_zero_all by (intros i Hi; apply H; lia).
      lia.
    + assert (Hjm : (j < m)%nat) by lia.
      assert (Hfm : f m = 0) by (apply H; lia).
      rewrite Hfm, Z.add_0_r.
      apply (IH j Hjm); intros i Hi Hine; apply H; lia.
Qed.

(* 双尖峰和为零：仅 j、k 两处非零且 g j + g k = 0，则 Σ = 0 *)
Lemma sumF_two_spikes : forall (g : nat -> Z) (n j k : nat),
  (j < n)%nat -> (k < n)%nat -> (j : nat) <> k ->
  (forall i, (i < n)%nat -> (i <> j)%nat -> (i <> k)%nat -> g i = 0) ->
  g j + g k = 0 -> sumF g n = 0.
Proof.
  intros g n; induction n as [|m IH]; intros j k Hj Hk Hne Hzero Hsum.
  - lia.
  - cbn [sumF].
    destruct (Nat.eq_dec j m) as [Heqj|Hneqj].
    + subst j.
      assert (Hk' : (k < m)%nat) by lia.
      assert (Hrest : sumF g m = g k) by
        (apply (sumF_eq_of_except g m k Hk');
         intros i Hi Hik; apply Hzero; lia).
      rewrite Hrest. lia.
    + destruct (Nat.eq_dec k m) as [Heqk|Hneqk].
      * subst k.
        assert (Hj' : (j < m)%nat) by lia.
        assert (Hrest : sumF g m = g j) by
          (apply (sumF_eq_of_except g m j Hj');
           intros i Hi Hij; apply Hzero; lia).
        rewrite Hrest. lia.
      * assert (Hgm : g m = 0) by (apply Hzero; lia).
        assert (IHr : sumF g m = 0) by
          (apply (IH j k); [lia | lia | exact Hne
                           | intros i Hi Hij Hik; apply Hzero; lia | exact Hsum]).
        rewrite Hgm. lia.
Qed.

(* 由步长序列 g 生成数码：d 0 = 0，d (S n) = d n + g n *)
Fixpoint digitsOf (g : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => digitsOf g k + g k
  end.

(* 数码即前缀和 *)
Lemma digitsOf_prefix : forall (g : nat -> Z) (n : nat), digitsOf g n = sumF g n.
Proof.
  intros g n; induction n as [|m IH]; cbn [digitsOf sumF].
  - reflexivity.
  - rewrite IH; reflexivity.
Qed.

(* 步长差引理 *)
Lemma digitsOf_step : forall (g : nat -> Z) (i : nat),
  digitsOf g (S i) - digitsOf g i = g i.
Proof. intros g i; cbn [digitsOf]; ring. Qed.

(* (a·k) mod k = 0（k ≠ 0） *)
Lemma mul_mod_self : forall a k : Z, k <> 0%Z -> Z.modulo (a * k) k = 0%Z.
Proof.
  intros a k Hk.
  rewrite Z.mul_mod by exact Hk.
  rewrite (Z.mod_same k Hk), Z.mul_0_r.
  apply Zmod_0_l.
Qed.

(* ===== 候选一：缺陷向量完全分类 ===== *)

(* 第 i 条缝的缺陷：δ_i = (b-1)·(d (S i) - d i) - (d (b-1) - d 0) *)
Definition Defect (b : nat) (d : nat -> Z) (i : nat) : Z :=
  (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat).

(* 必要性一（共享）：任何数码组的缺陷和为零（telescoping） *)
Theorem defect_sum_zero : forall (b : nat) (d : nat -> Z), (2 <= b)%nat ->
  sumF (Defect b d) (b-1)%nat = 0%Z.
Proof.
  intros b d hb.
  assert (hB1 : (Z.of_nat b - 1) = Z.of_nat (b-1)) by lia.
  assert (h : sumF (Defect b d) (b-1)%nat
      = sumF (fun i => (Z.of_nat b - 1) * (d (S i) - d i)
                        - (d (b-1)%nat - d 0%nat)) (b-1)%nat)
    by reflexivity.
  rewrite h, sumF_sub, hB1.
  rewrite (gapSum_scaled d (Z.of_nat (b-1)) (b-1)%nat).
  ring.
Qed.

(* 必要性二（Z 专属）：整数数码的缺陷两两模 (b-1) 同余 *)
Theorem defect_cong : forall (b : nat) (d : nat -> Z) (i j : nat), (2 <= b)%nat ->
  Z.modulo (Defect b d i - Defect b d j) (Z.of_nat b - 1) = 0%Z.
Proof.
  intros b d i j hb.
  unfold Defect.
  assert (e : (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat)
            - ((Z.of_nat b - 1) * (d (S j) - d j) - (d (b-1)%nat - d 0%nat))
          = (Z.of_nat b - 1) * ((d (S i) - d i) - (d (S j) - d j))) by ring.
  rewrite e, Z.mul_comm.
  apply mul_mod_self. lia.
Qed.

(* Z 充分性构造核：给定步长 g 满足 (b-1)·g_i = δ_i - δ_0 与 Σδ = 0，
   则前缀和数码实现 δ。 *)
Theorem realize_aux : forall (b : nat) (δ g : nat -> Z) (c : Z),
  (2 <= b)%nat -> c <> 0%Z -> (Z.of_nat b - 1) = c ->
  (forall i, (i < b - 1)%nat -> c * g i = δ i - δ 0%nat) ->
  sumF δ (b-1)%nat = 0%Z ->
  forall i, (S i < b)%nat -> δ i = Defect b (digitsOf g) i.
Proof.
  intros b δ g c hb hc hB1 hkey hsum i hi.
  assert (hK : sumF g (b-1)%nat = - δ 0%nat).
  { assert (h1 : c * sumF g (b-1)%nat
             = sumF δ (b-1)%nat - Z.of_nat (b-1) * δ 0%nat).
    { rewrite (sumF_scale g c (b-1)%nat).
      rewrite (sumF_congr (fun i => c * g i) (fun i => δ i - δ 0%nat) (b-1)%nat)
        by (intros j Hj; apply hkey; exact Hj).
      apply sumF_sub. }
    assert (hB1' : Z.of_nat (b-1) = c) by lia.
    rewrite hsum, hB1' in h1.
    assert (h2 : c * (sumF g (b-1)%nat + δ 0%nat) = 0%Z).
    { rewrite Z.mul_add_distr_l. lia. }
    apply Z.mul_eq_0 in h2. destruct h2 as [H0|H0].
    - exfalso; exact (hc H0).
    - lia. }
  unfold Defect.
  rewrite hB1, digitsOf_step, (digitsOf_prefix g (b-1)%nat).
  replace (digitsOf g 0%nat) with 0%Z by reflexivity.
  rewrite hK, (hkey i (ltac:(lia))).
  lia.
Qed.

(* Z 充分性：Σδ = 0 且全体 δ_i 模 (b-1) 同余（与 δ_0 同余即可）
   ⟹ 存在整数数码组实现 δ。 *)
Theorem defect_realize_Z : forall (b : nat) (δ : nat -> Z), (2 <= b)%nat ->
  sumF δ (b-1)%nat = 0%Z ->
  (forall i, (i < b - 1)%nat ->
    Z.modulo (δ i - δ 0%nat) (Z.of_nat b - 1) = 0%Z) ->
  exists d : nat -> Z, forall i, (S i < b)%nat -> δ i = Defect b d i.
Proof.
  intros b δ hb hsum hcong.
  exists (digitsOf (fun i => (δ i - δ 0%nat) / (Z.of_nat b - 1))).
  apply (realize_aux b δ _ (Z.of_nat b - 1) hb).
  - lia.
  - reflexivity.
  - intros i Hi.
    assert (Hdiv : Z.of_nat b - 1 <> 0) by lia.
    assert (Hx := Z.div_mod (δ i - δ 0%nat) (Z.of_nat b - 1) Hdiv).
    rewrite (hcong i Hi) in Hx.
    lia.
  - exact hsum.
Qed.

(* 缺陷向量完全分类（Z 版）：δ 可由整数数码组实现
   ⟺ Σδ = 0 且 δ 两两模 (b-1) 同余。 *)
Theorem defect_classify_Z : forall (b : nat) (δ : nat -> Z), (2 <= b)%nat ->
  ((exists d : nat -> Z, forall i, (S i < b)%nat -> δ i = Defect b d i) <->
   (sumF δ (b-1)%nat = 0%Z /\
    forall i j, (i < b - 1)%nat -> (j < b - 1)%nat ->
      Z.modulo (δ i - δ j) (Z.of_nat b - 1) = 0%Z)).
Proof.
  intros b δ hb.
  split.
  - intros [d hd]. split.
    + assert (Hc : sumF δ (b-1)%nat = sumF (Defect b d) (b-1)%nat).
      { apply sumF_congr. intros i Hi. apply hd. lia. }
      rewrite Hc. apply defect_sum_zero. exact hb.
    + intros i j Hi Hj.
      rewrite (hd i (ltac:(lia))), (hd j (ltac:(lia))).
      apply (defect_cong b d i j hb).
  - intros [Hsum Hcong].
    apply (defect_realize_Z b δ hb Hsum).
    intros i Hi. apply (Hcong i 0%nat Hi (ltac:(lia))).
Qed.

(* Q 充分性：Σδ = 0 ⟹ 存在有理数数码组实现 δ
   （公共分母编码：分子 e、分母 c ≠ 0，缺陷按 c·δ_i 匹配）。 *)
Theorem defect_realize_Q : forall (b : nat) (δ : nat -> Z), (2 <= b)%nat ->
  sumF δ (b-1)%nat = 0%Z ->
  exists (e : nat -> Z) (c : Z), c <> 0%Z /\
    forall i, (S i < b)%nat ->
      (Z.of_nat b - 1) * (e (S i) - e i) - (e (b-1)%nat - e 0%nat) = c * δ i.
Proof.
  intros b δ hb hsum.
  exists (digitsOf δ), (Z.of_nat b - 1).
  split; [lia | intros i hi].
  rewrite digitsOf_step, (digitsOf_prefix δ (b-1)%nat).
  replace (digitsOf δ 0%nat) with 0%Z by reflexivity.
  rewrite hsum.
  ring.
Qed.

(* ===== 候选二：最小强制集刻画（b-2 是精确阈值） ===== *)

(* 阈值正方向：恰 b-2 条精确缝（除 j 外全部）即强制等差。 *)
Theorem b_minus_2_forces_arith : forall (b : nat) (d : nat -> Z) (j : nat),
  (2 <= b)%nat -> (S j < b)%nat ->
  (forall i, (S i < b)%nat -> (i <> j)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat) ->
  exists t : Z, forall i, (S i < b)%nat -> d (S i) = d i + t.
Proof.
  intros b d j hb hj h.
  assert (htrans := exact_seams_trans b d j hb hj h).
  assert (hall : forall i, (S i < b)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat).
  { intros i Hi. destruct (Nat.eq_dec i j) as [Heq|Hne].
    - subst i; exact htrans.
    - exact (h i Hi Hne). }
  apply (nogap_arith b d hb).
  intros i Hi. assert (H := hall i Hi). lia.
Qed.

(* 双尖峰步长：j 处 +1、k 处 -1、其余 0 *)
Definition spike2 (j k : nat) : nat -> Z :=
  fun i => if Nat.eq_dec i j then 1%Z
           else if Nat.eq_dec i k then (-1)%Z else 0%Z.

Lemma spike2_j : forall j k : nat, spike2 j k j = 1%Z.
Proof.
  intros j k; unfold spike2.
  destruct (Nat.eq_dec j j); [reflexivity | lia].
Qed.

Lemma spike2_k : forall j k : nat, (j : nat) <> k -> spike2 j k k = (-1)%Z.
Proof.
  intros j k Hne; unfold spike2.
  destruct (Nat.eq_dec k j) as [Heq|Hne'].
  - exfalso; exact (Hne (eq_sym Heq)).
  - destruct (Nat.eq_dec k k); [reflexivity | lia].
Qed.

Lemma spike2_other : forall (j k i : nat), (i <> j)%nat -> (i <> k)%nat ->
  spike2 j k i = 0%Z.
Proof.
  intros j k i Hj Hk; unfold spike2.
  destruct (Nat.eq_dec i j) as [E|E]; [exfalso; exact (Hj E) |].
  destruct (Nat.eq_dec i k) as [E2|E2]; [exfalso; exact (Hk E2) | reflexivity].
Qed.

(* 阈值负方向（反例）：任意指定两条缝 j ≠ k 不精确，存在非等差数码组
   使其余全部精确——少于 b-2 条精确缝不强制。 *)
Theorem two_defects_realize : forall (b : nat) (j k : nat), (3 <= b)%nat ->
  (S j < b)%nat -> (S k < b)%nat -> (j : nat) <> k ->
  exists d : nat -> Z,
    (forall i, (S i < b)%nat -> (i <> j)%nat -> (i <> k)%nat ->
      (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat) /\
    (Z.of_nat b - 1) * (d (S j) - d j) <> d (b-1)%nat - d 0%nat /\
    (Z.of_nat b - 1) * (d (S k) - d k) <> d (b-1)%nat - d 0%nat.
Proof.
  intros b j k hb hj hk hne.
  assert (hz : sumF (spike2 j k) (b-1)%nat = 0%Z).
  { apply (sumF_two_spikes (spike2 j k) (b-1)%nat j k).
    - lia.
    - lia.
    - exact hne.
    - intros i Hi Hij Hik. apply spike2_other; lia.
    - rewrite spike2_j, (spike2_k j k hne). ring. }
  assert (hM : digitsOf (spike2 j k) (b-1)%nat
             - digitsOf (spike2 j k) 0%nat = 0%Z).
  { rewrite (digitsOf_prefix (spike2 j k) (b-1)%nat).
    replace (digitsOf (spike2 j k) 0%nat) with 0%Z by reflexivity.
    rewrite hz. ring. }
  exists (digitsOf (spike2 j k)).
  repeat split.
  - intros i Hi Hij Hik.
    rewrite digitsOf_step, hM, (spike2_other j k i Hij Hik). lia.
  - rewrite digitsOf_step, hM, spike2_j. lia.
  - rewrite digitsOf_step, hM, (spike2_k j k hne). lia.
Qed.

(* ===== 与既有定理的对接 ===== *)

(* 反例数码组确非等差：spike2 构造的步长在 j、k 两处取 1 与 -1，
   不可能恒等于同一 t——与 b_minus_2_forces_arith 的正方向合起来，
   「最小强制集 = b-2」的刻画完整。 *)
Corollary spike2_not_arith : forall (b : nat) (j k : nat), (3 <= b)%nat ->
  (S j < b)%nat -> (S k < b)%nat -> (j : nat) <> k ->
  ~ exists t : Z, forall i, (S i < b)%nat ->
    digitsOf (spike2 j k) (S i) = digitsOf (spike2 j k) i + t.
Proof.
  intros b j k hb hj hk hne [t ht].
  assert (Hj : spike2 j k j = t).
  { assert (H := ht j hj).
    assert (Hstep := digitsOf_step (spike2 j k) j).
    lia. }
  assert (Hk : spike2 j k k = t).
  { assert (H := ht k hk).
    assert (Hstep := digitsOf_step (spike2 j k) k).
    lia. }
  rewrite spike2_j in Hj.
  rewrite (spike2_k j k hne) in Hk.
  lia.
Qed.
