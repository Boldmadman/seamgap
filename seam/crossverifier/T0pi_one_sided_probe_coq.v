(* T0pi_one_sided_probe_coq.v
   单边无缝定理 + 精确缝传递的 Coq 移植探针（2026-12-08）
   对应 Lean: T0pi_one_sided_probe.lean（exp_seam_crossverifier/）
   纯 stdlib（ZArith + Lia），构造性证明：核心论证只用
   前缀和归纳、Z.mul_eq_0（对 Z 可判定分类）与 ring/lia 线性步骤，
   不依赖排中律或经典选择。 *)

Require Import ZArith Lia.
Open Scope Z_scope.

(* ===== 前缀和与基本引理 ===== *)

(* 前缀和：sumF f n = Σ_{i<n} f i *)
Fixpoint sumF (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S k => sumF f k + f k
  end.

(* telescoping（缩放版）：Σ_{i<k} a·(d(S i) - d i) = a·(d k - d 0%nat) *)
Lemma gapSum_scaled : forall (d : nat -> Z) (a : Z) (k : nat),
  sumF (fun i => a * (d (S i) - d i)) k = a * (d k - d 0%nat).
Proof.
  intros d a k; induction k as [|n IH]; cbn [sumF].
  - ring.
  - rewrite IH; ring.
Qed.

(* 逐项上界求和：每项 ≤ c 则 Σ ≤ n·c *)
Lemma sumF_le : forall (f : nat -> Z) (c : Z) (n : nat),
  (forall i, (i < n)%nat -> f i <= c) -> sumF f n <= Z.of_nat n * c.
Proof.
  intros f c n; induction n as [|m IH]; intros H; cbn [sumF].
  - lia.
  - assert (H1 : sumF f m <= Z.of_nat m * c) by (apply IH; intros; apply H; lia).
    assert (H2 : f m <= c) by (apply H; lia).
    lia.
Qed.

(* 逐项下界求和：每项 ≥ c 则 Σ ≥ n·c *)
Lemma sumF_ge : forall (f : nat -> Z) (c : Z) (n : nat),
  (forall i, (i < n)%nat -> f i >= c) -> sumF f n >= Z.of_nat n * c.
Proof.
  intros f c n; induction n as [|m IH]; intros H; cbn [sumF].
  - lia.
  - assert (H1 : sumF f m >= Z.of_nat m * c) by (apply IH; intros; apply H; lia).
    assert (H2 : f m >= c) by (apply H; lia).
    lia.
Qed.

(* 和钉死引理（上界版）：n 项每项 ≤ c 且 Σ = n·c，则每项 = c *)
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

(* 和钉死引理（下界版）：n 项每项 ≥ c 且 Σ = n·c，则每项 = c *)
Lemma sum_eq_const_each_ge : forall (f : nat -> Z) (n : nat) (c : Z),
  (forall i, (i < n)%nat -> f i >= c) -> sumF f n = Z.of_nat n * c ->
  forall i, (i < n)%nat -> f i = c.
Proof.
  intros f n; induction n as [|m IH]; intros c H1 H2 i Hi.
  - lia.
  - cbn [sumF] in H2.
    assert (Hm : f m >= c) by (apply H1; lia).
    assert (Hs : sumF f m >= Z.of_nat m * c)
      by (apply sumF_ge; intros; apply H1; lia).
    destruct (Nat.eq_dec i m) as [Heq|Hne].
    + subst i; lia.
    + assert (Heq2 : sumF f m = Z.of_nat m * c) by lia.
      apply (IH c); [intros j Hj; apply H1; lia | exact Heq2 | lia].
Qed.

(* ===== 引理一：单边无缝定理 ===== *)

(* 单边无缝定理（无缝方向）：只需 (b-1)·g_i ≤ M 对所有 i（允许重叠），
   即推出数码等差。 *)
Theorem nogap_arith : forall (b : nat) (d : nat -> Z), (2 <= b)%nat ->
  (forall i, (S i < b)%nat -> (Z.of_nat b - 1) * (d (S i) - d i) <= d (b-1)%nat - d 0%nat) ->
  exists t : Z, forall i, (S i < b)%nat -> d (S i) = d i + t.
Proof.
  intros b d hb h.
  assert (hB1 : (Z.of_nat b - 1) = Z.of_nat (b-1)) by lia.
  assert (hB0 : (Z.of_nat b - 1) <> 0) by lia.
  assert (hM : forall i, (i < b - 1)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat).
  { intros i Hi.
    assert (Hsum : sumF (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)
             = Z.of_nat (b-1) * (d (b-1)%nat - d 0%nat)).
    { rewrite hB1. apply gapSum_scaled. }
    apply (sum_eq_const_each_le
      (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)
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

(* 单边无缝定理（不重叠方向）：只需 (b-1)·g_i ≥ M 对所有 i（允许留缝），
   也推出数码等差。 *)
Theorem nooverlap_arith : forall (b : nat) (d : nat -> Z), (2 <= b)%nat ->
  (forall i, (S i < b)%nat -> (Z.of_nat b - 1) * (d (S i) - d i) >= d (b-1)%nat - d 0%nat) ->
  exists t : Z, forall i, (S i < b)%nat -> d (S i) = d i + t.
Proof.
  intros b d hb h.
  assert (hB1 : (Z.of_nat b - 1) = Z.of_nat (b-1)) by lia.
  assert (hB0 : (Z.of_nat b - 1) <> 0) by lia.
  assert (hM : forall i, (i < b - 1)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat).
  { intros i Hi.
    assert (Hsum : sumF (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)
             = Z.of_nat (b-1) * (d (b-1)%nat - d 0%nat)).
    { rewrite hB1. apply gapSum_scaled. }
    apply (sum_eq_const_each_ge
      (fun i => (Z.of_nat b - 1) * (d (S i) - d i)) (b-1)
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

(* ===== 引理二：精确缝传递（b-2 不可能） ===== *)

(* 缺陷和引理：Σ_{i<n} (f i - c) = Σ f i - n·c *)
Lemma sumF_sub : forall (f : nat -> Z) (c : Z) (n : nat),
  sumF (fun i => f i - c) n = sumF f n - Z.of_nat n * c.
Proof.
  intros f c n; induction n as [|m IH]; cbn [sumF].
  - lia.
  - rewrite IH; lia.
Qed.

(* 全零前缀和 *)
Lemma sumF_zero_all : forall (f : nat -> Z) (n : nat),
  (forall i, (i < n)%nat -> f i = 0) -> sumF f n = 0.
Proof.
  intros f n; induction n as [|m IH]; intros H; cbn [sumF].
  - reflexivity.
  - rewrite IH by (intros; apply H; lia).
    rewrite (H m (ltac:(lia))); ring.
Qed.

(* 除一个零则和即该元素：n 项和为零，除 j 外全零，则 f j = 0 *)
Lemma sum_zero_except : forall (f : nat -> Z) (n : nat) (j : nat), (j < n)%nat ->
  sumF f n = 0 -> (forall i, (i < n)%nat -> i <> j -> f i = 0) -> f j = 0.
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

(* 引理二（精确缝传递）：除第 j 条缝外全部精确，则第 j 条也精确。
   推论：恰好 b-2 条精确缝的数码组不存在。 *)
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
            (b-1) = 0).
  { rewrite sumF_sub, hB1.
    rewrite (gapSum_scaled d (Z.of_nat (b-1)) (b-1)).
    ring. }
  assert (hexc : forall i, (i < b - 1)%nat -> (i <> j)%nat ->
    (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat) = 0).
  { intros i Hi Hne. assert (H := h i (ltac:(lia)) Hne). lia. }
  assert (hdelta := sum_zero_except
    (fun i => (Z.of_nat b - 1) * (d (S i) - d i) - (d (b-1)%nat - d 0%nat))
    (b-1) j (ltac:(lia)) hsum0 hexc).
  cbv beta in hdelta.
  lia.
Qed.

(* ===== 与既有定理的对接 ===== *)

(* seam_iff_arith 的无缝方向：取等条件弱于单边条件，结论相容。 *)
Corollary seam_iff_arith_one_direction : forall (b : nat) (d : nat -> Z), (2 <= b)%nat ->
  (forall i, (S i < b)%nat -> (Z.of_nat b - 1) * (d (S i) - d i) = d (b-1)%nat - d 0%nat) ->
  exists t : Z, forall i, (S i < b)%nat -> d (S i) = d i + t.
Proof.
  intros b d hb h. apply (nogap_arith b d hb).
  intros i Hi. assert (H := h i Hi). lia.
Qed.
