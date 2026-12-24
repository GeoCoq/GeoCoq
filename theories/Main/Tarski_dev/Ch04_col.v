Require Export GeoCoq.Main.Tarski_dev.Ch04_cong_bet.

Section T4.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma col_permutation_1 : forall A B C,
  collinear A B C -> collinear B C A.
Proof.
intros A B C HC; destruct HC as [HB|HC]; [right; right; Between|].
destruct HC as [HB|HB]; [left|right; left]; Between.
Qed.

Lemma col_permutation_2 : forall A B C,
  collinear A B C -> collinear C A B.
Proof.
intros A B C HC; destruct HC as [HB|HC]; [right; left; apply HB|].
destruct HC as [HB|HB]; [right; right|left]; Between.
Qed.

Lemma col_permutation_3 : forall A B C,
  collinear A B C -> collinear C B A.
Proof.
intros A B C HC; destruct HC as [HB|HC]; [left; Between|].
destruct HC as [HB|HB]; [right; right|right; left]; Between.
Qed.

Lemma col_permutation_4 : forall A B C,
  collinear A B C -> collinear B A C.
Proof.
intros A B C HC; destruct HC as [HB|HC]; [right; right; Between|].
destruct HC as [HB|HB]; [right; left|left]; Between.
Qed.

Lemma col_permutation_5 : forall A B C,
  collinear A B C -> collinear A C B.
Proof.
intros A B C HC; destruct HC as [HB|HC]; [right; left; Between|].
destruct HC as [HB|HB]; [left|right; right]; Between.
Qed.

Lemma not_col_permutation_1 : forall A B C,
  ~ collinear A B C -> ~ collinear B C A.
Proof. intros A B C HNC HC; apply HNC, col_permutation_2, HC. Qed.

Lemma not_col_permutation_2 : forall A B C,
  ~ collinear A B C -> ~ collinear C A B.
Proof. intros A B C HNC HC; apply HNC, col_permutation_1, HC. Qed.

Lemma not_col_permutation_3 : forall A B C,
  ~ collinear A B C -> ~ collinear C B A.
Proof. intros A B C HNC HC; apply HNC, col_permutation_3, HC. Qed.

Lemma not_col_permutation_4 : forall A B C,
  ~ collinear A B C -> ~ collinear B A C.
Proof. intros A B C HNC HC; apply HNC, col_permutation_4, HC. Qed.

Lemma not_col_permutation_5 : forall A B C,
  ~ collinear A B C -> ~ collinear A C B.
Proof. intros A B C HNC HC; apply HNC, col_permutation_5, HC. Qed.

Lemma col_trivial_1 : forall A B,
  collinear A A B.
Proof. unfold collinear; intros; Between. Qed.

Lemma col_trivial_2 : forall A B,
  collinear A B B.
Proof. unfold collinear; intros; Between. Qed.

Lemma col_trivial_3 : forall A B,
  collinear A B A.
Proof. unfold collinear; intros; Between. Qed.

Lemma l4_13 : forall A B C A' B' C',
  collinear A B C -> congruentTriangles A B C A' B' C' -> collinear A' B' C'.
Proof.
unfold collinear; intros A B C A' B' C' HC.
repeat (destruct HC as [HB|HC]; eauto 6 using l4_6 with cong3).
Qed.

Lemma l4_14 : forall A B C A' B',
  collinear A B C -> congruent A B A' B' ->
  exists C', congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' [HB|[HB|HB]] HC.
- destruct (segment_construction A' B' B C) as [C' []].
  exists C'; repeat split; [Cong|eapply l2_11; eCong|Cong].
- destruct (l4_5 A C B A' B' (between_symmetry B C A HB) HC) as [C' []].
  exists C'; auto with cong3.
- destruct (segment_construction B' A' A C) as [C' []].
  exists C'; repeat split; [Cong..|eapply l2_11; eBetween; Cong].
Qed.

Lemma l4_16 : forall A B C D A' B' C' D',
  FSC A B C D A' B' C' D' -> A <> B -> congruent C D C' D'.
Proof.
intros A B C D A' B' C' D' [[HB|[HB|HB]] [[HC1 [HC2 HC3]] [HC4 HC5]]] HAB.
- apply (five_segment A A' B B'); Cong.
  apply (l4_6 A B C A' B' C'); [|split]; Cong.
- apply (l4_2 B C A D B' C' A' D'); repeat split; Cong.
  apply (l4_6 B C A B' C' A'); repeat split; Cong.
- apply (five_segment B B' A A'); [..|Between| |]; Cong.
  apply (l4_6 B A C B' A' C'); repeat split; Cong; Between.
Qed.

Lemma l4_17 : forall A B C P Q,
  A <> B ->
  collinear A B C ->
  congruent A P A Q -> congruent B P B Q ->
  congruent C P C Q.
Proof.
intros A B C P Q HAB HC HC1 HC2.
apply (l4_16 A B C P A B C Q); [repeat split; Cong|auto].
Qed.

Lemma l4_18 : forall A B C C',
  A <> B ->
  collinear A B C ->
  congruent A C A C' -> congruent B C B C' ->
  C = C'.
Proof.
intros A B C C' HAB HC HC1 HC2; apply (cong_identity C C' C), (l4_17 A B); Cong.
Qed.

Lemma l4_19 : forall A B C C',
  betweenNonStrict A C B ->
  congruent A C A C' -> congruent B C B C' ->
  C = C'.
Proof.
intros A B C C' HB HC1 HC2.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; reflexivity|].
apply (l4_18 A B); [auto|apply col_permutation_5, bet_col, HB|Cong..].
Qed.

End T4.

#[global]
Hint Resolve bet_col col_permutation_1 col_permutation_2
col_permutation_3 col_permutation_4 col_permutation_5 : col.
#[global]
Hint Resolve not_col_permutation_1 not_col_permutation_2
             not_col_permutation_3 not_col_permutation_4
             not_col_permutation_5 : col.
#[global]
Hint Immediate col_trivial_1 col_trivial_2 col_trivial_3: col.

Ltac Col := auto 3 with col.
Ltac Col5 := auto with col.