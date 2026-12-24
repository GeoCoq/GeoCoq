Require Export GeoCoq.Main.Tarski_dev.Ch02_cong.

Section T2_1.

Context {Tn: Tarski_neutral}.

Lemma bet_col : forall A B C,
  betweenNonStrict A B C -> collinear A B C.
Proof. intros A B C H; unfold collinear; auto. Qed.

Lemma between_trivial : forall A B,
  betweenNonStrict A B B.
Proof.
intros A B; destruct (segment_construction A B B B) as [X [HB HC]].
assert (HBX : B = X) by (apply (cong_identity B X B), HC).
subst X; exact HB.
Qed.

Lemma between_symmetry : forall A B C,
  betweenNonStrict A B C -> betweenNonStrict C B A.
Proof.
intros A B C HB1.
assert (HB2 : betweenNonStrict B C C) by (apply between_trivial).
destruct (inner_pasch A B C B C HB1 HB2) as [I [HB3 HB4]].
apply between_identity in HB3; subst; assumption.
Qed.

Lemma between_trivial2 : forall A B,
  betweenNonStrict A A B.
Proof. intros A B; apply between_symmetry, between_trivial. Qed.

Lemma between_equality : forall A B C,
  betweenNonStrict A B C -> betweenNonStrict B A C ->
  A = B.
Proof.
intros A B C HB1 HB2.
destruct (inner_pasch A B C B A HB1 HB2) as [I [HB3 HB4]].
apply between_identity in HB3, HB4; congruence.
Qed.

Lemma between_equality_2 : forall A B C,
  betweenNonStrict A B C -> betweenNonStrict A C B ->
  B = C.
Proof.
intros A B C HB1 HB2.
apply between_equality with A; apply between_symmetry; assumption.
Qed.

Lemma between_inner_transitivity : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict B C D ->
  betweenNonStrict A B C.
Proof.
intros A B C D HB1 HB2.
destruct (inner_pasch A B D B C HB1 HB2) as [X [HB3 HB4]].
apply between_identity in HB3; subst X; apply between_symmetry; exact HB4.
Qed.

Lemma between_exchange3 : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A C D -> betweenNonStrict B C D.
Proof.
intros A B C D HB1 HB2.
apply between_symmetry, (between_inner_transitivity D C B A);
apply between_symmetry; assumption.
Qed.

End T2_1.

Section T2_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma outer_transitivity_between2 : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict B C D -> B <> C ->
  betweenNonStrict A C D.
Proof.
intros A B C D HB1 HB2 HD.
destruct (segment_construction A C C D) as [X [HB3 HC]].
assert (HXD : X = D); [|subst X; exact HB3].
apply (construction_uniqueness B C C D X D);
[exact HD|apply (between_exchange3 A B C X); assumption|exact HC|exact HB2|
 apply cong_reflexivity].
Qed.

Lemma between_exchange2 : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict B C D ->
  betweenNonStrict A C D.
Proof.
intros A B C D HB1 HB2.
destruct (eq_dec_points B C) as [HBC|HBC]; [subst C; exact HB1|].
apply (outer_transitivity_between2 A B C D);
[apply (between_inner_transitivity A B C D)| |]; assumption.
Qed.

Lemma outer_transitivity_between : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict B C D -> B <> C ->
  betweenNonStrict A B D.
Proof.
intros A B C D HB1 HB2 HD.
apply between_symmetry, (outer_transitivity_between2 D C B A);
[apply between_symmetry, HB2|apply between_symmetry, HB1|].
intro HCB; apply HD, eq_sym, HCB.
Qed.

Lemma between_exchange4 : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A C D ->
  betweenNonStrict A B D.
Proof.
intros A B C D HB1 HB2.
apply between_symmetry, (between_exchange2 D C B A);
apply between_symmetry; assumption.
Qed.

Lemma l3_9_4 : forall A1 A2 A3 A4,
  Bet_4 A1 A2 A3 A4 -> Bet_4 A4 A3 A2 A1.
Proof.
intros A1 A2 A3 A4 [HB1 [HB2 [HB3 HB4]]].
repeat split; apply between_symmetry; assumption.
Qed.

Lemma l3_17 : forall A B C A' B' P,
  betweenNonStrict A B C -> betweenNonStrict A' B' C ->
  betweenNonStrict A P A' ->
  exists Q, betweenNonStrict P Q C /\ betweenNonStrict B Q B'.
Proof.
intros A B C A' B' P HB1 HB2 HB3.
assert (HD : exists Q', betweenNonStrict B' Q' A /\ betweenNonStrict P Q' C)
  by (apply (inner_pasch C A A' B' P); [apply between_symmetry, HB2|exact HB3]).
destruct HD as [Q' [HB4 HB5]].
assert (HD : exists Q, betweenNonStrict B Q B' /\ betweenNonStrict Q' Q C)
  by (apply (inner_pasch C B' A B Q'); [apply between_symmetry, HB1|exact HB4]).
destruct HD as [Q [HB6 HB7]].
exists Q; split; [apply (between_exchange2 P Q' Q C); assumption|exact HB6].
Qed.

(** The prove the former version of lower dimension axiom for compatibility. *)

Lemma lower_dim_ex :
  exists A B C,
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B).
Proof. exists PA, PB, PC; apply lower_dim. Qed.

Lemma two_distinct_points :
  exists X, exists Y : Tpoint, X <> Y.
Proof.
destruct lower_dim_ex as [A [B [C HNC]]]; exists A, B.
intro HAB; subst B; apply HNC; left; apply between_trivial2.
Qed.

Lemma point_construction_different : forall A B,
  exists C, betweenNonStrict A B C /\ B <> C.
Proof.
intros A B; destruct two_distinct_points as [X [Y HD]].
destruct (segment_construction A B X Y) as [F [HB HC]].
exists F; split; [exact HB|intro HBF; subst F].
apply HD, (cong_reverse_identity B), HC.
Qed.

End T2_2.

(** Some tactics *)

#[global]
Hint Resolve between_symmetry between_inner_transitivity between_exchange3
             outer_transitivity_between2 between_exchange2
             outer_transitivity_between between_exchange4 : between.
#[global]
Hint Resolve between_trivial between_trivial2 : between_no_eauto.

Ltac eBetween := eauto with between.
Ltac Between := auto with between between_no_eauto.

Ltac not_exist_hyp_perm_col A B C :=
  not_exist_hyp (collinear A B C); not_exist_hyp (collinear A C B);
  not_exist_hyp (collinear B A C); not_exist_hyp (collinear B C A);
  not_exist_hyp (collinear C A B); not_exist_hyp (collinear C B A).

Ltac assert_cols :=
repeat
  match goal with
  | H : betweenNonStrict ?X1 ?X2 ?X3 |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      assert (collinear X1 X2 X3) by (apply bet_col;apply H)
 end.

Ltac clean_trivial_hyps :=
  repeat
  match goal with
   | H : congruent ?X1 ?X1 ?X2 ?X2 |- _ => clear H
   | H : congruent ?X1 ?X2 ?X2 ?X1 |- _ => clear H
   | H : congruent ?X1 ?X2 ?X1 ?X2 |- _ => clear H
   | H : betweenNonStrict ?X1 ?X1 ?X2      |- _ => clear H
   | H : betweenNonStrict ?X2 ?X1 ?X1      |- _ => clear H
   | H : collinear ?X1 ?X1 ?X2      |- _ => clear H
   | H : collinear ?X2 ?X1 ?X1      |- _ => clear H
   | H : collinear ?X1 ?X2 ?X1      |- _ => clear H
end.

Ltac clean_reap_hyps_step_ch03 :=
  match goal with
   | H : collinear ?A ?B ?C,     H2 : collinear ?A ?C ?B     |- _ => clear H2
   | H : collinear ?A ?B ?C,     H2 : collinear ?B ?A ?C     |- _ => clear H2
   | H : collinear ?A ?B ?C,     H2 : collinear ?B ?C ?A     |- _ => clear H2
   | H : collinear ?A ?B ?C,     H2 : collinear ?C ?B ?A     |- _ => clear H2
   | H : collinear ?A ?B ?C,     H2 : collinear ?C ?A ?B     |- _ => clear H2
   | H : betweenNonStrict ?A ?B ?C,
     H2 : betweenNonStrict ?C ?B ?A     |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?A ?B ?D ?C |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?C ?D ?A ?B |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?C ?D ?B ?A |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?D ?C ?B ?A |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?D ?C ?A ?B |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?B ?A ?C ?D |- _ => clear H2
   | H : congruent ?A ?B ?C ?D, H2 : congruent ?B ?A ?D ?C |- _ => clear H2
   | H : ?A <> ?B,         H2 : ?B <> ?A         |- _ => clear H2
  end.

Ltac clean_reap_hyps := clean_duplicated_hyps; repeat clean_reap_hyps_step_ch03.

Ltac clean := clean_trivial_hyps; clean_reap_hyps.

Ltac treat_equalities_eq :=
  match goal with
  | H : ?X1 = ?X2 |- _ => subst X2
  end.

Ltac treat_equalities_step_ch03 :=
  match goal with
  | H : congruent ?X3 ?X3 ?X1 ?X2                                 |- _ =>
       apply cong_symmetry in H; apply cong_identity in H;
       subst X2
  | H : congruent ?X1 ?X2 ?X3 ?X3                                 |- _ =>
       apply cong_identity in H;
       subst X2
  | H : betweenNonStrict ?X1 ?X2 ?X1                              |- _ =>
       apply between_identity in H;
       subst X2
  | H : betweenNonStrict ?A ?B ?C, H2 : betweenNonStrict ?B ?A ?C |- _ =>
       let T := fresh in
       assert (T : A = B) by (apply (between_equality A B C); Between);
       subst A
  | H : betweenNonStrict ?A ?B ?C, H2 : betweenNonStrict ?A ?C ?B |- _ =>
       let T := fresh in
       assert (T : B = C) by (apply (between_equality_2 A B C); Between);
       subst B
  | H : betweenNonStrict ?A ?B ?C, H2 : betweenNonStrict ?C ?A ?B |- _ =>
       let T := fresh in
       assert (T : A = B) by (apply (between_equality A B C); Between);
       subst A
  | H : betweenNonStrict ?A ?B ?C, H2 : betweenNonStrict ?B ?C ?A |- _ =>
       let T := fresh in
       assert (T : B = C) by (apply (between_equality_2 A B C); Between);
       subst B
  end.

Ltac treat_equalities :=
  repeat (first [treat_equalities_eq|treat_equalities_step_ch03]; clean).

Ltac show_distinct X Y := assert (X <> Y); [intro; treat_equalities|idtac].