Require Export GeoCoq.Elements.OriginalProofs.euclidean_ColR.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angledistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthannotequal.
Require Export GeoCoq.Elements.OriginalProofs.lemma_raystrict.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ray2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_meetpermute.

(** In this file we define the [assert_diffs] tactic, which adds to the
    context the disequalities between points implied by the hypotheses,
    as in Tarski's development. *)

Section Euclid_diffs.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma nCol_neq : forall A B C,
  nCol A B C -> neq A B /\ neq B C /\ neq A C.
Proof.
intros A B C H; apply lemma_NCdistinct in H; spliter; repeat split; assumption.
Qed.

Lemma Out_neq : forall A B C,
  Out A B C -> neq A B /\ neq A C.
Proof.
intros A B C H; split;
[apply (lemma_ray2 A B C) | apply (lemma_raystrict A B C)]; assumption.
Qed.

Lemma Par_neq : forall A B C D,
  Par A B C D -> neq A B /\ neq C D.
Proof.
intros A B C D H; unfold Par in H; destruct H as [U [V [u [v [X H]]]]];
spliter; split; assumption.
Qed.

Lemma TP_neq : forall A B C D,
  TP A B C D -> neq A B /\ neq C D.
Proof.
intros A B C D H; unfold TP in H; spliter; split; assumption.
Qed.

Lemma Per_neq : forall A B C,
  Per A B C -> neq A B /\ neq B C.
Proof.
intros A B C H; unfold Per in H; destruct H as [X H]; spliter.
apply lemma_betweennotequal in H; spliter; split; assumption.
Qed.

Lemma Cong_neq_1 : forall A B C D,
  neq B A -> Cong A B C D -> neq C D.
Proof.
intros A B C D H1 H2.
apply (axiom_nocollapse A B C D); [apply lemma_inequalitysymmetric|]; assumption.
Qed.

Lemma Cong_neq_2 : forall A B C D,
  neq C D -> Cong A B C D -> neq A B.
Proof.
intros A B C D H1 H2.
apply (axiom_nocollapse C D A B); [|apply lemma_congruencesymmetric]; assumption.
Qed.

Lemma Cong_neq_3 : forall A B C D,
  neq D C -> Cong A B C D -> neq A B.
Proof.
intros A B C D H1 H2.
apply (Cong_neq_2 A B C D); [apply lemma_inequalitysymmetric|]; assumption.
Qed.

End Euclid_diffs.

(** [new_neq A B] fails if [A] and [B] are already known to be distinct. *)

Ltac new_neq A B :=
  match goal with
  | _ : neq A B |- _ => fail 1
  | _ : neq B A |- _ => fail 1
  | |- _ => idtac
  end.

(** Split a conjunction of disequalities, with names that do not clash with
    the names used in the proofs. *)

(** [dedup_diff H] removes the new hypothesis [H : neq A B] if [neq A B] or
    [neq B A] is already known: the context never contains two disequalities
    which are equal modulo permutation. *)

Ltac dedup_diff H :=
  match type of H with
  | neq ?A ?B =>
      match goal with
      | H' : neq A B |- _ => tryif constr_eq H H' then fail else clear H
      | H' : neq B A |- _ => tryif constr_eq H H' then fail else clear H
      | |- _ => idtac
      end
  | _ => idtac
  end.

Ltac destruct_diffs H :=
  match type of H with
  | _ /\ _ =>
      let H1 := fresh "Hdiff" in
      let H2 := fresh "Hdiff" in
      destruct H as [H1 H2]; dedup_diff H1; destruct_diffs H2
  | _ => dedup_diff H
  end.

Ltac add_diffs t :=
  let T := fresh "Hdiff" in assert (T := t); destruct_diffs T.

Ltac add_diff P t :=
  let T := fresh "Hdiff" in assert (T : P) by (exact t).

Ltac assert_diffs_normalize :=
  repeat match goal with
         | H : ~ eq ?A ?B |- _ => change (neq A B) in H
         end.

Ltac assert_diffs_step :=
  match goal with
  | H : BetS ?A ?B ?C |- _ =>
      first [new_neq A B | new_neq B C | new_neq A C];
      add_diffs (lemma_betweennotequal A B C H)
  | H : nCol ?A ?B ?C |- _ =>
      first [new_neq A B | new_neq B C | new_neq A C];
      add_diffs (nCol_neq A B C H)
  | H : Out ?A ?B ?C |- _ =>
      first [new_neq A B | new_neq A C];
      add_diffs (Out_neq A B C H)
  | H : CongA ?A ?B ?C ?a ?b ?c |- _ =>
      first [new_neq A B | new_neq B C | new_neq A C |
             new_neq a b | new_neq b c | new_neq a c];
      add_diffs (lemma_angledistinct A B C a b c H)
  | H : Lt ?A ?B ?C ?D |- _ =>
      first [new_neq A B | new_neq C D];
      add_diffs (lemma_lessthannotequal A B C D H)
  | H : Par ?A ?B ?C ?D |- _ =>
      first [new_neq A B | new_neq C D];
      add_diffs (Par_neq A B C D H)
  | H : TP ?A ?B ?C ?D |- _ =>
      first [new_neq A B | new_neq C D];
      add_diffs (TP_neq A B C D H)
  | H : Per ?A ?B ?C |- _ =>
      first [new_neq A B | new_neq B C];
      add_diffs (Per_neq A B C H)
  | H : Cong ?A ?B ?C ?D, H2 : neq ?A ?B |- _ =>
      new_neq C D; add_diff (neq C D) (axiom_nocollapse A B C D H2 H)
  | H : Cong ?A ?B ?C ?D, H2 : neq ?B ?A |- _ =>
      new_neq C D; add_diff (neq C D) (Cong_neq_1 A B C D H2 H)
  | H : Cong ?A ?B ?C ?D, H2 : neq ?C ?D |- _ =>
      new_neq A B; add_diff (neq A B) (Cong_neq_2 A B C D H2 H)
  | H : Cong ?A ?B ?C ?D, H2 : neq ?D ?C |- _ =>
      new_neq A B; add_diff (neq A B) (Cong_neq_3 A B C D H2 H)
  end.

(** [assert_diffs] adds to the context the disequalities implied by the
    betweenness, non-collinearity, ray, angle, order, parallelism and
    right angle hypotheses, and propagates them through congruences. *)

Ltac assert_diffs := assert_diffs_normalize; repeat assert_diffs_step.
