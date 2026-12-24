(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Tarski_dev.Ch13_1_projections.
From Stdlib Require Import Setoid.

Section Length.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma lg_exists : forall A B, exists l, Q_Cong l /\ l A B.
Proof.
intros A B; exists (fun X Y => congruent A B X Y).
split; [exists A, B; tauto|Cong].
Qed.

Lemma lg_cong : forall l A B C D,
  Q_Cong l -> l A B -> l C D -> congruent A B C D.
Proof.
intros l A B C D [X [Y HXY]] HAB HCD.
apply (cong_transitivity _ _ X Y); [apply cong_symmetry|]; apply HXY;
assumption.
Qed.

Lemma lg_cong_lg : forall l A B C D,
  Q_Cong l -> l A B -> congruent A B C D -> l C D.
Proof.
intros l A B C D [X [Y HXY]] HAB HC.
apply HXY, (cong_transitivity _ _ A B); [apply HXY, HAB|exact HC].
Qed.

Lemma lg_sym : forall l A B, Q_Cong l -> l A B -> l B A.
Proof.
intros l A B HQ HAB.
apply (lg_cong_lg l A B); Cong.
Qed.

Lemma ex_points_lg : forall l, Q_Cong l -> exists A B, l A B.
Proof.
intros l [A [B HAB]].
exists A, B; apply HAB; Cong.
Qed.

Lemma is_len_cong : forall A B C D l,
  Len A B l -> Len C D l -> congruent A B C D.
Proof.
intros A B C D l [HQ HAB] [_ HCD].
apply (lg_cong l); assumption.
Qed.

Lemma is_len_cong_is_len : forall A B C D l,
  Len A B l -> congruent A B C D -> Len C D l.
Proof.
intros A B C D l [HQ HAB] HC.
split; [exact HQ|apply (lg_cong_lg l A B); assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma not_cong_is_len : forall A B C D l,
  ~ congruent A B C D -> Len A B l -> ~ l C D.
Proof.
intros A B C D l HNC [HQ HAB] HCD.
apply HNC, (lg_cong l); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_cong_is_len1 : forall A B C D l,
  ~ congruent A B C D -> Len A B l -> ~ Len C D l.
Proof.
intros A B C D l HNC [HQ HAB] [_ HCD].
apply HNC, (lg_cong l); assumption.
Qed.

Lemma lg_null_instance : forall l A, Q_Cong_Null l -> l A A.
Proof.
intros l A [HQ [P HP]].
apply (lg_cong_lg l P P); Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma lg_null_trivial : forall l A, Q_Cong l -> l A A -> Q_Cong_Null l.
Proof.
intros l A HQ HA.
split; [exact HQ|exists A; exact HA].
Qed.

Lemma lg_null_dec : forall l, Q_Cong l -> Q_Cong_Null l \/ ~ Q_Cong_Null l.
Proof.
intros l HQ; assert (HQ' := HQ); destruct HQ' as [A [B HAB]].
destruct (eq_dec_points A B) as [|HAB'].
- subst B; left; split; [exact HQ|exists A; apply HAB; Cong].
- right; intros [_ [P HP]].
  apply HAB', (cong_identity _ _ P); apply HAB, HP.
Qed.

Lemma ex_point_lg_out : forall l A P,
  A <> P -> Q_Cong l -> ~ Q_Cong_Null l -> exists B, l A B /\ onRay A B P.
Proof.
intros l A P HAP HQ HN.
assert (HQ' := HQ); destruct HQ' as [X [Y HXY]].
assert (HXY' : X <> Y)
  by (intro; subst Y; apply HN; split; [exact HQ|exists X; apply HXY; Cong]).
destruct (segment_construction_3 A P X Y HAP HXY') as [B [HO HC]].
exists B; split; [apply HXY; Cong|apply l6_6, HO].
Qed.

Lemma ex_point_lg : forall l A, Q_Cong l -> exists B, l A B.
Proof.
intros l A HQ.
destruct (lg_null_dec l HQ) as [HN|HN];
[exists A; apply lg_null_instance, HN|].
destruct (another_point A) as [P HP].
destruct (ex_point_lg_out l A P HP HQ HN) as [B [HB _]].
exists B; exact HB.
Qed.

Lemma ex_point_lg_bet : forall l A M,
  Q_Cong l -> exists B, l M B /\ betweenNonStrict A M B.
Proof.
intros l A M [X [Y HXY]].
destruct (segment_construction A M X Y) as [B [HB HC]].
exists B; split; [apply HXY; Cong|exact HB].
Qed.

Lemma ex_points_lg_not_col : forall l P,
  Q_Cong l -> ~ Q_Cong_Null l -> exists A B, l A B /\ ~ collinear A B P.
Proof.
intros l P HQ HN.
destruct (another_point P) as [A HPA].
destruct (not_col_exists P A HPA) as [Q HNC].
assert (HAQ : A <> Q) by (intro; subst; apply HNC; Col).
destruct (ex_point_lg_out l A Q HAQ HQ HN) as [B [HB HO]].
assert (HAB : A <> B) by (destruct HO as [HBA _]; auto).
apply out_col in HO.
exists A, B; split; [exact HB|intro HC; apply HNC; ColR].
Qed.

Lemma ex_eql : forall l1 l2,
  (exists A B, Len A B l1 /\ Len A B l2) -> EqL l1 l2.
Proof.
intros l1 l2 [A [B [[HQ1 H1] [HQ2 H2]]]] X Y; split; intro HXY.
- apply (lg_cong_lg l2 A B); [exact HQ2|exact H2|].
  apply (lg_cong l1); assumption.
- apply (lg_cong_lg l1 A B); [exact HQ1|exact H1|].
  apply (lg_cong l2); assumption.
Qed.

Lemma all_eql : forall A B l1 l2, Len A B l1 -> Len A B l2 -> EqL l1 l2.
Proof.
intros A B l1 l2 HL1 HL2.
apply ex_eql; exists A, B; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma null_len : forall A B la lb, Len A A la -> Len B B lb -> EqL la lb.
Proof.
intros A B la lb HA HB.
apply (all_eql A A); [exact HA|apply (is_len_cong_is_len B B); [exact HB|Cong]].
Qed.

Global Instance eqL_equivalence : Equivalence EqL.
Proof.
split.
- intros l X Y; tauto.
- intros l1 l2 HE X Y; symmetry; apply HE.
- intros l1 l2 l3 HE1 HE2 X Y; rewrite (HE1 X Y); apply HE2.
Qed.

Lemma lg_eql_lg : forall l1 l2, Q_Cong l1 -> EqL l1 l2 -> Q_Cong l2.
Proof.
intros l1 l2 [X [Y HXY]] HE.
exists X, Y; intros A B; rewrite HXY; apply HE.
Qed.

(* Unused in GeoCoq. *)
Lemma ex_eqL : forall l1 l2,
  Q_Cong l1 -> Q_Cong l2 -> (exists A B, l1 A B /\ l2 A B) -> EqL l1 l2.
Proof.
intros l1 l2 HQ1 HQ2 [A [B [H1 H2]]].
apply ex_eql; exists A, B; split; split; assumption.
Qed.

End Length.

Ltac lg_instance l A B HAB :=
  match goal with
  | HQ : Q_Cong l |- _ => destruct (ex_points_lg l HQ) as [A [B HAB]]
  end.

Ltac lg_instance_not_col l P A B HAB HNC :=
  match goal with
  | HQ : Q_Cong l, HN : ~ Q_Cong_Null l |- _ =>
      destruct (ex_points_lg_not_col l P HQ HN) as [A [B [HAB HNC]]]
  end.