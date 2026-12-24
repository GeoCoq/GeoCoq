Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Main.Meta_theory.Models.beeson_to_tarski.
Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_2.
Require Import GeoCoq.Main.Annexes.bet_le.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.
Require Import GeoCoq.Algebraic.coplanarity.
Require Import GeoCoq.Algebraic.Counter_models.nD.independence.
Require Import GeoCoq.Algebraic.Counter_models.nD.independent_version.
Require Import GeoCoq.Algebraic.Counter_models.nD.bet_identity.
Require Import GeoCoq.Algebraic.Counter_models.nD.stability_properties.
Require Import GeoCoq.Algebraic.Counter_models.nD.stronger_pasch.
Require Import GeoCoq.Algebraic.Counter_models.nD.independent_version_to_beeson.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From mathcomp Require Import seq tuple fintype bigop order.

Section altITn_to_Tn.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}
        {ED   : Eq_decidability Pred ITn}
        {Dim  : dimension}
        {ITnD : independent_Tarski_nD Pred ITn (incr (incr Dim))}.

Instance Estability : Eq_stability Pred ITn.
Proof.
split; intros A B HAB; elim (point_equality_decidability A B); tauto.
Defined.

Lemma bet_axx : forall A B, betweenNonStrict A B B.
Proof.
assert (HOI := two_points).
intros A B; elim (point_equality_decidability A B); intro HAB;
[subst; destruct (another_point O I B HOI) as [A HAB]|apply g2_6_1; auto].
apply bet_inner_transitivity with A; apply bet_symmetry, g2_6_1; auto.
Qed.

Instance altIT_to_T : Tarski_neutral.
Proof.
apply (@IT_to_T (@altIT_to_IT Pred ITn Estability Dim ITnD)).
intros A B; elim (point_equality_decidability A B); tauto.
Defined.

Instance altIT_to_T_PED :
  Tarski_neutral_dec altIT_to_T.
Proof. split; simpl; apply point_equality_decidability. Defined.

Instance altIT_to_T_L2D : Tarski_lower_2D altIT_to_T.
Proof.
apply (@IT_to_T_L2D (@altIT_to_IT Pred ITn Estability Dim ITnD)).
Defined.

Lemma BetT_Bet : forall A B C,
  @tarski_axioms.betweenNonStrict altIT_to_T A B C <-> betweenNonStrict A B C.
Proof.
intros A B C; unfold tarski_axioms.betweenNonStrict; simpl; unfold BetT; simpl;
unfold between.
split; [intros [[_ [_ HB]]|[<-|<-]]|intro HB]; auto;
[apply bet_symmetry, bet_axx|apply bet_axx|].
elim (point_equality_decidability A B); [auto|intro HAB].
elim (point_equality_decidability B C); auto.
Qed.

End altITn_to_Tn.

Section altIT2D_to_T2D.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}
        {ED   : Eq_decidability Pred ITn}
        {IT2D : independent_Tarski_nD Pred ITn {| n := 2 |}}.

Definition collinear := independence.collinear Tpoint betweenNonStrict.

Instance altIT2D_to_T2D :
  Tarski_2D (@altIT_to_T_PED Pred ITn ED {| n := 0 |} IT2D)
            (@altIT_to_T_L2D Pred ITn ED {| n := 0 |} IT2D).
Proof.
pose T := (@altIT_to_T Pred ITn ED {| n := 0 |} IT2D).
pose TED := (@altIT_to_T_PED Pred ITn ED {| n := 0 |} IT2D).
pose TL2D := (@altIT_to_T_L2D Pred ITn ED {| n := 0 |} IT2D).
split; cut (@upper_dim_axiom T).
- by intros UPD A B C P Q HPQ HC1 HC2 HC3; destruct (UPD A B C P Q); auto.
apply (@all_coplanar_implies_upper_dim _ altIT_to_T_PED altIT_to_T_L2D).
pose IPA := @O _ _ _ IT2D; pose IPB := (tnth (@basis _ _ _ IT2D) (inord 0)).
pose IPC := (tnth (@basis _ _ _ IT2D) (inord 1)).
assert (HNC : ~ @Definitions.collinear T IPA IPB IPC).
- assert (HNC := @ITlower_dim Pred ITn {| n := 0 |} IT2D).
  cut (forall A B C, @tarski_axioms.betweenNonStrict T A B C ->
                     IT A B C).
  + intro HBIT; destruct HNC as [HNB1 [HNB2 HNB3]].
    intros [HB1|[HB2|HB3]]; [apply HNB3| |apply HNB1]; try apply HBIT; auto.
    by apply HNB2, HBIT, between_symmetry; auto.
  clear IPA IPB IPC HNC; intros A B C.
  by unfold tarski_axioms.betweenNonStrict; simpl; unfold BetT, IT; intuition.
cut (forall P, @Definitions.Coplanar T IPA IPB IPC P).
- cut (~ @Definitions.collinear T IPA IPB IPC); auto.
  by intros ? ? A B C D;
     apply (@coplanar_pseudo_trans _ TED TL2D
                                   _ _ _ _ IPA IPB IPC); Col.
intro P; elim (@cop_dec _ TED TL2D IPA IPB IPC P); auto.
intro HNCop; assert (HE := @ex_per_cong _ TED TL2D).
assert (HNE : IPA <> IPB) by (intro H; apply HNC; rewrite H; Col).
assert (HP : ~ @Definitions.collinear T IPA IPB P)
  by (intro; apply HNCop; Cop).
exfalso; destruct (HE IPB IPA IPA P IPA IPB)
  as [IPC' [rightAngle [congruent sameSide]]]; Col.
clear HE; cut (@Definitions.collinear T IPC IPA IPC').
- assert (HNC' : ~ @Definitions.collinear T IPB IPA IPC')
    by (apply (one_side_not_col123 _ _ _ P); auto).
  intro HC; apply HNCop.
  apply (@coplanar_pseudo_trans _ TED TL2D
                                _ _ _ _ IPB IPA IPC'); Cop;
  apply (@os__coplanar _ TED TL2D); auto.
cut (betweenNonStrict IPC IPA IPC').
- by intro; left; apply (@BetT_Bet Pred ITn ED {| n := 0 |} IT2D).
assert (H := @upper_dim Pred ITn {| n := 2 |} IT2D IPC').
revert H; unfold upper_dimP; clear HNE.
assert (HNE : IPC <> IPC').
- elim (point_equality_decidability IPC IPC'); auto.
  intro HE; exfalso; apply HNCop; subst.
  cut (@Definitions.Coplanar T IPB IPA IPC P); Cop;
  apply (@os__coplanar _ TED TL2D); auto.
pose new_basis := rot_tuple 1 (belast_tuple IPC' (@basis _ _ _ IT2D)).
have basisP : (@basis _ _ _ IT2D) =
  cons_tuple IPB (cons_tuple IPC (nil_tuple Tpoint)).
- apply eq_from_tnth => -[[|[|//]] p].
  + have -> : Ordinal p = inord 0 by apply: val_inj; rewrite /= inordK.
    by rewrite -/IPB /tnth inordK.
  + have -> : Ordinal p = inord 1 by apply: val_inj; rewrite /= inordK.
    by rewrite -/IPC /tnth inordK.
cut (orthonormal_basis tarski_axioms.Tpoint betweenNonStrict
                       independent_version.congruent 2 IPA
                       (@I Pred ITn {| n := 2|} IT2D) new_basis);
first by move=> nbP udP; apply udP;
  destruct (@lower_dim Pred ITn {| n := 2 |} IT2D) as [LD1 LD2].
rewrite /orthonormal_basis /new_basis 2?big_ltn // big_geq // 2?big_ltn //.
rewrite big_geq // big_ltn // !big_geq //; clear new_basis sameSide.
have [-> ->] : tnth (rot_tuple 1 (belast_tuple IPC' (@basis _ _ _ IT2D)))
                    (inord 0) = IPB /\
               tnth (rot_tuple 1 (belast_tuple IPC' (@basis _ _ _ IT2D)))
                    (inord 1) = IPC'.
- rewrite !(tnth_nth IPA) /belast_tuple /rot_tuple /rot /= basisP.
  by rewrite /belast /nth !inordK.
destruct (@lower_dim Pred ITn {| n := 2 |} IT2D) as [HF [HB2 [HBC1 HBC2]]].
move: HBC1; rewrite 2?big_ltn // big_geq //; move => [HC1 [HC2 _]].
move: HBC2; rewrite 2?big_ltn // big_geq // big_ltn // !big_geq //.
move => [[HC3 _] _]; split; auto; split; auto; split.
- split; [rewrite /IPB //|split; auto].
  apply (ITcong_inner_transitivity IPA IPB); apply g2_2 => //.
  by apply g2_3.
split; auto; split; auto.
cut (@tarski_axioms.congruent T IPB IPC' (@I Pred ITn {| n := 2|} IT2D) IPC');
first by rewrite /tarski_axioms.congruent /=.
destruct rightAngle as [I' [HI' HC5]].
assert (HI : (@I Pred ITn {| n := 2|} IT2D) = I'); [|by rewrite HI; Cong].
apply (@symmetric_point_uniqueness _ TED IPB IPA); auto.
split; Cong; apply between_symmetry.
by apply (@BetT_Bet Pred ITn ED {| n := 0 |} IT2D).
Qed.

End altIT2D_to_T2D.

Section altITE_to_TE.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}
        {ED   : Eq_decidability Pred ITn}
        {Dim  : dimension}
        {ITnD : independent_Tarski_nD Pred ITn (incr (incr Dim))}
        {TE   : independent_Tarski_euclidean Pred ITn}.

Let TED := @altIT_to_T_PED Pred ITn ED Dim ITnD.
Let TL2D := @altIT_to_T_L2D Pred ITn ED Dim ITnD.

Lemma Col_TCol : forall A B C,
  collinear A B C <->
  @Definitions.collinear altIT_to_T A B C.
Proof.
intros A B C; split; [intro HC|].
  {
  elim (@col_dec altIT_to_T TED TL2D A B C); auto.
  intro HNC; exfalso; apply HC; clear HC; split; [|split]; intro HB;
  apply HNC; [left|right; left|right; right]; apply BetT_Bet; auto.
  }
  {
  intros [HB|[HB|HB]] [HB1 [HB2 HB3]]; [apply HB1|apply HB2|apply HB3];
  apply BetT_Bet; auto.
  }
Qed.

Lemma NCol_TNCol : forall A B C,
  ~ collinear A B C <-> ~ @Definitions.collinear altIT_to_T A B C.
Proof. intros A B C; split; intros HNC1 HNC2; apply HNC1, Col_TCol, HNC2. Qed.

Lemma Col_dec : forall A B C, collinear A B C \/ ~ collinear A B C.
Proof.
intros A B C; elim (@col_dec altIT_to_T TED TL2D A B C);
intro HC; [left; apply Col_TCol|right; apply NCol_TNCol]; auto.
Qed.

Lemma Cop_TCop : forall A B C D,
  Coplanar Tpoint betweenNonStrict A B C D <->
  @Definitions.Coplanar altIT_to_T A B C D.
Proof.
assert (HX : forall (P A B C : Tpoint),
           InP Tpoint betweenNonStrict P A B C <-> @InPlane altIT_to_T P A B C).
  {
  intros P A B C; split; intros [Q []]; exists Q; split; apply Col_TCol; auto.
  }
intros A B C D; split; intro HCop;
[apply (@Cop__Coplanar altIT_to_T TED TL2D)|
 apply (@Cop__Coplanar altIT_to_T TED TL2D) in HCop];
destruct HCop as [E [F [G HCop]]]; exists E, F, G;
split; [spliter; apply NCol_TNCol; auto| |spliter; apply NCol_TNCol; auto|];
spliter; repeat split; apply HX; auto.
Qed.

Lemma Coplanar_dec : forall A B C D,
  Coplanar Tpoint betweenNonStrict A B C D \/
  ~ Coplanar Tpoint betweenNonStrict A B C D.
Proof.
intros A B C D; elim (Col_dec A B C); intro HC1;
[left; apply Cop_TCop, col__coplanar, Col_TCol; auto|].
elim (Col_dec A B D); intro HC2;
[left; apply Cop_TCop, coplanar_perm_1, col__coplanar, Col_TCol; auto|].
elim (@two_sides_dec altIT_to_T TED TL2D A B C D); intro HTS;
[left; apply Cop_TCop, ts__coplanar; auto|].
elim (@one_side_dec altIT_to_T TED TL2D A B C D); intro HOS;
[left; apply Cop_TCop|
 right; intro HC; apply HOS;
 apply (@cop_nts__os altIT_to_T TED); auto];
[|apply Cop_TCop|cut (~ @Definitions.collinear altIT_to_T A B C); Col|
 cut (~ @Definitions.collinear altIT_to_T A B D); Col]; auto;
[|apply NCol_TNCol; auto..].
apply (@os__coplanar altIT_to_T TED TL2D); auto.
Qed.

Instance altIT_euclidean_to_T_euclidean :
  Tarski_euclidean (@altIT_to_T_PED Pred ITn ED Dim ITnD)
                   (@altIT_to_T_L2D Pred ITn ED Dim ITnD).
Proof.
split; cut (@tarski_s_parallel_postulate altIT_to_T);
[rewrite /tarski_s_parallel_postulate //|].
cut (@triangle_circumscription_principle altIT_to_T);
[apply (@equivalent_postulates_without_decidability_of_intersection_of_lines_bis
          altIT_to_T TED);
 simpl; tauto|intros A B C HNC].
elim (point_equality_decidability A B); elim (point_equality_decidability A C);
elim (point_equality_decidability B C); intros; [subst; exfalso; apply HNC..|];
Col; destruct (euclid A B C) as [X [HC1 [HC2 HCop]]]; [apply NCol_TNCol|]; Col.
exists X; repeat split; [..|apply Cop_TCop]; auto.
Defined.

End altITE_to_TE.