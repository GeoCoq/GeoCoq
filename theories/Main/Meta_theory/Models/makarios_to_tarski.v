Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Axioms.makarios_variant_axioms.

(** In this file we formalize the result given in T. J. M. Makarios:
 A further simplification of Tarski's axioms of geometry, June 2013. *)

Section Makarios_variant_to_Tarski83.

Context {MTn    : Makarios_neutral}
        {MTnEQD : Makarios_neutral_dec MTn}.

Lemma Mcong_reflexivity : forall A B,
  CongM A B A B.
Proof.
intros A B; destruct (Msegment_construction B A A B) as [E []].
apply (Mcong_inner_transitivity A E); auto.
Qed.

Lemma Mcong_symmetry : forall A B C D ,
  CongM A B C D -> CongM C D A B.
Proof.
intros A B C D H; apply (Mcong_inner_transitivity A B);
[easy|apply Mcong_reflexivity].
Qed.

Lemma between_trivial : forall A B,
  BetM A B B.
Proof.
intros A B; destruct (Msegment_construction A B B B) as [E []].
cut (E = B); [intro; subst; easy|symmetry; apply (Mcong_identity B E B); easy].
Qed.

Lemma Mcong_trivial_identity : forall A B,
  CongM A A B B.
Proof.
intros A B; destruct (Msegment_construction A A B B) as [E []].
cut (A = E); [intro; subst; easy|apply (Mcong_identity A E B); easy].
Qed.

Lemma LmCoghGrab : forall A B C D E F,
  A <> B -> BetM B A C -> BetM D A E ->
  CongM B A D A -> CongM A C A E -> CongM B F D F ->
  CongM F C E F.
Proof.
intros A B C D E F HAB HB1 HB2 HC1 HC2 HC3.
apply (Mfive_segment B D A A); auto; apply Mcong_reflexivity; auto.
Qed.

Lemma cong_pre_pseudo_reflexivity : forall A B C D,
  C <> D -> BetM D C B -> CongM A B B A.
Proof.
intros A B C D HCD HB; apply (LmCoghGrab C D B D); auto;
apply Mcong_reflexivity; auto.
Qed.

Lemma cong_pseudo_reflexivity : forall A B, CongM A B B A.
Proof.
intros A B; destruct (Mpoint_equality_decidability A B) as [HAB|HAB].
- subst; apply Mcong_trivial_identity.
- apply Mcong_symmetry, (cong_pre_pseudo_reflexivity B A A B); [easy|].
  apply between_trivial; easy.
Qed.

Lemma five_segment : forall A A' B B' C C' D D',
  CongM A B A' B' -> CongM B C B' C' ->
  CongM A D A' D' -> CongM B D B' D' ->
  BetM A B C -> BetM A' B' C' -> A <> B ->
  CongM C D C' D'.
Proof.
intros A A' B B' C C' D D' HC1 HC2 HC3 HC4 HB1 HB2 HAB.
apply (Mcong_inner_transitivity D C); [apply cong_pseudo_reflexivity; easy|].
apply (Mfive_segment A A' B B'); easy.
Qed.

Instance Tarski_follows_from_Makarios_Variant : Tarski_neutral.
Proof.
exact (Build_Tarski_neutral MTpoint BetM CongM
                                          cong_pseudo_reflexivity
                                          Mcong_inner_transitivity
                                          Mcong_identity Msegment_construction
                                          five_segment Mbetween_identity
                                          Minner_pasch).
Defined.

Instance Tarski_lower_2D_follows_from_Makarios_Variant :
  Tarski_lower_2D Tarski_follows_from_Makarios_Variant.
Proof.
exact (Build_Tarski_lower_2D Tarski_follows_from_Makarios_Variant
                             MPA MPB MPC Mlower_dim).
Defined.

Instance Tarski_follows_from_Makarios_Variant_with_decidable_point_equality' :
  Tarski_neutral_dec
    Tarski_follows_from_Makarios_Variant.
Proof. split; apply Mpoint_equality_decidability. Defined.

End Makarios_variant_to_Tarski83.