Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Elements.OriginalProofs.proposition_01.
Require Import GeoCoq.Elements.OriginalProofs.lemma_congruenceflip.
Require Import GeoCoq.Elements.OriginalProofs.lemma_extension.
From Stdlib Require Import Classical.

Section Euclid_to_Tarski.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Definition betweenNonStrict A B C := BetS A B C \/ A=B \/ B=C.

Lemma Bet_sym : forall A B C,
  betweenNonStrict A B C -> betweenNonStrict C B A.
Proof.
intros A B C [HBet|[HAB|HBC]];
[left; apply axiom_betweennesssymmetry, HBet|right; right|right; left]; auto.
Qed.

Definition TCong A B C D := Cong A B C D \/ (A=B /\ C=D).

Lemma cong_sym : forall A B C D, Cong A B C D -> Cong C D A B.
Proof.
intros A B C D HCong.
apply (cn_congruencetransitive C D A B A B);
[assumption|apply cn_congruencereflexive].
Qed.

Lemma cong_eq : forall A B C, Cong B C A A -> B=C.
Proof.
intros A B C HCong.
destruct (classic (B=C)) as [|HBC]; [assumption|exfalso].
apply (axiom_nocollapse B C A A HBC HCong); reflexivity.
Qed.

Lemma nullsegment2 : forall A B, TCong A A B B.
Proof.
intros A B; right; split; reflexivity.
Qed.

Lemma Tcong_reflexive: forall A B, TCong A B A B.
Proof.
intros A B; left; apply cn_congruencereflexive.
Qed.

Lemma Tcong_symmetric: forall A B C D, TCong A B C D -> TCong C D A B.
Proof.
intros A B C D [HCong|[HAB HCD]];
[left; apply cong_sym, HCong|right; split; assumption].
Qed.

Lemma nullsegment1 : forall A B C, TCong A A B C -> B=C.
Proof.
intros A B C [HCong|[_ HBC]];
[apply cong_eq with A, cong_sym, HCong|assumption].
Qed.

Lemma TCong_neq_Cong : forall A B C D, A<>B -> TCong A B C D -> Cong A B C D.
Proof.
intros A B C D HAB [HCong|[HAB' _]]; [assumption|contradiction].
Qed.

Lemma lemma_congruenceflip : forall A B C D,
  Cong A B C D -> Cong B A D C.
Proof.
intros A B C D HCong.
assert (HCong1 : Cong B A A B) by (auto using cn_equalityreverse).
assert (HCong2 : Cong C D D C) by (auto using cn_equalityreverse).
assert (HCong3 : Cong B A C D) by (conclude lemma_congruencetransitive).
conclude lemma_congruencetransitive.
Qed.

Lemma BetS_of_Bet : forall A B C,
  betweenNonStrict A B C -> A <> B -> B <> C -> BetS A B C.
Proof.
intros A B C [HBet|[HAB|HBC]] HAB' HBC'; [assumption|contradiction..].
Qed.

(** Pseudo-reflexivity of congruence. *)

Lemma E_cong_pseudo_reflexivity : forall A B, TCong A B B A.
Proof.
intros A B; left; apply cn_equalityreverse.
Qed.

(** Inner transitivity of congruence. *)

Lemma E_cong_inner_transitivity : forall A B C D E F,
  TCong A B C D -> TCong A B E F -> TCong C D E F.
Proof.
intros A B C D E F [HCong1|[HAB HCD]] [HCong2|[HAB' HEF]].
- left; apply cn_congruencetransitive with A B; assumption.
- subst B F; apply cong_sym, cong_eq in HCong1; subst D.
  right; split; reflexivity.
- subst B D; apply cong_sym, cong_eq in HCong2; subst F.
  right; split; reflexivity.
- subst; right; split; reflexivity.
Qed.

(** Identity of congruence. *)

Lemma E_cong_identity : forall A B C, TCong A B C C -> A = B.
Proof. intros A B C [HCong|[HAB _]]; [apply cong_eq with C, HCong|easy]. Qed.

(** Segment construction. *)

Lemma E_segment_construction : forall A B C D,
  exists E, betweenNonStrict A B E /\ TCong B E C D.
Proof.
intros A B C D.
destruct (classic (C = D)) as [|HCD];
[subst; exists B; split; [right; right; reflexivity|apply nullsegment2]|].
destruct (classic (A = B)) as [|HAB].
- subst B; destruct (classic (A = C)) as [|HAC].
  + subst; exists D; split; [right; left; reflexivity|apply Tcong_reflexive].
  + destruct (lemma_extension C A C D) as [X [HBet HCong]];
    [unfold neq; auto..|].
    exists X; split; [right; left; reflexivity|left; assumption].
- destruct (lemma_extension A B C D) as [X [HBet HCong]];
  [unfold neq; auto..|].
  exists X; split; left; assumption.
Qed.

(** Five segment axiom. *)

Lemma E_five_segment : forall A A' B B' C C' D D',
  TCong A B A' B' -> TCong B C B' C' ->
  TCong A D A' D' -> TCong B D B' D' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
  TCong C D C' D'.
Proof.
intros A A' B B' C C' D D' HC1 HC2 HC3 HC4 HBet1 HBet2 HAB.
destruct (classic (B = C)) as [|HBC].
- subst C; assert (B' = C') by (apply nullsegment1 with B, HC2).
  subst; assumption.
- assert (HB'C' : B' <> C')
    by (intro; subst; apply HBC, nullsegment1 with C', Tcong_symmetric, HC2).
  assert (HA'B' : A' <> B')
    by (intro; subst; apply HAB, nullsegment1 with B', Tcong_symmetric, HC1).
  apply TCong_neq_Cong in HC1; [|assumption].
  apply TCong_neq_Cong in HC2; [|assumption].
  assert (HBet1' := BetS_of_Bet A B C HBet1 HAB HBC).
  assert (HBet2' := BetS_of_Bet A' B' C' HBet2 HA'B' HB'C').
  destruct (classic (A = D)) as [|HAD].
  + subst D; assert (A' = D') by (apply nullsegment1 with A, HC3).
    subst D'; left; apply cn_sumofparts with B B';
    [apply lemma_congruenceflip, HC2|apply lemma_congruenceflip, HC1|
     apply axiom_betweennesssymmetry, HBet1'|
     apply axiom_betweennesssymmetry, HBet2'].
  + assert (HA'D' : A' <> D')
      by (intro; subst;
          apply HAD, nullsegment1 with D', Tcong_symmetric, HC3).
    apply TCong_neq_Cong in HC3; [|assumption].
    destruct (classic (B = D)) as [|HBD].
    * subst D; assert (B' = D') by (apply nullsegment1 with B, HC4).
      subst D'; left; apply lemma_congruenceflip, HC2.
    * apply TCong_neq_Cong in HC4; [|assumption].
      left; apply lemma_congruenceflip, (axiom_5_line A B C D A' B' C' D');
      assumption.
Qed.

(** Identity of betweenness. *)

Lemma E_between_identity : forall A B, betweenNonStrict A B A -> A = B.
Proof.
intros A B [HBet|[HAB|HBA]]; [|assumption|auto].
exfalso; apply (axiom_betweennessidentity A B HBet).
Qed.

(** Inner Pasch axiom. *)

Lemma E_inner_pasch : forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  exists X, betweenNonStrict P X B /\ betweenNonStrict Q X A.
Proof.
intros A B C P Q [HBet1|[HAP|HPC]] HBet2.
- destruct HBet2 as [HBet2|[HBQ|HQC]].
  + destruct (classic (Col A B C))
      as [[HAB|[HAC|[HBC|[HBet|[HBet|HBet]]]]]|HNCol].
    * unfold eq in HAB; subst B.
      exists A; split; right; right; reflexivity.
    * exfalso; unfold eq in HAC; subst C.
      destruct (lemma_betweennotequal A P A HBet1) as [_ [_ HAA]].
      apply HAA; reflexivity.
    * exfalso; unfold eq in HBC; subst C.
      destruct (lemma_betweennotequal B Q B HBet2) as [_ [_ HBB]].
      apply HBB; reflexivity.
    * exists A; split; [left|right; right; reflexivity].
      eauto using lemma_3_6a, axiom_betweennesssymmetry.
    * exists B; split; [right; right; reflexivity|left].
      eauto using lemma_3_6a, axiom_betweennesssymmetry.
    * exists C; split; left;
      eauto using lemma_3_6a, axiom_betweennesssymmetry.
    * assert (HNCol' : nCol A C B).
        {
        repeat split; intro HX; apply HNCol; unfold Col;
        [right; left; assumption|left; assumption|
         unfold eq in *; right; right; left; auto|
         do 5 right; assumption|do 4 right; left; assumption|
         do 3 right; left; apply axiom_betweennesssymmetry, HX].
        }
      destruct (postulate_Pasch_inner A B C P Q HBet1 HBet2 HNCol')
        as [X [HBet3 HBet4]].
      exists X; split; left; auto using axiom_betweennesssymmetry.
  + subst; exists Q; split; [right; right|right; left]; reflexivity.
  + subst; exists P; split; [right; left; reflexivity|left].
    apply axiom_betweennesssymmetry, HBet1.
- subst; exists P; split; [right; left|right; right]; reflexivity.
- subst; exists Q; split; [apply Bet_sym, HBet2|right; left; reflexivity].
Qed.

(** Lower dimension axiom. *)

Lemma E_lower_dim : 
  ~ (betweenNonStrict PA PB PC \/ betweenNonStrict PB PC PA \/
     betweenNonStrict PC PA PB).
Proof.
destruct axiom_lower_dim as [HAB [HAC [HBC [HNBet1 [HNBet2 HNBet3]]]]].
unfold neq, eq in *.
intros [[HBet|[HEq|HEq]]|[[HBet|[HEq|HEq]]|[HBet|[HEq|HEq]]]];
auto using axiom_betweennesssymmetry.
Qed.

Instance Tarski_follows_Euclid: Tarski_neutral.
Proof.
exact (Build_Tarski_neutral Point betweenNonStrict TCong
         E_cong_pseudo_reflexivity E_cong_inner_transitivity E_cong_identity
         E_segment_construction E_five_segment E_between_identity
         E_inner_pasch).
Defined.

Instance Tarski_lower_2D_follows_Euclid : Tarski_lower_2D Tarski_follows_Euclid.
Proof.
exact (Build_Tarski_lower_2D Tarski_follows_Euclid PA PB PC E_lower_dim).
Defined.

Lemma Bet_of_BetS : forall A B C,
  BetS A B C -> betweenNonStrict A B C /\ A <> B /\ B <> C.
Proof.
intros A B C HBet.
destruct (lemma_betweennotequal A B C HBet) as [HBC [HAB _]].
unfold betweenNonStrict, neq, eq in *; auto.
Qed.

Lemma nCol_of_not_Col : forall A B C,
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B) ->
  nCol A B C.
Proof.
intros A B C HNC.
unfold nCol, neq, eq, betweenNonStrict in *.
repeat split; intro HX; apply HNC.
- left; right; left; auto.
- right; left; right; right; auto.
- left; right; right; auto.
- left; left; auto.
- right; left; left; apply axiom_betweennesssymmetry; auto.
- right; right; left; apply axiom_betweennesssymmetry; auto.
Qed.

End Euclid_to_Tarski.


Section Euclid5_to_Tarski.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma Euclid5_Tarski_form : forall P Q R S T U,
  (betweenNonStrict P T Q /\ P <> T /\ T <> Q) ->
  (betweenNonStrict R T S /\ R <> T /\ T <> S) ->
  (betweenNonStrict Q U R /\ Q <> U /\ U <> R) ->
  ~ (betweenNonStrict P Q S \/ betweenNonStrict Q S P \/
     betweenNonStrict S P Q) ->
  TCong P T Q T -> TCong R T S T ->
  exists I, (betweenNonStrict S Q I /\ S <> Q /\ Q <> I) /\
            (betweenNonStrict P U I /\ P <> U /\ U <> I).
Proof.
intros P Q R S T U [HB1 [HPT HTQ]] [HB2 [HRT HTS]] [HB3 [HQU HUR]] HNC HC1 HC2.
assert (HB1' : BetS P T Q) by (apply BetS_of_Bet; auto).
assert (HB2' : BetS R T S) by (apply BetS_of_Bet; auto).
assert (HB3' : BetS R U Q)
  by (apply axiom_betweennesssymmetry, BetS_of_Bet; auto).
assert (HC1' : Cong P T Q T) by (apply TCong_neq_Cong; auto).
assert (HC2' : Cong R T S T) by (apply TCong_neq_Cong; auto).
assert (HC3 : Cong T R T S) by (apply lemma_congruenceflip in HC2'; tauto).
assert (HN : nCol P Q S) by (apply nCol_of_not_Col; auto).
destruct (postulate_Euclid5 U P Q R S T HB2' HB1' HB3' HC1' HC3 HN)
  as [X [HX1 HX2]].
exists X; split; apply Bet_of_BetS; auto.
Qed.

End Euclid5_to_Tarski.

Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.

Section Euclid_to_Tarski_euclidean.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance Tarski_follows_Euclid.
Existing Instance Tarski_lower_2D_follows_Euclid.

Instance Tarski_follows_Euclid_dec :
  Tarski_neutral_dec
    Tarski_follows_Euclid.
Proof. split; intros A B; apply classic. Qed.

Lemma euclid_5_follows_Euclid : euclid_5.
Proof. unfold euclid_5, BetS, Col; exact Euclid5_Tarski_form. Qed.

Instance Tarski_euclidean_follows_Euclid :
  Tarski_euclidean Tarski_follows_Euclid_dec
                   Tarski_lower_2D_follows_Euclid.
Proof.
assert (HP : tarski_s_parallel_postulate).
  {
  cut euclid_5; [|apply euclid_5_follows_Euclid].
  apply equivalent_postulates_without_decidability_of_intersection_of_lines_bis;
  simpl; tauto.
  }
split; exact HP.
Qed.

End Euclid_to_Tarski_euclidean.