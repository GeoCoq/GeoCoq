Require Import GeoCoq.Algebraic.Counter_models.nD.independent_version.

Section bet_identity_1.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}.

Lemma g2_1 : forall A B, congruent A B A B.
Proof.
intros A B; apply cong_inner_transitivity with B A;
apply cong_pseudo_reflexivity.
Qed.

Lemma g2_2 : forall A B C D, congruent A B C D -> congruent C D A B.
Proof.
intros A B C D HC; apply cong_inner_transitivity with C D; [apply g2_1|auto].
Qed.

Lemma g2_3 : forall A B C D, congruent A B C D -> congruent B A C D.
Proof.
intros A B C D HC; apply cong_inner_transitivity with A B;
[apply cong_pseudo_reflexivity|apply g2_2; auto].
Qed.

Lemma g2_4 : forall A B C D, congruent A B C D -> congruent A B D C.
Proof. intros A B C D HC; apply g2_2, g2_3, g2_2; auto. Qed.

Lemma g2_5 : forall A B C D, congruent A B C D -> (A = B <-> C = D).
Proof.
intros A B C D HC; split; intro HE; rewrite HE in *;
[apply cong_identity with B, g2_2|apply cong_identity with D]; auto.
Qed.

Lemma g2_6_1 : forall A B, A <> B -> betweenNonStrict A B B.
Proof.
intros A B HAB.
destruct (segment_construction A B A A) as [C [HBet HCong]]; [auto|].
assert (HE : B = C) by (apply g2_5 with A A; auto).
rewrite HE in *; auto.
Qed.

Lemma g2_6_2 : forall A B, A <> B -> congruent A A B B.
Proof.
intros A B HAB.
destruct (segment_construction B A B B) as [C [HBet HCong]]; [auto|].
assert (HE : A = C) by (apply g2_5 with B B; auto).
rewrite HE in *; auto.
Qed.

Lemma g2_7_1 : forall A A' B B' C C',
  congruent A B A' B' -> congruent B C B' C' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
  congruent A A A' A' ->
  congruent A C A' C'.
Proof.
intros A A' B B' C C' HC1 HC2 HB1 HB2 HAB HC3.
apply g2_3, g2_4, five_segment with A A' B B'; auto.
apply g2_3, g2_4; auto.
Qed.

Lemma g2_7_2 : forall A A' B B' C C',
  congruent A B A' B' -> congruent B C B' C' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
  ~ ~ congruent A C A' C'.
Proof.
intros A A' B B' C C' HC1 HC2 HB1 HB2 HAB.
assert (HC3 : ~ ~ congruent A A A' A').
  {
  cut ((A = A' -> congruent A A A' A') /\
       (~ A = A' -> congruent A A A' A')); [tauto|].
  split; intro; [subst; apply cong_pseudo_reflexivity|apply g2_6_2; auto].
  }
cut (congruent A A A' A' -> congruent A C A' C'); [tauto|].
apply g2_7_1 with B B'; auto.
Qed.

Lemma g2_8 : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A B D -> congruent B C B D ->
  A <> B -> C = D.
Proof.
intros A B C D HB1 HB2 HC HAB.
assert (HC' : congruent C C C D).
  {
  apply five_segment with A A B B; auto; [apply g2_1..|].
  apply g2_7_1 with B B; auto; apply g2_1.
  }
apply g2_5 with C C; auto; apply g2_2; auto.
Qed.

Lemma g2_9_aux : forall A B C,
  ~ ~ betweenNonStrict A B A -> ~ ~ betweenNonStrict C A B.
Proof.
intros A B C HB.
cut ((A = C -> ~ ~ betweenNonStrict C A B) /\
     (~ A = C -> ~ ~ betweenNonStrict C A B)); [tauto|].
split; intro; [subst|].
- cut ((B = C -> ~ ~ betweenNonStrict C C B) /\
       (~ B = C -> betweenNonStrict C C B)); [tauto|].
  split; intro; [subst; auto|apply bet_symmetry, g2_6_1; auto].
- intro HF.
  cut (betweenNonStrict A B A -> A <> C -> betweenNonStrict C A B); [tauto|].
  intros HB' HAC; apply bet_inner_transitivity with A; auto.
  apply g2_6_1; auto.
Qed.

Lemma g2_9 : forall A B C, betweenNonStrict A B A -> ~ ~ betweenNonStrict C A B.
Proof. intros A B C HB; apply g2_9_aux; tauto. Qed.

Lemma g2_10 : forall A B C,
  betweenNonStrict A B A -> ~ ~ betweenNonStrict C B A.
Proof. intros A B C HB; apply g2_9_aux, g2_9; auto. Qed.

Lemma bet_outer_trans : forall A B C D,
  A <> C -> B <> C -> betweenNonStrict A B C -> betweenNonStrict B C D ->
  betweenNonStrict A C D.
Proof.
intros A B C D HAC HBC HB1 HB2.
destruct (segment_construction A C C D) as [D' [HB3 HC]]; [auto|].
assert (HB4 : betweenNonStrict B C D')
  by (apply bet_symmetry, bet_inner_transitivity with A;
      apply bet_symmetry; auto).
assert (D = D') by (apply g2_8 with B C; auto; apply g2_2; auto).
subst; auto.
Qed.

Lemma another_point : forall (A B C : Tpoint), A <> B -> exists D, C <> D.
Proof.
intros A B C HAB; destruct (segment_construction A B A C HAB) as [D [HB1 HC1]].
exists D; intro; subst.
assert (HBD : B <> D)
  by (intro; subst; apply HAB; apply cong_identity with D; apply g2_2; auto).
destruct (segment_construction B D B D HBD) as [E [HB2 HC2]].
assert (HDE : D <> E)
  by (intro; subst; apply HBD; apply cong_identity with E; apply g2_2; auto).
apply HAB, g2_8 with E D; auto; [|apply bet_symmetry|apply g2_3, g2_2, g2_3];
[apply bet_symmetry, bet_outer_trans with B|..]; auto.
intro; subst; apply HBD, cong_identity with D; auto.
Qed.

Lemma g2_11 : forall A B C,
  betweenNonStrict A B A -> A <> B ->
  exists D, ~ ~ betweenNonStrict C D C /\ ~ ~ betweenNonStrict D C D /\ C <> D.
Proof.
intros A B C HABA HAB; destruct (another_point A B C HAB) as [C' HCC'].
destruct (segment_construction C' C A B) as [D [HC'CD HC1]]; [auto|].
assert (HCD : C <> D) by (intro; apply g2_5 in HC1; apply HAB; apply HC1; auto).
exists D.
assert (HCDC : ~ ~ betweenNonStrict C D C);
[|split; [|split]; [assumption|apply g2_9_aux; assumption|assumption]].
destruct (segment_construction C D B A HCD) as [E [HCDE HC2]].
assert (HC3 : ~ ~ congruent C E A A) by (apply g2_7_2 with D B; auto).
cut (~ ~ C = E);
[cut (C = E -> betweenNonStrict C D C); [tauto|intro; subst; auto]|].
cut (congruent C E A A -> C = E); [tauto|].
intro; apply cong_identity with A; auto.
Qed.

Lemma g2_12 : forall A B C,
  ~ ~ betweenNonStrict A B A -> ~ ~ betweenNonStrict A B C.
Proof.
intros A B C HB.
cut (betweenNonStrict A B A -> ~ ~ betweenNonStrict A B C); [tauto|intro HB'].
cut (~ ~ betweenNonStrict C B A); [|apply g2_10; auto].
assert (HS := bet_symmetry C B A); tauto.
Qed.

Lemma g2_13 : forall A B C,
  ~ ~ betweenNonStrict A B A -> A <> B -> ~ ~ betweenNonStrict C B C.
Proof.
intros A B C HB HAB.
cut ((B = C -> ~ ~ betweenNonStrict C B C) /\
     (~ B = C -> ~ ~ betweenNonStrict C B C)); [tauto|].
split; intro HBC.
- cut (betweenNonStrict A B A -> betweenNonStrict C B C); [tauto|intro].
  subst; apply bet_inner_transitivity with A; apply bet_symmetry, g2_6_1; auto.
- destruct (segment_construction C B B C) as [D [HCBD HC]]; [auto|].
  cut (~ ~ C = D);
  [cut (C = D -> betweenNonStrict C B C); [tauto|intro; subst; auto]|].
  assert (HABC := g2_12 A B C); assert (HABD := g2_12 A B D).
  cut (betweenNonStrict A B C -> betweenNonStrict A B D -> C = D); [tauto|].
  intros HB1 HB2; apply g2_8 with A B; auto; apply g2_2; auto.
Qed.

Lemma g2_14 : forall A B C D,
  betweenNonStrict A B A -> A <> B -> ~ ~ betweenNonStrict C D C.
Proof.
intros A B C D HB HAB; destruct (g2_11 A B D) as [E [_ []]]; auto.
apply g2_13 with E; auto.
Qed.

Lemma g2_15 : forall A B C D E,
  betweenNonStrict A B A -> A <> B -> ~ ~ betweenNonStrict C D E.
Proof.
intros A B C D E HB HAB.
cut (~ ~ betweenNonStrict D E D); [|apply g2_14 with A B; auto].
assert (HB' := g2_9 D E C); tauto.
Qed.

Lemma g2_16 : forall A B C D E,
  ~ betweenNonStrict C D E -> betweenNonStrict A B A -> ~ ~ A = B.
Proof.
intros A B C D E HNB HB HAB.
cut (~ ~ betweenNonStrict C D E); [tauto|apply g2_15 with A B; auto].
Qed.

End bet_identity_1.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From mathcomp Require Import tuple fintype bigop.

Section bet_identity_2.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}
        {Dim  : dimension}
        {ITnD : independent_Tarski_nD Pred ITn (incr (incr Dim))}.

(** The congruences given by the lower dimension axiom for the first two
    vectors I1 and I2 of the basis. *)

Lemma lower_dim_congs :
  let I1 := tnth basis (inord 0) in let I2 := tnth basis (inord 1) in
  congruent O I O I1 /\ congruent O I O I2 /\ congruent I1 I2 I I2.
Proof.
intros I1 I2; destruct lower_dim as [_ [_ [HBC1 HBC2]]].
split; [|split].
- rewrite big_ltn // in HBC1; destruct HBC1 as [HC _]; auto.
- rewrite 2?big_ltn // in HBC1; destruct HBC1 as [_ [HC _]]; auto.
- rewrite 2?big_ltn // in HBC2; destruct HBC2 as [[HC _] _]; auto.
Qed.

Lemma bet_identity_aux : forall A B, betweenNonStrict A B A -> ~ ~ A = B.
Proof.
pose I1aux := (@tnth (@n (incr (incr Dim))) Tpoint basis (inord 0)).
pose I2aux := (@tnth (@n (incr (incr Dim))) Tpoint basis (inord 1)).
pose I1 := I1aux _ _ ITnD; pose I2 := I2aux _ _ ITnD.
intros A B; apply g2_16 with I1 O I2; clear A B.
intro HB1; destruct lower_dim as [HF [HB2 _]].
destruct lower_dim_congs as [HC1 [HC2 HC3]].
assert (HOI1 : O <> I1).
  {
  intro HR; rewrite HR in HB2 HC1; apply HF, cong_identity with I1.
  apply g2_3; auto.
  }
assert (HR : I = I2) by (apply g2_8 with I1 O; auto; apply bet_symmetry; auto).
rewrite HR in HF HC3; apply HF, cong_identity with I2, g2_3; auto.
Qed.

End bet_identity_2.