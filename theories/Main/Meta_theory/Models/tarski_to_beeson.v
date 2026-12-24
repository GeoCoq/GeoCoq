Require Import GeoCoq.Axioms.beeson_s_axioms.
Require Import GeoCoq.Main.Annexes.orthogonality.

Section Tarski_to_intuitionistic_Tarski.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma cong_stability : forall A B C D,
  ~ ~ congruent A B C D -> congruent A B C D.
Proof.
intros A B C D HNN; destruct (cong_dec A B C D); tauto.
Qed.

Definition BetH A B C : Prop := betweenNonStrict A B C /\ A <> B /\ B <> C.

Lemma bet_stability : forall A B C, ~ ~ BetH A B C -> BetH A B C.
Proof.
intros A B C HNN; unfold BetH in *.
destruct (bet_dec A B C); destruct (eq_dec_points A B);
destruct (eq_dec_points B C); tauto.
Qed.

Definition T A B C : Prop := ~ (A<>B /\ B<>C /\ ~ BetH A B C).

Definition ColB A B C := ~ (~ T C A B /\ ~ T A C B /\ ~ T A B C).

Lemma between_identity_B : forall A B, ~ BetH A B A.
Proof.
intros A B [HB [HAB HBA]]; apply HAB, between_identity, HB.
Qed.

Lemma Bet_T : forall A B C, betweenNonStrict A B C -> T A B C.
Proof.
intros A B C HB [HAB [HBC HNB]]; apply HNB; repeat split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma BetH_Bet : forall A B C, BetH A B C -> betweenNonStrict A B C.
Proof. intros A B C [HB _]; exact HB. Qed.

Lemma T_Bet : forall A B C, T A B C -> betweenNonStrict A B C.
Proof.
intros A B C HT; destruct (bet_dec A B C) as [|HNB]; [assumption|exfalso].
apply HT; split; [intro; subst; apply HNB, between_trivial2|].
split; [intro; subst; apply HNB, between_trivial|intros [HB _]; contradiction].
Qed.

(* Unused in GeoCoq. *)
Lemma NT_NBet : forall A B C, ~ T A B C -> ~ betweenNonStrict A B C.
Proof. intros A B C HNT HB; apply HNT, Bet_T, HB. Qed.

Lemma T_dec : forall A B C, T A B C \/ ~ T A B C.
Proof.
intros A B C; destruct (bet_dec A B C) as [HB|HNB];
[left; apply Bet_T, HB|right; intro HT; apply HNB, T_Bet, HT].
Qed.

Lemma between_inner_transitivity_B : forall A B C D : Tpoint,
  BetH A B D -> BetH B C D -> BetH A B C.
Proof.
intros A B C D [HB1 [HAB HBD]] [HB2 [HBC HCD]].
split; [apply between_inner_transitivity with D|split]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ColB_Col : forall A B C, ColB A B C -> collinear A B C.
Proof.
intros A B C HCol.
destruct (T_dec A B C) as [HT|HT1]; [left; apply T_Bet, HT|].
destruct (T_dec A C B) as [HT|HT2];
[right; left; apply between_symmetry, T_Bet, HT|].
destruct (T_dec C A B) as [HT|HT3]; [right; right; apply T_Bet, HT|].
exfalso; apply HCol; repeat split; assumption.
Qed.

Lemma Diff_Col_ColB : forall A B C, collinear A B C -> ColB A B C.
Proof.
intros A B C [HB|[HB|HB]] [HNT1 [HNT2 HNT3]].
- apply HNT3, Bet_T, HB.
- apply HNT2, Bet_T, between_symmetry, HB.
- apply HNT1, Bet_T, HB.
Qed.

Lemma NColB_NDiffCol : forall A B C, ~ ColB A B C -> ~ collinear A B C.
Proof. intros A B C HNCB HC; apply HNCB, Diff_Col_ColB, HC. Qed.

(* Unused in GeoCoq. *)
Lemma NColB_NColOrEq : forall A B C, ~ ColB A B C -> ~ collinear A B C.
Proof. exact NColB_NDiffCol. Qed.

Lemma inner_pasch_B : forall A B C P Q,
  BetH A P C -> BetH B Q C -> ~ ColB A B C ->
  exists x, BetH P x B /\ BetH Q x A.
Proof.
intros A B C P Q [HB1 [HAP HPC]] [HB2 [HBQ HQC]] HNC.
apply NColB_NDiffCol in HNC.
destruct (inner_pasch A B C P Q HB1 HB2) as [X [HB3 HB4]].
exists X; split; split; try assumption; split; intro; subst; apply HNC; ColR.
Qed.

Lemma between_symmetry_B : forall A B C, BetH A B C -> BetH C B A.
Proof.
intros A B C [HB [HAB HBC]]; split; [Between|split; auto].
Qed.

Lemma five_segment_B : forall A A' B B' C C' D D' : Tpoint,
    congruent A B A' B' ->
    congruent B C B' C' ->
    congruent A D A' D' ->
    congruent B D B' D' ->
    ~ (A <> B /\ B <> C /\ ~ BetH A B C) ->
    ~ (A' <> B' /\ B' <> C' /\ ~ BetH A' B' C') ->
    A <> B -> congruent C D C' D'.
Proof.
intros A A' B B' C C' D D' HC1 HC2 HC3 HC4 HT1 HT2 HAB.
apply five_segment with A A' B B'; try assumption; apply T_Bet; assumption.
Qed.

Lemma segment_construction_B : forall A B C D,
  A <> B -> exists E, T A B E /\ congruent B E C D.
Proof.
intros A B C D HAB; destruct (segment_construction A B C D) as [E [HB HC]].
exists E; split; [apply Bet_T|]; assumption.
Qed.

Lemma lower_dim_B : ~ T PC PA PB /\ ~ T PA PC PB /\ ~ T PA PB PC.
Proof.
assert (HNBet := lower_dim); repeat split; intro HT; apply HNBet.
- right; right; apply T_Bet, HT.
- right; left; apply between_symmetry, T_Bet, HT.
- left; apply T_Bet, HT.
Qed.

Instance Beeson_follows_from_Tarski :
  Beeson_neutral.
Proof.
exact (Build_Beeson_neutral
 Tpoint BetH congruent
 cong_stability
 bet_stability
 cong_identity
 cong_inner_transitivity
 cong_pseudo_reflexivity
 segment_construction_B
 five_segment_B
 between_identity_B
 between_symmetry_B
 between_inner_transitivity_B
 inner_pasch_B
 PA PB PC
 lower_dim_B).
Qed.

End Tarski_to_intuitionistic_Tarski.