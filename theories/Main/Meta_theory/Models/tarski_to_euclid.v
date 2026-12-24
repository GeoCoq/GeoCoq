Require Import GeoCoq.Main.Annexes.parallel.
Require Import GeoCoq.Axioms.euclidean_axioms.
Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Meta_theory.Continuity.elementary_continuity_props.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.

Import circles.
Import euclidean_axioms.

Section Tarski_neutral_to_Euclid_neutral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition Tcircle : Type := Tpoint*Tpoint*Tpoint %type.

Definition OnCirc P (C:Tcircle) :=
  match C with
  (X,A,B) => tarski_axioms.congruent X P A B
  end.

Definition CI (J:Tcircle) A C D := J=(A,C,D) /\ C<>D.

Definition InCirc P (J:Tcircle) :=
   match J with
  (C,A,B) =>
   exists X Y, Definitions.between X C Y /\ tarski_axioms.congruent C Y A B /\
               tarski_axioms.congruent C X A B /\ Definitions.between X P Y
  end.

Definition OutCirc P (J:Tcircle) :=
   match J with
  (C,A,B) =>
      exists X, Definitions.between C X P /\ tarski_axioms.congruent C X A B
 end.

Lemma on :
 forall A B C D J, CI J A C D /\ OnCirc B J ->
                   tarski_axioms.congruent A B C D.
Proof.
intros A B C D J [[HJ HCD] HB]; subst J; exact HB.
Qed.

Lemma inside : forall A B C J P,
  CI J C A B /\ InCirc P J <->
  exists X Y, CI J C A B /\
   Definitions.between X C Y /\
   tarski_axioms.congruent C Y A B /\
   tarski_axioms.congruent C X A B /\
   Definitions.between X P Y.
Proof.
intros A B C J P; unfold InCirc, CI; split.
- intros [[HJ HAB] HP]; subst J; destruct HP as [X [Y HXY]].
  exists X, Y; split; [split; auto|exact HXY].
- intros [X [Y [[HJ HAB] HXY]]]; subst J.
  split; [split; auto|exists X, Y; exact HXY].
Qed.

Lemma outside : forall A B C J P,
  CI J C A B /\ OutCirc P J <->
  exists X, CI J C A B /\ Definitions.between C X P /\
   tarski_axioms.congruent C X A B.
Proof.
intros A B C J P; unfold OutCirc, CI; split.
- intros [[HJ HAB] HP]; subst J; destruct HP as [X HX].
  exists X; split; [split; auto|exact HX].
- intros [X [[HJ HAB] HX]]; subst J.
  split; [split; auto|exists X; exact HX].
Qed.

(** Three distinct points none of which is strictly between the two others
    are not collinear (nCol of the euclidean axioms). *)

Lemma between3_ncol : forall A B C,
  A <> B -> A <> C -> B <> C ->
  ~ Definitions.between A B C -> ~ Definitions.between A C B ->
  ~ Definitions.between B A C -> ~ Definitions.collinear A B C.
Proof.
intros A B C HAB HAC HBC HN1 HN2 HN3 [HCol|[HCol|HCol]].
- apply HN1; split; [Between|split; auto].
- apply HN2; split; [Between|split; auto].
- apply HN3; split; [Between|split; auto].
Qed.

End Tarski_neutral_to_Euclid_neutral.

Section circle_continuity.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma bet_cases : forall B C D1 D2,
 C<>B ->
 Definitions.between D1 B D2 ->
 Definitions.between D1 C D2 ->
 Definitions.between D1 B C \/ Definitions.between C B D2.
Proof.
intros B C D1 D2 HCB [HB1 [HD1B HBD2]] [HB2 _].
destruct (l5_3 D1 C B D2 HB2 HB1) as [HB3|HB3].
- right; split; [eBetween|split; auto].
- left; split; [assumption|split; auto].
Qed.

(** The line through A and a point B of a radius C D cuts the circle of
    center C through D in two points on each side of B. *)

Lemma circle_line_aux :
  two_points_line_circle -> forall A B C D,
  A <> B -> betweenNonStrict C B D -> B <> D ->
  exists X Y, Definitions.collinear A B X /\ Definitions.collinear A B Y /\
              onCircle X C D /\ onCircle Y C D /\ Definitions.between X B Y.
Proof.
intros HTP A B C D HAB HBet HBD.
destruct (HTP C D A B B) as [Z1 [Z2 [HCol1 [HOn1 [HCol2 [HOn2 [HBet' HNE]]]]]]];
[Col|assumption|assumption|].
assert (HZ1B : Z1 <> B)
  by (intro; subst; apply HBD, (between_cong C); assumption).
assert (HZ2B : B <> Z2)
  by (intro; subst; apply HBD, (between_cong C); assumption).
exists Z1, Z2; repeat split; auto.
Qed.

Lemma circle_line :
 circle_circle ->
 forall A B C K P Q,
    CI K C P Q -> InCirc B K ->  A <> B ->
    exists X Y, Definitions.collinear A B X /\ Definitions.collinear A B Y /\
  OnCirc X K /\ OnCirc Y K /\ Definitions.between X B Y.
Proof.
intros HCC A B C K P Q [HK HPQ] HIn HAB; subst K.
apply circle_circle__circle_circle_bis,
      circle_circle_bis__one_point_line_circle,
      one_point_line_circle__two_points_line_circle in HCC.
destruct HIn as [D1 [D2 [HB [HC2 [HC1 HBB]]]]].
assert (HD : exists D, betweenNonStrict C B D /\ B <> D /\ congruent C D P Q).
  {
  destruct (eq_dec_points B C) as [HBC|HBC].
  - subst; exists D2; destruct HB as [_ [_ HCD2]].
    split; [Between|split; assumption].
  - destruct (bet_cases B C D1 D2) as [[HB' [HD1B _]]|[HB' [_ HBD2]]];
    [auto|assumption|assumption|..].
    + exists D1; split; [Between|split; auto].
    + exists D2; split; [assumption|split; assumption].
  }
destruct HD as [D [HBet [HBD HCD]]].
destruct (circle_line_aux HCC A B C D HAB HBet HBD)
  as [X [Y [HX [HY [HOX [HOY HXY]]]]]].
exists X, Y; split; [|split; [|split; [|split]]]; try assumption;
unfold OnCirc, onCircle in *; CongR.
Qed.

Lemma circle_circle' :
 circle_circle ->
 forall C D F G J K P Q R S,
    CI J C R S -> InCirc P J ->
    OutCirc Q J -> CI K D F G ->
    OnCirc P K -> OnCirc Q K ->
    exists X, OnCirc X J /\ OnCirc X K.
Proof.
intros HCC C D F G J K P Q R S [HJ HRS] HIn HOut [HK HFG] HOP HOQ.
subst J K; unfold OnCirc in *.
destruct HIn as [D1 [D2 [HB [HC2 [HC1 HBP]]]]].
destruct HOut as [X [[HBX _] HCX]].
assert (HIn : insideCircle P C D1).
  {
  unfold insideCircle.
  destruct (eq_dec_points C P) as [HCP|HCP]; [subst; apply le_trivial|].
  destruct (bet_cases P C D1 D2) as [[HB' _]|[HB' _]];
  [auto|assumption|assumption|..].
  - exists P; split; [Between|Cong].
  - apply l5_6 with C P C D2; [exists P; split; [assumption|Cong]|Cong|CongR].
  }
assert (HOutC : outsideCircle Q C D1) by (exists X; split; [assumption|CongR]).
destruct (HCC C D1 D Q P Q) as [Z [HZ1 HZ2]];
[unfold onCircle; CongR|unfold onCircle; Cong|assumption|assumption|].
exists Z; unfold onCircle in *; split; CongR.
Qed.

End circle_continuity.

Section Neutral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Global Instance Euclid_neutral_follows_from_Tarski_neutral : euclidean_neutral.
Proof.
eapply (Build_euclidean_neutral Tpoint Tcircle tarski_axioms.congruent
          Axioms.Definitions.between tarski_axioms.PA tarski_axioms.PB
          tarski_axioms.PC CI).
- intros B C D E P Q HC1 HC2; CongR.
- intros A B; Cong.
- intros A B; Cong.
- intros A B C a b c HC1 HC2 [HB1 _] [HB2 _].
  apply (l2_11 A B C a b c); assumption.
- intros A B HNN; destruct (eq_dec_points A B); tauto.
- intros A B C J P [HJ HBC] [X [Y [U [[HJ' HXY] HC]]]]; subst J.
  injection HJ'; intros; subst; assumption.
- assert (HN : ~ collinear tarski_axioms.PA tarski_axioms.PB tarski_axioms.PC)
    by exact lower_dim.
  unfold nCol, neq; simpl.
  repeat split; intro HF; apply HN;
  first [rewrite HF; Col|destruct HF as [HF _]; Col].
- intros A B [HB [HAB _]]; apply HAB, between_identity, HB.
- intros A B C [HB [HAB HBC]]; split; [Between|split; auto].
- intros A B C D [HB1 [HAB HBD]] [HB2 [HBC HCD]].
  split; [eBetween|split; assumption].
- intros A B C D [HB1 [HAB HBD]] [HB2 [HAC HCD]] HNB1 HNB2.
  destruct (eq_dec_points B C) as [|HBC]; [assumption|exfalso].
  destruct (l5_3 A B C D HB1 HB2) as [HB|HB];
  [apply HNB1|apply HNB2]; repeat split; auto.
- intros A B C D HAB HC HCD; treat_equalities; auto.
- intros A B C D a b c d HC1 HC2 HC3 [HB1 [HAB _]] [HB2 _] HC4.
  assert (HC : congruent C D c d)
    by (apply (five_segment A a B b C c D d); auto).
  Cong.
- intros A B C P Q [HB1 [HAP HPC]] [HB2 [HBQ HQC]]
         [HAC [HAB [HCB [HN1 [HN2 HN3]]]]].
  assert (HNCol : ~ collinear A C B) by (apply between3_ncol; auto).
  destruct (inner_pasch A B C P Q HB1 HB2) as [X [HXa HXb]].
  exists X; split; split; try Between; split; intro; treat_equalities;
  apply HNCol; ColR.
- intros A B C P Q [HB1 [HAP HPC]] [HB2 [HBC HCQ]]
         [HBQ [HBA [HQA [HN1 [HN2 HN3]]]]].
  assert (HNCol : ~ collinear B Q A) by (apply between3_ncol; auto).
  destruct (outer_pasch Q A C B P) as [X [HXa HXb]]; [Between|assumption|].
  exists X; split; split; try Between; split; intro; treat_equalities;
  apply HNCol; ColR.
- intros A B HAB; destruct (segment_construction A B A B) as [X [HB HC]].
  exists X; split; [assumption|split; [assumption|]].
  intro; treat_equalities; auto.
- intros A B HAB; exists (A, A, B); split; auto.
Defined.

End Neutral.

Section RulerAndCompass.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TRC  : Tarski_ruler_and_compass TnEQD TL2D}.

Lemma BetS_BetS : forall A B C,
 Definitions.between A B C <-> BetS A B C.
Proof. intros A B C; split; auto. Qed.

Lemma Col_Col : forall A B C,
 Definitions.collinear A B C <-> Col A B C.
Proof.
intros A B C; unfold Definitions.collinear, Col, BetS, eq; simpl; split.
- intro HCol.
  destruct (eq_dec_points A B) as [|HAB]; [left; assumption|].
  destruct (eq_dec_points A C) as [|HAC]; [right; left; assumption|].
  destruct (eq_dec_points B C) as [|HBC]; [do 2 right; left; assumption|].
  destruct HCol as [HB|[HB|HB]].
  + do 4 right; left; split; [Between|split; auto].
  + do 5 right; split; [Between|split; auto].
  + do 3 right; left; split; [Between|split; auto].
- intro HE; change (Definitions.collinear A B C).
  destruct HE as [HE|[HE|[HE|[HB|[HB|HB]]]]];
  first [solve [subst; Col]|destruct HB as [HB _]; Col].
Qed.

Lemma nCol_not_Col : forall A B C,
 nCol A B C -> ~ Col A B C.
Proof.
unfold nCol.
unfold Col.
intuition.
Qed.

Lemma InCirc_not_OnCirc: forall J A,
 InCirc J A -> ~ OnCirc J A.
Proof.
intros J A; destruct A as [[X C] D]; simpl.
intros [U [V [[HB1 [HUX HXV]] [HC1 [HC2 [HB2 [HUJ HJV]]]]]]] HC3.
assert (HM1 : midpoint X U V) by (split; [assumption|CongR]).
assert (HM2 : midpoint X J V)
  by (apply (cong_col_mid J X V); [assumption|ColR|CongR]).
treat_equalities; intuition.
Qed.

Lemma InCircCenter: forall U V W, V<>W -> InCirc U (U, V, W).
Proof.
intros U V W HVW; simpl.
destruct (eq_dec_points U V) as [HUV|HUV].
- subst; destruct (symmetric_point_construction W V) as [Y HY].
  exists W, Y; assert_diffs; repeat split; Between; Cong.
- destruct (segment_construction_3 U V V W HUV HVW) as [X [HX HCX]].
  destruct (symmetric_point_construction X U) as [Y HY].
  assert_diffs; assert_bets.
  exists X, Y; split; [repeat split; auto|].
  split; [apply cong_transitivity with U X; Cong|].
  split; [Cong|repeat split; auto].
Qed.

Lemma InCirc_InCirc : forall A K, euclidean_axioms.InCirc A K -> InCirc A K.
Proof.
intros A K [X [Y [C0 [V [W [[HK HVW] HW]]]]]]; subst K; simpl in *.
destruct HW as [HE|[[HB [HC0Y HYX]] [HC1 HC2]]].
- unfold eq in HE; subst A; apply InCircCenter; assumption.
- assert (HC0A : C0 <> A) by (intro; treat_equalities; auto).
  destruct (segment_construction_3 C0 A V W HC0A HVW) as [X0 [HX0 HX1]].
  destruct (symmetric_point_construction X0 C0) as [Y0 HY0].
  assert (HLt : lessThan C0 A C0 X0)
    by (apply (cong2_lt__lt C0 Y C0 X); [apply bet__lt1213; auto|Cong|CongR]).
  assert (HB' : betweenNonStrict C0 A X0).
    {
    destruct HX0 as [_ [_ [HB'|HB']]]; [assumption|exfalso].
    apply (lt__nle C0 A C0 X0 HLt), bet__le1213; assumption.
    }
  assert (HAX0 : A <> X0)
    by (intro; subst; destruct HLt as [_ HF]; apply HF; Cong).
  assert (HC0X0 : C0 <> X0) by (intro; treat_equalities; auto).
  exists X0, Y0; split; [split; [Between|split; assert_diffs; auto]|].
  split; [CongR|split; [Cong|]].
  split; [eBetween|split; [auto|intro; subst Y0]].
  apply HC0A, (between_equality C0 A X0); [assumption|destruct HY0; Between].
Qed.

Lemma OnCirc_OnCirc : forall A P Q R,
  Q <> R -> OnCirc A (P,Q,R) -> euclidean_axioms.OnCirc A (P,Q,R).
Proof.
intros A P Q R H H0.
unfold OnCirc in *.
unfold euclidean_axioms.OnCirc.
exists Q.
exists R.
exists P.
unfold euclidean_axioms.CI;simpl;unfold CI.
auto.
Qed.

Lemma CI_OnCirc_OnCirc : forall A K C P Q,
  CI K C P Q -> OnCirc A K -> euclidean_axioms.OnCirc A K.
Proof.
intros A K C P Q [HK HPQ] HA; subst K; apply OnCirc_OnCirc; assumption.
Qed.

Lemma eOnCirc_OnCirc : forall A K, euclidean_axioms.OnCirc A K -> OnCirc A K.
Proof.
intros A K [X [Y [U [[HK HXY] HC]]]]; subst K; exact HC.
Qed.

Lemma eOutCirc_OutCirc : forall A K,
  euclidean_axioms.OutCirc A K -> OutCirc A K.
Proof.
intros A K [X [U [V [W [[HK HVW] [HB HC]]]]]]; subst K.
exists X; split; assumption.
Qed.

Global Instance
  Euclid_neutral_ruler_compass_follows_from_Tarski_ruler_and_compass :
  euclidean_neutral_ruler_compass Euclid_neutral_follows_from_Tarski_neutral.
Proof.
assert (cc : circle_circle).
  {
  cut (circle_circle_axiom);
  [apply equivalent_variants_of_circle_circle; simpl; tauto|
   unfold circle_circle_axiom; exact circle_circle_continuity].
  }
split.
- intros A B C K P Q HK HIn HAB.
  apply InCirc_InCirc in HIn.
  destruct (circle_line cc A B C K P Q HK HIn HAB)
    as [X [Y [HX [HY [HOX [HOY HXY]]]]]].
  assert (HOX' := CI_OnCirc_OnCirc X K C P Q HK HOX).
  assert (HOY' := CI_OnCirc_OnCirc Y K C P Q HK HOY).
  destruct HXY as [HBXY [HXB HBY]].
  destruct (bet_dec A B Y) as [HABY|HNABY].
  + exists X, Y; split; [apply Col_Col; assumption|].
    split; [split; [assumption|split; assumption]|].
    split; [assumption|split; [assumption|split; [assumption|auto]]].
  + exists Y, X; split; [apply Col_Col; assumption|].
    split.
    * split; [|split; auto].
      destruct HX as [HX|[HX|HX]]; [assumption|exfalso; apply HNABY..].
      -- apply outer_transitivity_between2 with X; Between.
      -- apply (between_exchange3 X); Between.
    * split; [assumption|split; [assumption|split; [Between|auto]]].
- intros C D F G J K P Q R S HJ HIn HOut HK HOP HOQ.
  apply InCirc_InCirc in HIn; apply eOutCirc_OutCirc in HOut.
  apply eOnCirc_OnCirc in HOP; apply eOnCirc_OnCirc in HOQ.
  destruct (circle_circle' cc C D F G J K P Q R S HJ HIn HOut HK HOP HOQ)
    as [X [HXJ HXK]].
  exists X; split;
  [apply (CI_OnCirc_OnCirc X J C R S)|apply (CI_OnCirc_OnCirc X K D F G)];
  assumption.
Defined.

End RulerAndCompass.

Section Euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TRC  : Tarski_ruler_and_compass TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma Euclid5 :
   forall a p q r s t,
    BetS r t s -> BetS p t q -> BetS r a q ->
    Cong p t q t -> Cong t r t s -> nCol p q s ->
    exists X, BetS p a X /\ BetS s q X.
Proof.
intros a p q r s t HB1 HB2 HB3 HC1 HC2 HNC.
assert (HE5 : euclid_5).
  {
  assert (HPP :=
    equivalent_postulates_without_decidability_of_intersection_of_lines_bis).
  unfold all_equiv.all_equiv in HPP.
  apply (HPP tarski_s_parallel_postulate); simpl; auto 10.
  unfold tarski_s_parallel_postulate; apply euclid.
  }
destruct (HE5 p q r s t a) as [X [HX1 HX2]].
- exact HB2.
- exact HB1.
- destruct HB3 as [HB3 [HRA HAQ]]; split; [Between|split; auto].
- intro HCol; apply Col_Col in HCol; apply nCol_not_Col in HNC; auto.
- exact HC1.
- simpl in HC2; Cong.
- exists X; split; assumption.
Qed.

Global Instance Euclid_follows_from_Tarski_euclidean :
  euclidean_euclidean
    Euclid_neutral_ruler_compass_follows_from_Tarski_ruler_and_compass.
Proof. split; apply Euclid5. Qed.

End Euclidean.