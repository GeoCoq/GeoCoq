Require Export GeoCoq.Main.Annexes.circles.
Require Export GeoCoq.Axioms.continuity_axioms.

Section Tangency.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Euclid Book III, Prop 11 and Prop 12
    We do not need to distinguish between internal or external tangency. *)

(** If two circles are tangent, the common point is on the line joining the
    centers. *)

Lemma TangentCC_Col : forall A B C D X,
  TangentCC A B C D -> onCircle X A B -> onCircle X C D ->
  collinear X A C.
Proof.
intros A B C D X [T [[HT1 HT2] HUnique]] HX1 HX2.
destruct (eq_dec_points A C) as [|HAC]; [subst; Col|].
destruct (ex_sym1 A C X HAC) as [Y [_ [M [HColM [HMid HRefl]]]]].
assert (HCongA : congruent X A Y A)
  by (apply (is_image_col_cong A C X Y A HAC HRefl); Col).
assert (HCongC : congruent X C Y C)
  by (apply (is_image_col_cong A C X Y C HAC HRefl); Col).
assert (HTX : T = X) by (apply HUnique; split; assumption).
subst T.
assert (HXY : X = Y).
  {
  apply HUnique; split;
  [apply cong_transitivity with A X|apply cong_transitivity with C X]; Cong.
  }
subst Y; treat_equalities; Col.
Qed.

Lemma tangent_neq : forall A B O P,
  O <> P -> Tangent A B O P -> A <> B.
Proof.
intros A B O P HOP [T [[HCol HT] HUnique]] HAB; subst B.
destruct (symmetric_point_construction T O) as [T' HT'].
assert (HT'On : onCircle T' O P)
  by (apply (symmetric_oncircle T T' O P); assumption).
assert (HTT' : T = T') by (apply HUnique; split; Col).
subst T'; apply l7_3 in HT'; subst T.
treat_equalities; auto.
Qed.

(** A line going through the center is not tangent to the circle. *)

Lemma diam_not_tangent : forall O P A B,
  P <> O -> collinear O A B -> ~ Tangent A B O P.
Proof.
intros O P A B HOP HCol [Q [[HQCol HQOn] HQUnique]].
destruct (eq_dec_points A B) as [|HAB].
- subst B.
  destruct (segment_construction Q O O P) as [Q' [HQ'1 HQ'2]].
  assert_diffs; finish.
- destruct (diff_col_ex3 A B O) as [C [HOC [HAC [HBC HColC]]]]; [Col|].
  destruct (diam_points O P C) as [Q1 [Q2 [HBet [HQ1Q2C [HQ1On HQ2On]]]]].
  assert (HQ1Q2 : Q1 <> Q2) by (intro; treat_equalities; auto).
  assert (HQQ1 : Q = Q1) by (apply HQUnique; split; ColR).
  assert (HQQ2 : Q = Q2) by (apply HQUnique; split; ColR).
  treat_equalities; auto.
Qed.

(** Every point on the tangent different from the point of tangency is
    strictly outside the circle. *)

Lemma tangent_out : forall A B O P T X,
  X <> T -> collinear A B X -> TangentAt A B O P T ->
  outsideCircleStrict X O P.
Proof.
intros A B O P T X HXT HCol [HTan [HColT HT]].
destruct (eq_dec_points O P) as [|HOP];
[subst P; split; [apply le_trivial|intro; treat_equalities; finish]|].
apply ninc__outcs; intro HIn; apply HXT.
destruct (chord_completion O P T X HT HIn) as [T' [HT' HBet]].
assert (HAB : A <> B) by (apply (tangent_neq A B O P); auto).
destruct HTan as [TT [[HColTT HTT] HUnique]].
assert (HTTT : TT = T) by (apply HUnique; split; assumption).
subst TT.
assert (HTT' : T = T') by (apply HUnique; split; [ColR|assumption]).
subst T'; symmetry; apply between_identity, HBet.
Qed.

(** If line AB is tangent to a circle of center O at a point T, then OT is
    perpendicular to AB. This is Euclid Book III, Prop 18 *)

Lemma tangentat_perp : forall A B O P T,
  O <> P -> TangentAt A B O P T -> perpendicular A B O T.
Proof.
intros A B O P T HOP [HTan [HColT HT]].
assert (HAB := tangent_neq A B O P HOP HTan).
assert (HNC : ~ collinear A B O)
  by (intro; apply (diam_not_tangent O P A B); Col).
destruct (l8_18_existence A B O HNC) as [R [HColR HPerp]].
destruct (eq_dec_points T R) as [|HTR]; [subst; assumption|exfalso].
destruct (symmetric_point_construction T R) as [T' HT'].
assert (HPerp' : perpendicular T R O R) by (apply perp_col2 with A B; Col).
assert (HPer : rightAngle O R T) by (apply perp_per_1; Perp).
assert (HCong := per_double_cong O R T T' HPer HT').
assert (HT'On : onCircle T' O P)
  by (apply cong_transitivity with O T; Cong).
destruct HTan as [TT [[HColTT HTT] HUnique]].
assert (HEq1 : TT = T) by (apply HUnique; split; assumption).
assert (HEq2 : TT = T') by (apply HUnique; split; [ColR|assumption]).
subst; treat_equalities; auto.
Qed.

(** AB is tangent to the circle (O,P) iff they intersect at a point X
    such that AB is perpendicular to OX. *)

Lemma tangency_chara : forall A B O P, P <> O ->
  (exists X, onCircle X O P /\ perpendicularAt X A B O X) <-> Tangent A B O P.
Proof.
intros A B O P HPO; split.
- intros [T [HT HPerpAt]].
  assert (HColT : collinear A B T) by ColR.
  exists T; split; [split; assumption|intros X [HColX HX]].
  destruct (eq_dec_points T X) as [|HTX]; [assumption|exfalso].
  assert (HPerp : perpendicular T X O T)
    by (apply l8_14_2_1a in HPerpAt; apply (perp_col2 A B); auto).
  assert (HPer : rightAngle X T O) by (apply perp_per_1; Perp).
  assert (HNC : ~ collinear X T O) by (apply perp_not_col in HPerp; Col).
  destruct (l11_46 X T O) as [_ [_ HNCong]]; [assert_diffs; auto..|].
  apply HNCong, cong_transitivity with O P; Cong.
- intro HTan.
  assert (Hdup := HTan); destruct Hdup as [T [[HColT HT] HUnique]].
  exists T; split; [assumption|].
  apply (l8_14_2_1b_bis A B O T T); Col.
  apply (tangentat_perp A B O P T); [auto|split; [|split]; assumption].
Qed.

Lemma tangency_chara2 : forall A B O P Q,
  onCircle Q O P -> collinear Q A B ->
  ((forall X, collinear A B X -> X = Q \/ outsideCircleStrict X O P) <->
   Tangent A B O P).
Proof.
intros A B O P Q HQ HCol; split.
- intro HOut; exists Q; split; [split; Col|intros X [HColX HX]].
  destruct (HOut X HColX) as [|[_ HNCong]]; [auto|exfalso; apply HNCong; Cong].
- intros HTan X HColX.
  destruct (eq_dec_points X Q) as [|HXQ]; [left; assumption|right].
  apply (tangent_out A B O P Q X); [assumption..|split; [|split]; Col].
Qed.

Lemma tangency_chara3 : forall A B O P Q,
  A <> B -> onCircle Q O P -> collinear Q A B ->
  ((forall X, collinear A B X -> outsideCircle X O P) <-> Tangent A B O P).
Proof.
intros A B O P Q HAB HQ HCol; split.
- intro HOut; apply (tangency_chara2 A B O P Q HQ HCol).
  intros X HColX.
  destruct (eq_dec_points X Q) as [|HXQ]; [left; assumption|right].
  split; [apply HOut, HColX|intro HCong].
  destruct (midpoint_existence X Q) as [M HM].
  assert (HMIn : insideCircleStrict M O P)
    by (apply (bet_inc2__incs O P Q X M); Circle;
        [assert_diffs; auto|assert_diffs; auto|Between]).
  assert (HColM : collinear A B M) by ColR.
  apply (le__nlt O P O M); [apply HOut, HColM|assumption].
- intros HTan X HColX.
  destruct (eq_dec_points X Q) as [|HXQ]; [subst X; finish|].
  apply outcs__outc, (tangent_out A B O P Q X);
  [assumption..|split; [|split]; Col].
Qed.

(** Euclid Book III Prop 5
    If two circles cut one another, then they do not have the same center. *)

Lemma intercc__neq : forall A B C D, InterCC A B C D -> A <> C.
Proof.
intros A B C D [P [Q [HNEq [HPQ [HPC [HQC [HPA HQA]]]]]]] HAC; subst C.
apply HNEq; unfold EqC; intro X.
assert (HCong : congruent A B A D) by (apply cong_transitivity with A P; Cong).
split; intro HX;
[apply cong_transitivity with A B|apply cong_transitivity with A D]; Cong.
Qed.

(** Euclid Book III Prop 6
    If two circles touch one another, then they do not have the same center. *)

Lemma tangentcc__neq : forall A B C D,
  A <> B -> TangentCC A B C D -> A <> C.
Proof.
intros A B C D HAB [T [[HT1 HT2] HUnique]] HAC; subst C.
assert (HCong : congruent A B A D) by (apply cong_transitivity with A T; Cong).
assert (HTB : T = B)
  by (apply HUnique; split; [apply onc212|unfold onCircle; Cong]).
subst T.
destruct (symmetric_point_construction B A) as [B' [HBet HCong']].
assert (HBB' : B = B')
  by (apply HUnique; split; unfold onCircle;
      [|apply cong_transitivity with A B]; Cong).
subst B'; treat_equalities; auto.
Qed.

Lemma interccat__neq : forall A B C D P Q,
  InterCCAt A B C D P Q -> A <> C.
Proof.
intros A B C D P Q HInter.
apply intercc__neq with B D; exists P, Q; assumption.
Qed.

(** Prop 17 construction of the tangent to a circle at a given point *)

Lemma tangent_construction : forall O P X,
  segment_circle -> outsideCircle X O P -> exists Y, Tangent X Y O P.
Proof.
intros O P X HSC HOut.
destruct (eq_dec_points O P) as [|HOP];
[subst P; exists O, O; split; [split; [Col|apply onc212]|];
 intros X' [_ HX']; unfold onCircle in HX'; treat_equalities; auto|].
assert (HOX : O <> X) by (intro; subst X; apply HOP, le_zero with O, HOut).
destruct (circle_cases O P X) as [HOn|[HIn|HOutS]];
[destruct (perp_exists X O X HOX) as [Y HPerp];
 exists Y; apply tangency_chara; [auto|exists X; split; [assumption|Perp]]
|exfalso; apply lt__nle in HIn; contradiction|].
destruct (onc_exists O P X) as [U [HU HOutU]]; [auto..|].
assert (HBetU : betweenNonStrict O U X).
  {
  destruct HOutU as [_ [_ [HBet|HBet]]]; [|assumption].
  exfalso; apply (le__nlt O X O U); [exists X; split; Cong|].
  apply (cong2_lt__lt O P O X); Cong.
  }
assert (HUO : U <> O) by (intro; treat_equalities; auto).
destruct (perp_exists U O U) as [R HPerp]; [auto|].
destruct (symmetric_point_construction X O) as [W [HBetW HCongW]].
destruct (segment_construction_2 R U W X) as [T [HT HCongT]];
[apply perp_distinct in HPerp; destruct HPerp; auto|].
assert (HUIn : insideCircleStrict U O X)
  by (apply (cong2_lt__lt O P O X); Cong).
assert (HTOut : outsideCircleStrict T O X)
  by (apply (diam_cong_incs__outcs O X X W U T); Cong;
      repeat split; Cong; unfold onCircle; Cong).
destruct (HSC O X U T) as [Y [HBetY HY]];
[apply incs__inc, HUIn|apply outcs__outc, HTOut|].
assert (HYO : Y <> O) by (intro; treat_equalities; auto).
destruct (onc_exists O P Y) as [V [HV HOutV]]; [auto..|].
exists V.
assert (HBetV : betweenNonStrict O V Y).
  {
  destruct HOutV as [_ [_ [HBet|HBet]]]; [|assumption].
  exfalso; apply (le__nlt O Y O V); [exists Y; split; Cong|].
  apply (cong2_lt__lt O P O X); Cong.
  }
assert (HCongXY : congruent O X O Y) by Cong.
assert (HCongUV : congruent O U O V)
  by (apply cong_transitivity with O P; Cong).
assert (HVO : V <> O) by (intro; treat_equalities; auto).
assert (HUY : U <> Y)
  by (intro; subst Y; destruct HUIn as [_ HNCong]; apply HNCong; Cong).
assert (HCongA : congruentAngles X O V Y O U)
  by (apply (l11_10 U O Y Y O U X V Y U); [assert_diffs; finish|Out..]).
assert (HCong : congruent V X U Y)
  by (apply (cong2_conga_cong V O X U O Y); Cong; CongA).
assert (HCongA' : congruentAngles O U Y O V X)
  by (apply (cong3_conga O U Y O V X); auto; repeat split; Cong).
assert (HPer : rightAngle O V X).
  {
  apply (l11_17 O U Y O V X); [|assumption].
  apply (perp_col _ _ _ _ Y) in HPerp; [Perp|auto|].
  destruct HT; ColR.
  }
apply tangency_chara; [auto|exists V; split; [assumption|]].
apply per_perp_in in HPer; [Perp|auto|].
intro; treat_equalities; auto.
Qed.

Lemma interccat__ncol : forall A B C D P Q,
  InterCCAt A B C D P Q -> ~ collinear A C P.
Proof.
intros A B C D P Q HInter HCol.
assert (Hdup := HInter); destruct Hdup as [_ [HPQ [HPC [HQC [HPA HQA]]]]].
apply HPQ, (l4_18 A C); [apply (interccat__neq A B C D P Q HInter)|assumption
|apply cong_transitivity with A B|apply cong_transitivity with C D]; Cong.
Qed.

(** Euclid Book III Prop 10
    A circle does not cut a circle at more than two points. *)

Lemma cop_onc2__oreq : forall A B C D P Q,
  InterCCAt A B C D P Q -> Coplanar A C P Q ->
  forall Z, onCircle Z A B -> onCircle Z C D -> Coplanar A C P Z ->
  Z = P \/ Z = Q.
Proof.
intros A B C D P Q HInter HCop Z HZA HZC HCopZ.
assert (Hdup := HInter); destruct Hdup as [_ [HPQ [HPC [HQC [HPA HQA]]]]].
destruct (eq_dec_points Z P) as [|HZP]; [left; assumption|].
destruct (eq_dec_points Z Q) as [|HZQ]; [right; assumption|exfalso].
assert (HNC := interccat__ncol A B C D P Q HInter).
apply (interccat__neq A B C D P Q HInter); symmetry.
apply (cong2_cop2_onc3__eq A B C P Q Z); auto.
- repeat split; [assumption..|].
  apply coplanar_pseudo_trans with A C P; Cop.
- apply cong_transitivity with C D; Cong.
- apply cong_transitivity with C D; Cong.
- apply coplanar_pseudo_trans with A C P; Cop.
Qed.

End Tangency.

Section Tangency_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Lemma onc2__oreq : forall A B C D P Q,
  InterCCAt A B C D P Q ->
  forall Z, onCircle Z A B -> onCircle Z C D -> Z = P \/ Z = Q.
Proof.
intros A B C D P Q HInter Z HZA HZC.
apply (cop_onc2__oreq A B C D); [assumption|apply all_coplanar|assumption..
|apply all_coplanar].
Qed.

End Tangency_2D.