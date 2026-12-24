Require Export GeoCoq.Main.Tarski_dev.Ch13_1_projections.
Require Export GeoCoq.Main.Highschool.triangles.
Require Import GeoCoq.Main.Annexes.parallel.

Section Bisector.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Existence of the interior bisector of an angle. *)

Lemma bisector_existence : forall A B C,
  A <> B -> B <> C ->
  exists E, insideAngle E A B C /\ congruentAngles A B E E B C.
Proof.
intros A B C HAB HBC.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (out_dec B A C) as [HOut|HNOut].
  + exists C; split; [apply inangle3123; auto|].
    apply out2__conga; [apply l6_6, HOut|apply out_trivial; auto].
  + assert (HBet : betweenNonStrict A B C) by (apply not_out_bet; Col).
    assert (HAC : A <> C) by (intro; treat_equalities; auto).
    destruct (perp_exists B A C HAC) as [E HPerp].
    destruct (perp_distinct B E A C HPerp) as [HBE _].
    exists E; split; [apply in_angle_line; auto|].
    apply l11_16; auto.
    * assert (HP : perpendicular B E A B) by (apply perp_col1 with C; Col).
      apply perp_per_2; Perp.
    * assert (HP : perpendicular B E C B)
        by (apply perp_col1 with A; Col; Perp).
      apply perp_per_2; Perp.
- destruct (segment_construction B A B C) as [C' [HBet1 HCong1]].
  destruct (segment_construction B C B A) as [A' [HBet2 HCong2]].
  destruct (midpoint_existence A' C') as [I HI].
  assert (HCong : congruent B C' A' B)
    by (apply l2_11 with A C; Cong; Between).
  assert (HBC' : B <> C') by (intro; treat_equalities; auto).
  assert (HBA' : B <> A') by (intro; treat_equalities; auto).
  assert (HOut1 : onRay B A C') by (apply bet_out; auto).
  assert (HOut2 : onRay B C A') by (apply bet_out; auto).
  assert (HNCol' : ~ collinear A' B C')
    by (intro; apply HNCol; apply out_col in HOut1; apply out_col in HOut2;
        ColR).
  assert (HA'C' : A' <> C') by (intro; subst; Col).
  assert (HIA' : I <> A') by (intro; treat_equalities; auto).
  assert (HIC' : I <> C') by (intro; treat_equalities; auto).
  assert (HBI : B <> I)
    by (intro; subst I; apply HNCol'; apply midpoint_col in HI; Col).
  assert (HConga : congruentAngles C' B I A' B I).
    {
    destruct (l11_49 I C' B I A' B) as [_ HConga]; Cong;
    [|apply HConga; auto].
    apply (l11_10 A' C' B C' A' B I B I B); Out.
    apply isosceles_conga; [auto|auto|unfold isosceles; Cong].
    }
  exists I; split.
  + apply l11_25 with I C' A'; [|assumption|assumption|apply out_trivial; auto].
    repeat split; auto.
    exists I; split; [destruct HI; Between|right; apply out_trivial; auto].
  + apply l11_10 with C' I I A'; [apply conga_right_comm, HConga|..]; Out.
Qed.

Lemma not_col_bfoot_not_equality : forall A B C I H1 H2,
  ~ collinear A B C -> Coplanar A B C I ->
  collinear A B H1 -> collinear B C H2 -> congruentAngles A B I I B C ->
  perpendicular A B I H1 -> perpendicular B C I H2 ->
  H1 <> B /\ H2 <> B.
Proof.
intros A B C I H1 H2 HNCol HCop HCol1 HCol2 HConga HPerp1 HPerp2.
destruct (perp_distinct A B I H1 HPerp1) as [HAB HIH1].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
split; intro; subst; apply HNCol.
- assert (HPer : rightAngle A B I) by (apply perp_per_1; Perp).
  apply col_permutation_5, cop_per2__col with I; [Cop|auto|assumption|].
  apply l8_2, (l11_17 A B I I B C); assumption.
- assert (HPer : rightAngle I B C) by (apply perp_per_1; Perp).
  apply col_permutation_5, cop_per2__col with I;
  [Cop|auto| |apply l8_2, HPer].
  apply (l11_17 I B C A B I); [assumption|CongA].
Qed.

Lemma bisector_foot_out_out : forall A B C I H1 H2,
  ~ collinear A B C -> Coplanar A B C I -> collinear B C H2 ->
  congruentAngles A B I I B C ->
  perpendicular A B I H1 -> perpendicular B C I H2 -> onRay B H1 A ->
  onRay B H2 C.
Proof.
intros A B C I H1 H2 HNCol HCop HCol2 HConga HPerp1 HPerp2 HOut1.
assert (HCol1 : collinear A B H1) by (apply out_col in HOut1; Col).
destruct (not_col_bfoot_not_equality A B C I H1 H2) as [HBH1 HBH2];
[assumption..|].
assert (HAcute : acute H1 B I).
  {
  apply (perp_out_acute H1 B I H1); [apply out_trivial; auto|].
  apply perp_col2 with A B; Col.
  }
destruct (perp_distinct A B I H1 HPerp1) as [HAB _].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
destruct (conga_distinct A B I I B C HConga) as [_ [_ [HIB _]]].
apply (acute_col_perp__out I B C H2); [|Col|assumption].
apply (acute_conga__acute H1 B I); [assumption|].
apply (l11_10 A B I I B C); Out.
Qed.

Lemma not_col_efoot_not_equality : forall A B C I H1 H2,
  ~ collinear A B C -> Coplanar A B C I ->
  collinear A B H1 -> collinear B C H2 -> congruent I H1 I H2 ->
  perpendicular A B I H1 -> perpendicular B C I H2 ->
  H1 <> B /\ H2 <> B.
Proof.
intros A B C I H1 H2 HNCol HCop HCol1 HCol2 HCong HPerp1 HPerp2.
destruct (perp_distinct A B I H1 HPerp1) as [HAB HIH1].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
assert (HW : forall X, X <> B -> perpendicular B X I X -> congruent I X I B ->
               False).
  {
  intros X HXB HP HCongX; apply HXB.
  assert (HIX : I <> X) by (destruct (perp_distinct B X I X HP); auto).
  assert (HPer : rightAngle B X I) by (apply perp_per_1; Perp).
  apply (l8_7 I X B); [apply l8_2, HPer|].
  apply l8_2, (l11_17 B X I X B I); [assumption|].
  apply isosceles_conga; [auto|auto|unfold isosceles; Cong].
  }
destruct (eq_dec_points H1 B) as [|HH1B];
destruct (eq_dec_points H2 B) as [|HH2B].
- subst; exfalso; apply HNCol.
  apply col_permutation_4, (cop_perp2__col B A C I B); [Cop|Perp|Perp].
- subst H1; exfalso; apply (HW H2); [assumption| |Cong].
  apply perp_col with C; Col; Perp.
- subst H2; exfalso; apply (HW H1); [assumption| |Cong].
  apply perp_col with A; Col; Perp.
- split; assumption.
Qed.

End Bisector.

Ltac col_with_conga :=
  match goal with
  | H : congruentAngles ?A ?B ?I ?I ?B ?C |- collinear ?A ?B ?C =>
      first [assert (collinear A B I) by ColR;
             assert (collinear I B C)
               by (apply (col_conga_col A B I I B C); assumption)
            |assert (collinear I B C) by ColR;
             assert (congruentAngles I B C A B I)
               by (apply (conga_sym A B I I B C H));
             assert (collinear A B I)
               by (apply (col_conga_col I B C A B I); assumption)];
      ColR
  | H : congruentAngles ?A ?B ?I ?C ?B ?I |- collinear ?A ?B ?C =>
      assert (congruentAngles A B I I B C)
        by (apply (conga_right_comm A B I C B I H));
      col_with_conga
  | H : congruentAngles ?I ?B ?A ?I ?B ?C |- collinear ?A ?B ?C =>
      assert (congruentAngles A B I I B C)
        by (apply (conga_left_comm I B A I B C H));
      col_with_conga
  | H : congruentAngles ?I ?B ?A ?C ?B ?I |- collinear ?A ?B ?C =>
      assert (congruentAngles A B I C B I)
        by (apply (conga_left_comm I B A C B I H));
      col_with_conga
  | H : congruentAngles ?I ?B ?C ?A ?B ?I |- collinear ?A ?B ?C =>
      assert (congruentAngles A B I I B C)
        by (apply (conga_sym I B C A B I H));
      col_with_conga
  | H : congruentAngles ?C ?B ?I ?A ?B ?I |- collinear ?A ?B ?C =>
      assert (congruentAngles A B I C B I)
        by (apply (conga_sym C B I A B I H));
      col_with_conga
  | H : congruentAngles ?I ?B ?C ?I ?B ?A |- collinear ?A ?B ?C =>
      assert (congruentAngles I B A I B C)
        by (apply (conga_sym I B C I B A H));
      col_with_conga
  | H : congruentAngles ?C ?B ?I ?I ?B ?A |- collinear ?A ?B ?C =>
      assert (congruentAngles I B A C B I)
        by (apply (conga_sym C B I I B A H));
      col_with_conga
  end.

Section Bisector_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma equality_foot_out_out : forall A B C I H1 H2,
  ~ collinear A B C -> insideAngle I A B C ->
  collinear B C H2 -> congruent I H1 I H2 ->
  perpendicular A B I H1 -> perpendicular B C I H2 -> onRay B H1 A ->
  onRay B H2 C.
Proof.
intros A B C I H1 H2 HNCol HIn HCol2 HCong HPerp1 HPerp2 HOut1.
assert (HCol1 : collinear A B H1) by (apply out_col in HOut1; Col).
assert (HCop : Coplanar A B C I) by Cop.
destruct (not_col_efoot_not_equality A B C I H1 H2) as [HH1B HH2B];
[assumption..|].
destruct (perp_distinct A B I H1 HPerp1) as [HAB HIH1].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
assert (HIB : I <> B) by (destruct HIn as [_ [_ [HIB _]]]; assumption).
assert (HPer1 : rightAngle B H1 I)
  by (apply perp_per_1, perp_col2 with A B; Col; Perp).
assert (HPer2 : rightAngle B H2 I)
  by (apply perp_per_1, perp_col2 with B C; Col; Perp).
destruct (l11_52 B H1 I B H2 I) as [_ [HConga _]]; Cong;
[apply l11_16; auto|apply lt__le, (l11_46 B H1 I); auto|].
assert (HTS : oppositeSides I B A C).
  {
  apply in_angle_two_sides; [| |assumption]; intro HColI.
  - destruct (perp_not_col2 A B I H1 HPerp1) as [HN|HN]; apply HN; ColR.
  - destruct (perp_not_col2 B C I H2 HPerp2) as [HN|HN]; apply HN; ColR.
  }
destruct (conga_cop__or_out_ts I B H1 H2) as [HOut|HTS'];
[CopR|CongA|exfalso; apply HNCol; apply out_col in HOut; ColR|].
apply (col_one_side_out B I); [Col|].
apply invert_one_side, l9_8_1 with A; [|Side].
apply l9_2, l9_5 with H1 B; [assumption|Col|Out].
Qed.

(** The points on the bisector of an angle are at equal distances of the two
    sides. *)

Lemma bisector_perp_equality : forall A B C I H1 H2,
  Coplanar A B C I -> collinear B H1 A -> collinear B H2 C ->
  perpendicular A B I H1 -> perpendicular B C I H2 ->
  congruentAngles A B I I B C ->
  congruent I H1 I H2.
Proof.
intros A B C I H1 H2 HCop HCol1 HCol2 HPerp1 HPerp2 HConga.
destruct (perp_distinct A B I H1 HPerp1) as [HAB HIH1].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
assert (HNCol1 : ~ collinear A B I).
  {
  intro HColI.
  destruct (perp_not_col2 A B I H1 HPerp1) as [HN|HN]; apply HN; Col.
  }
destruct (col_dec A B C) as [HCol|HNCol].
- assert (HPerp2' : perpendicular A B I H2)
    by (apply perp_col2 with B C; Col).
  assert (HH : H1 = H2) by (apply (l8_18_uniqueness A B I); Col; ColR).
  subst; Cong.
- destruct (not_col_bfoot_not_equality A B C I H1 H2) as [HH1B HH2B];
  [assumption|assumption|Col|Col|assumption..|].
  assert (HPer1 : rightAngle B H1 I)
    by (apply perp_per_1, perp_col2 with A B; Col; Perp).
  assert (HPer2 : rightAngle B H2 I)
    by (apply perp_per_1, perp_col2 with B C; Col; Perp).
  assert (HW : forall X Y, onRay B H1 X -> onRay B H2 Y ->
                 congruentAngles X B I I B Y -> congruent I H1 I H2).
    {
    intros X Y HX HY HXY.
    assert (HIB : I <> B) by (intro; subst; Col).
    destruct (l11_50_2 I B H1 I B H2) as [HCong _];
    [intro; apply HNCol1; ColR|apply l11_16; auto| |Cong|assumption].
    apply conga_comm, conga_right_comm, (l11_10 X B I I B Y); Out.
    }
  destruct (out_dec B H1 A) as [HOut|HNOut].
  + apply HW with A C; [assumption| |assumption].
    apply (bisector_foot_out_out A B C I H1 H2); Col.
  + destruct (symmetric_point_construction A B) as [A' [HBet1 HCong1]].
    destruct (symmetric_point_construction C B) as [C' [HBet2 HCong2]].
    assert (HBA' : B <> A') by (intro; treat_equalities; auto).
    assert (HBC' : B <> C') by (intro; treat_equalities; auto).
    assert (HConga' : congruentAngles A' B I I B C')
      by (apply conga_right_comm, (l11_13 A B I C B I A' C'); CongA).
    assert (HBet : betweenNonStrict H1 B A) by (apply not_out_bet; Col).
    assert (HOut : onRay B H1 A').
      {
      apply l6_3_2; repeat split; auto.
      exists A; repeat split; [auto|assumption|Between].
      }
    apply HW with A' C'; [assumption| |assumption].
    apply (bisector_foot_out_out A' B C' I H1 H2);
    [intro; apply HNCol; ColR|CopR|ColR|assumption| | |assumption].
    * apply perp_col2 with A B; Col.
    * apply perp_col2 with B C; Col.
Qed.

(** The points which are at equal distance of the two side of an angle are on
    the bisector. *)

Lemma perp_equality_bisector : forall A B C I H1 H2,
  ~ collinear A B C -> insideAngle I A B C ->
  collinear B H1 A -> collinear B H2 C ->
  perpendicular A B I H1 -> perpendicular B C I H2 -> congruent I H1 I H2 ->
  congruentAngles A B I I B C.
Proof.
intros A B C I H1 H2 HNCol HIn HCol1 HCol2 HPerp1 HPerp2 HCong.
destruct (perp_distinct A B I H1 HPerp1) as [HAB HIH1].
destruct (perp_distinct B C I H2 HPerp2) as [HBC HIH2].
assert (HIB : I <> B) by (destruct HIn as [_ [_ [HIB _]]]; assumption).
destruct (not_col_efoot_not_equality A B C I H1 H2) as [HH1B HH2B];
[assumption|Cop|Col|Col|assumption..|].
assert (HPer1 : rightAngle B H1 I)
  by (apply perp_per_1, perp_col2 with A B; Col; Perp).
assert (HPer2 : rightAngle B H2 I)
  by (apply perp_per_1, perp_col2 with B C; Col; Perp).
destruct (l11_52 B H1 I B H2 I) as [_ [HConga _]]; Cong;
[apply l11_16; auto|apply lt__le, (l11_46 B H1 I); auto|].
apply conga_right_comm.
destruct (out_dec B A H1) as [HOut|HNOut].
- assert (HOut' : onRay B H2 C)
    by (apply (equality_foot_out_out A B C I H1 H2); Col; Out).
  apply (l11_10 H1 B I H2 B I); Out.
- assert (HNOut' : ~ onRay B C H2).
    {
    intro HOut; apply HNOut, l6_6.
    apply (equality_foot_out_out C B A I H2 H1); Col; Perp; Cong.
    - apply l11_24, HIn.
    - apply l6_6, HOut.
    }
  apply (l11_13 H1 B I H2 B I A C); [assumption| |auto| |auto];
  apply not_out_bet; Col; intro; [apply HNOut|apply HNOut']; Out.
Qed.

End Bisector_2.