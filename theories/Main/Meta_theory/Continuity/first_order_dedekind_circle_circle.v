Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.circles.

Section Dedekind_circle_circle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** This proof is inspired by Franz Rothe's proof of Theorem 8.5 in Several
    topics from geometry *)

Lemma circle_circle_aux : (forall A B C D P Q,
  onCircle P C D -> onCircle Q C D ->
  insideCircleStrict P A B -> outsideCircleStrict Q A B ->
  sameSide A C P Q \/ (collinear P A C /\ ~ collinear Q A C) \/
  (~ collinear P A C /\ collinear Q A C) ->
  exists Z : Tpoint, onCircle Z A B /\ onCircle Z C D) ->
  circle_circle.
Proof.
intro Haux.
cut (forall A B C D P Q,
       onCircle P C D -> onCircle Q C D ->
       insideCircleStrict P A B -> outsideCircleStrict Q A B ->
       Coplanar A C P Q -> (~ collinear P A C \/ ~ collinear Q A C) ->
       exists Z : Tpoint, onCircle Z A B /\ onCircle Z C D).
- intros Haux' A B C D P Q HPOn HQOn HPIn HQOut.
  assert (HQ' : exists Q', onCircle Q' C D /\ outsideCircle Q' A B /\
                           collinear Q' A C).
    {
    destruct (segment_construction A C C D) as [Q' [HBet HCong]].
    exists Q'.
    repeat split; Col.
    apply le_transitivity with A Q; trivial.
    apply triangle_inequality with C; trivial.
    apply cong_transitivity with C D; Cong.
    }
  clear dependent Q.
  destruct HQ' as [Q [HQOn [HQOut HCol]]].
  destruct (cong_dec A P A B) as [HCong1|HNCong1];
  [exists P; split; trivial|].
  destruct (cong_dec A B A Q) as [HCong2|HNCong2]; [exists Q; Circle|].
  assert (HPInS : insideCircleStrict P A B) by (split; trivial).
  assert (HQOutS : outsideCircleStrict Q A B) by (split; trivial).
  assert (HAC : A <> C).
    {
    intro; subst C.
    apply (not_and_lt A B A P); split; trivial.
    apply (cong2_lt__lt A B A Q); Cong.
    apply cong_transitivity with A D; Cong.
    }
  assert (HCD : C <> D)
    by (intro; treat_equalities; apply (not_and_lt A C A B); split; trivial).
  destruct (col_dec P A C) as [HColP|HNColP]; [|apply Haux' with P Q; Cop].
  destruct (exists_cong_per A C C D) as [R [HR1 HR2]].
  assert_diffs.
  apply per_not_col in HR1; auto.
  destruct (circle_cases A B R) as [HOn|HNOn]; [exists R; split; trivial|].
  destruct HNOn; [apply Haux' with R Q|apply Haux' with P R]; Col; Cop.
- intros A B C D P Q HPOn HQOn HPIn HQOut HCop HDij.
  destruct (col_dec P A C) as [HCol|HNCol].
    {
    destruct HDij as [|HNColQ]; [contradiction|].
    apply Haux with P Q; auto.
    }
  destruct (col_dec Q A C) as [HColQ|HNColQ]; [apply Haux with P Q; auto|].
  destruct (cop__one_or_two_sides A C P Q) as [HTS|HOS];
  [trivial|Col|Col| |apply Haux with P Q; auto].
  destruct (l10_2_existence A C P) as [P' HP'].
  assert_diffs.
  apply Haux with P' Q; trivial.
  + apply cong_transitivity with C P; trivial.
    apply cong_commutativity, (is_image_col_cong A C); Col.
  + apply cong2_lt__lt with A P A B; Cong.
    apply cong_symmetry, cong_commutativity, (is_image_col_cong A C); Col.
  + left.
    exists P; split; Side.
    apply l10_14; auto.
    intro; subst; apply HNCol, l10_8, HP'.
Qed.

(** Given a point Z of the circle (C,D) on the ray CR and a positive length TZ
    at most WZ, there is a point X0 of (C,D) in the angle RCW, closer to Z than
    T. *)

Lemma fod__circle_circle_aux : forall C D R Z W T,
  C <> D -> onCircle Z C D -> onCircle W C D -> onRay C R Z ->
  ~ collinear C W R -> Z <> T -> lessEqual T Z W Z ->
  exists X0, onCircle X0 C D /\ insideAngle X0 R C W /\ lessThan X0 Z T Z /\
             ~ collinear C R X0.
Proof.
intros C D R Z W T HCD HZ HW HOut HNCol2 HTZ HLe.
assert (HCol : collinear C R Z) by (apply out_col; auto).
assert_diffs.
destruct (ex_per_cong C R Z W T Z) as [I [HI1 [HI2 HI3]]]; Col.
assert_diffs.
assert (HNCol3 : ~ collinear I Z C) by (apply per_not_col; auto).
destruct (onc_exists C D I) as [X0 [HX0On HX0Out]]; auto.
assert (HLt : lessThan C X0 C I).
  {
  destruct (l11_46 I Z C) as [_ HLt]; auto.
  apply (cong2_lt__lt Z C I C); [trivial|apply cong_transitivity with C D|];
  Cong.
  }
assert (HX0I : X0 <> I) by (intro; apply (nlt C I); subst; assumption).
assert (HNCol4 : ~ collinear I X0 Z)
  by (intro; apply (one_side_not_col123 C R I W); ColR).
assert (HLt1 : lessThan X0 Z I Z).
  {
  assert_diffs.
  destruct (l11_46 I X0 Z) as [_ HLt1]; auto.
  right.
  apply acute_bet__obtuse with C; auto.
  - apply l6_13_1; [apply l6_6|]; Le.
  - apply cong__acute; auto.
    apply cong_transitivity with C D; Cong.
  }
assert_diffs.
exists X0; split; [trivial|split; [|split]].
- apply l11_25 with X0 Z W; try (apply out_trivial); auto.
  apply lea_in_angle.
  + apply t18_19; auto.
    * apply cong_transitivity with C D; Cong.
    * Cong.
    * apply le3456_lt__lt with I Z; trivial.
      apply (l5_6 T Z W Z); Cong.
  + apply invert_one_side, col_one_side with R; Col.
    apply one_side_transitivity with I; Side.
    apply out_one_side; trivial.
    left; apply one_side_not_col123 with W; trivial.
- apply (cong2_lt__lt X0 Z I Z); Cong.
- intro; apply HNCol4; ColR.
Qed.

Lemma fod__circle_circle : first_order_dedekind -> circle_circle.
Proof.
intro dedekind.
apply circle_circle_aux.
intros A B C D P Q HPOn HQOn HPIn HQOut HDij.
assert (HAC : A <> C).
  {
  intro; subst C.
  apply (not_and_lt A B A P); split; [|assumption].
  apply (cong2_lt__lt A B A Q); Cong.
  apply cong_transitivity with A D; Cong.
  }
assert (HPQ : P <> Q)
  by (intro; subst; apply (not_and_lt A Q A B); split; assumption).
assert (HCD : C <> D) by (intro; treat_equalities; auto).
assert (HNTS : forall X Y, betweenNonStrict P Y Q -> betweenNonStrict P X Y ->
                 ~ oppositeSides A C X Y).
  {
  intros X Y HX HY HTS.
  absurd (oppositeSides A C P Q).
  - destruct HDij as [HOS'|[[HCol HNCol]|[HNCol HCol]]];
    [apply l9_9_bis; assumption|intro..].
    + apply (two_sides_not_col A C P Q); Col.
    + apply (two_sides_not_col A C Q P); Col; Side.
  - apply bet_ts__ts with Y; [|assumption].
    apply l9_2, bet_ts__ts with X; Side; Between.
  }
assert (HLta : lessThanAngles A C P A C Q).
  {
  apply t18_19; Cong.
  - intro; treat_equalities; auto.
  - apply cong_transitivity with C D; Cong.
  - apply lt_comm, lt_transitivity with A B; assumption.
  }
assert (HNCol1 : ~ collinear P Q C).
  {
  intro HCol.
  destruct HDij as [HOS'|[[HCol' HNCol]|[HNCol HCol']]];
  [|apply HNCol; ColR..].
  destruct HLta as [_ HNCongA].
  apply HNCongA, out2__conga; [apply out_trivial; auto|].
  apply col_one_side_out with A; Col; Side.
  }
assert (Haux : forall X Y X0 Y0, betweenNonStrict P Y Q -> X <> Y ->
                 onCircle X0 C D -> onRay C X X0 -> onCircle Y0 C D ->
                 onRay C Y Y0 -> betweenNonStrict P X Y -> lessThan A X0 A Y0).
  {
  intros X Y X0 Y0 HY HXY HX0 HOutX HY0 HOutY HX.
  destruct (out_distinct C X X0 HOutX) as [HCX HCX0].
  destruct (out_distinct C Y Y0 HOutY) as [HCY HCY0].
  assert (HCP : C <> P) by (intro; subst; apply HNCol1; Col).
  assert (HCQ : C <> Q) by (intro; subst; apply HNCol1; Col).
  apply t18_18 with C C; Cong; [apply cong_transitivity with C D; Cong|].
  apply lta_comm, (conga_preserves_lta A C X A C Y);
  [apply out2__conga; [apply out_trivial|apply l6_6]; auto..|split].
  - apply inangle__lea, l11_24, in_angle_trans with P.
    + repeat split; auto.
      exists X; split; [Between|right; apply out_trivial; auto].
    + apply in_angle_trans2 with Q.
      * repeat split; auto.
        exists Y; split; [Between|right; apply out_trivial; auto].
      * destruct HDij as [HOS'|[[HCol HNCol]|[HNCol HCol]]].
        -- apply l11_24, lea_in_angle; [Lea|Side].
        -- apply out341__inangle; auto.
           apply not_bet_out; Col.
           intro HBet; apply (lta__nlea A C P A C Q); Lea.
        -- apply in_angle_line; auto.
           apply between_symmetry, not_out_bet; Col.
           intro HOut; apply (lta__nlea A C P A C Q); [assumption|].
           apply l11_31_1; auto.
  - intro HConga.
    destruct (conga_cop__or_out_ts A C X Y) as [HOut|HTS]; [|assumption| |].
    + assert (HColX : collinear P Q X) by ColR.
      apply coplanar_pseudo_trans with P Q C; [assumption| |Cop..].
      destruct HDij as [|[[]|[]]]; Cop.
    + apply HXY, (l6_21 P Q C X); ColR.
    + apply (HNTS X Y); assumption.
  }
assert (HR : exists R, forall X Y,
        (betweenNonStrict P X Q /\
         exists X0, onCircle X0 C D /\ onRay C X X0 /\ insideCircle X0 A B) ->
        (betweenNonStrict P Y Q /\
         exists Y0, onCircle Y0 C D /\ onRay C Y Y0 /\ outsideCircle Y0 A B) ->
        betweenNonStrict X R Y).
  {
  apply dedekind; [repeat constructor..|].
  exists P.
  intros X Y [HX [X0 [HX0 [HOutX HInX]]]] [HY [Y0 [HY0 [HOutY HOutY']]]].
  destruct (l5_3 P X Y Q) as [|HBet]; [assumption..| |].
  - assumption.
  - destruct (eq_dec_points X Y) as [|HXY]; [subst; Between|exfalso].
    apply (lt__nle A Y0 A X0); [apply (Haux Y X); auto|].
    apply le_transitivity with A B; assumption.
  }
assert (HCP : C <> P) by (intro; subst; apply HNCol1; Col).
assert (HCQ : C <> Q) by (intro; subst; apply HNCol1; Col).
assert (HP : exists X0, onCircle X0 C D /\ onRay C P X0 /\ insideCircle X0 A B)
  by (exists P; repeat (split; Circle); apply out_trivial; auto).
assert (HQ : exists Y0, onCircle Y0 C D /\ onRay C Q Y0 /\
                        outsideCircle Y0 A B)
  by (exists Q; repeat (split; Circle); apply out_trivial; auto).
destruct HR as [R HR].
assert (HBet : betweenNonStrict P R Q) by (apply HR; split; Between).
assert (HRC : R <> C) by (intro; subst; apply HNCol1; Col).
destruct (onc_exists C D R) as [Z [HZ1 HZ2]]; [assumption..|].
exists Z; split; [|assumption].
assert (HAB : A <> B) by (apply (lt_diff A P), HPIn).
destruct (circle_cases A B Z) as [|[HIn|HOut]]; [assumption|exfalso..].
- assert (HQR : Q <> R).
    {
    intro; subst R.
    assert (HQZ : Q = Z) by (apply (inc_onc2_out__eq C D C); Circle).
    subst; apply outcs__ninc in HQOut; Circle.
    }
  assert (HNCol2 : ~ collinear C Q R) by (intro; apply HNCol1; ColR).
  assert (HT : exists T, onCircle T A B /\ betweenNonStrict A Z T).
    {
    destruct (eq_dec_points Z A) as [|HZA];
    [subst; exists B; split; [Circle|Between]|].
    destruct (onc_exists A B Z) as [T [HT1 HT2]]; [assumption..|].
    exists T; split; [assumption|].
    apply l6_13_1; [assumption|].
    apply (l5_6 A Z A B); Cong; Le.
    }
  destruct HT as [T [HT1 HT2]].
  assert (HTZ : T <> Z)
    by (intro; subst; apply incs__noutc in HIn; apply HIn; Circle).
  assert (HLe : lessEqual T Z Q Z).
    {
    assert (HLe : lessEqual A T A Q) by (apply (l5_6 A B A Q); Cong; Le).
    destruct (eq_dec_points A Z) as [|HAZ]; [subst; Le|].
    destruct (l5_5_1 A T A Q) as [M [HM1 HM2]]; [assumption|].
    assert (HBet' : betweenNonStrict A Z M) by eBetween.
    apply le_transitivity with M Z; [apply bet__le2313; eBetween|].
    apply le_comm, (triangle_reverse_inequality A); Cong.
    apply bet_out; auto.
    }
  destruct (fod__circle_circle_aux C D R Z Q T)
    as [X0 [HX0On [HX [HLt1 HNCol4]]]]; Circle.
  assert (HX0In : insideCircleStrict X0 A B).
    {
    destruct (le_bet Z T Z X0) as [M [HM1 HM2]];
    [apply le_comm, lt__le; auto|].
    assert (HMT : M <> T)
      by (intro; subst M; apply (nlt Z T), (cong2_lt__lt X0 Z T Z); Cong).
    apply le1234_lt__lt with A M.
    - apply triangle_inequality with Z; Cong; eBetween.
    - apply (cong2_lt__lt A M A T); Cong.
      assert (HBet' : betweenNonStrict A M T) by eBetween.
      split; [Le|intro HCong; apply HMT, (between_cong A); assumption].
    }
  destruct HX as [_ [_ [_ [X [HX1 [HX2|HX2]]]]]];
  [subst; apply HNCol2; Col|].
  assert (HXR : X = R).
    {
    apply between_equality with Q; [|assumption].
    apply HR; split; [eBetween| |Between|assumption].
    exists X0; repeat (split; Circle).
    }
  subst; apply HNCol4; ColR.
- assert (HPR : P <> R).
    {
    intro; subst R.
    assert (HPZ : P = Z) by (apply (inc_onc2_out__eq C D C); Circle).
    subst; apply incs__noutc in HPIn; Circle.
    }
  assert (HNCol2 : ~ collinear C P R) by (intro; apply HNCol1; ColR).
  destruct (onc_exists A B Z) as [T [HT1 HT2]];
  [apply (lt_diff A B), lt_right_comm, HOut|assumption|].
  assert (HT3 : betweenNonStrict A T Z)
    by (apply l6_13_1; [apply l6_6, HT2|apply (l5_6 A B A Z); Cong; Le]).
  assert (HTZ : T <> Z)
    by (intro; subst; apply outcs__ninc in HOut; apply HOut; Circle).
  assert (HLe : lessEqual T Z P Z).
    {
    destruct (le_bet A T A P) as [M [HM1 HM2]];
    [apply (l5_6 A P A B); Cong; Le|].
    assert (HBet' : betweenNonStrict A M Z) by eBetween.
    destruct (eq_dec_points M A) as [|HMA]; [treat_equalities; Le|].
    apply le_transitivity with M Z; [apply bet__le2313; eBetween|].
    apply le_comm, (triangle_reverse_inequality A); Cong.
    apply l6_6, bet_out; auto.
    }
  destruct (fod__circle_circle_aux C D R Z P T)
    as [Y0 [HY0On [HY [HLt1 HNCol4]]]]; Circle.
  apply l11_24 in HY.
  assert (HY0Out : outsideCircleStrict Y0 A B).
    {
    destruct (le_bet Z T Z Y0) as [M [HM1 HM2]];
    [apply le_comm, lt__le; auto|].
    assert (HTM : T <> M)
      by (intro; subst M; apply (nlt Z T), (cong2_lt__lt Y0 Z T Z); Cong).
    assert (HMZ : M <> Z).
      {
      intro; subst M; apply cong_reverse_identity in HM2; subst.
      apply HNCol4, out_col; auto.
      }
    apply le3456_lt__lt with A M.
    - apply (cong2_lt__lt A T A M); Cong.
      assert (HBet' : betweenNonStrict A T M) by eBetween.
      split; [Le|intro HCong; apply HTM, (between_cong A); assumption].
    - apply (triangle_reverse_inequality Z); Cong.
      apply l6_6, bet_out; eBetween.
    }
  destruct HY as [_ [_ [_ [Y [HY1 [HY2|HY2]]]]]];
  [subst; apply HNCol2; Col|].
  assert (HYR : Y = R).
    {
    apply between_equality with P; apply between_symmetry; [|assumption].
    apply HR; split; [Between|assumption|eBetween|].
    exists Y0; repeat (split; Circle).
    }
  subst; apply HNCol4; ColR.
Qed.

End Dedekind_circle_circle.