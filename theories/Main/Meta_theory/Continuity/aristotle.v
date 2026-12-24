Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.saccheri.

Section Aristotle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma aristotle__greenberg : aristotle_s_axiom -> greenberg_s_axiom.
Proof.
intros aristotle P Q R A B C HNCol HAcute HQR HPer.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (eq_dec_points P Q) as [|HPQ].
- subst Q; exists R; split; [|apply out_trivial; auto].
  split; [apply lea121345; auto|].
  intro HConga; apply HNCol, col_permutation_4, out_col, (eq_conga_out P R).
  assumption.
- destruct (aristotle P Q A B C HNCol HAcute)
    as [X [Y [HOut1 [HOut2 [HPerX [HLe HNCong]]]]]].
  destruct (out_distinct B A X HOut1) as [_ HBX].
  destruct (out_distinct B C Y HOut2) as [_ HBY].
  assert (HXY : X <> Y)
    by (intro; subst Y; apply HPQ, (le_zero P Q X); assumption).
  destruct (l6_11_existence Q X Y P) as [T [HT1 HT2]]; [auto|assumption|].
  destruct (l6_11_existence Q X B R) as [S [HS1 HS2]]; [auto|auto|].
  destruct (out_distinct Q T P HT1) as [HQT _].
  destruct (out_distinct Q S R HS1) as [HQS _].
  exists S; split; [|assumption].
  assert (HPer1 : rightAngle S Q P)
    by (apply (l8_3 R); [Perp|auto|apply out_col in HS1; Col]).
  assert (HPer2 : rightAngle T Q S)
    by (apply (l8_3 P); [Perp|auto|apply out_col in HT1; Col]).
  assert (HPS : P <> S) by (intro; subst S; apply HPQ, l8_8, HPer1).
  assert (HTS : T <> S) by (intro; subst S; apply HQT, l8_8, HPer2).
  apply conga_preserves_lta with P S Q T S Q; [apply conga_refl; auto| |split].
  + apply conga_trans with X B Y; [|apply out2__conga; assumption].
    destruct (l11_49 T Q S Y X B) as [_ [_ HConga]]; Cong;
    [apply l11_16; Perp|CongA].
  + apply lea_comm, (l11_29_b Q S P Q S T).
    exists T; split; [|CongA].
    repeat split; auto.
    exists P; split; [|right; apply out_trivial; auto].
    apply l6_13_1; [apply l6_6, HT1|].
    apply (le_transitivity Q P X Y); [apply le_left_comm, HLe|Le].
  + intro HConga.
    destruct (l11_50_1 Q S P Q S T) as [HCong _]; [| |CongA|Cong|].
    * intro HCol.
      destruct (l8_9 S Q P) as [|]; [assumption|Col|subst; auto|subst; auto].
    * apply l11_16; Perp.
    * apply HNCong, (cong_transitivity P Q T Q); Cong.
Qed.

(** This proof is inspired by The elementary Archimedean axiom in absolute
    geometry, by Victor Pambuccian *)

(* Unused in GeoCoq. *)
Lemma greenberg__aristotle : greenberg_s_axiom -> aristotle_s_axiom.
Proof.
intros HG P Q A B C HNC HAcute.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (l10_15 A B B C) as [D' [HPerp1 HOS1]]; Col.
destruct (perp_distinct A B D' B HPerp1) as [_ HD'B].
assert (HNColD' : ~ collinear A B D')
  by (intro; apply (perp_not_col B A D'); [Perp|Col]).
destruct (eq_dec_points P Q) as [|HPQ]; [treat_equalities|].
- destruct (l8_18_existence A B C) as [X [HCol HPerp]]; Col.
  assert (HOut : onRay B X A)
    by (apply acute_col_perp__out with C; [apply acute_sym|Col|Perp];
        assumption).
  destruct (out_distinct B X A HOut) as [HBX _].
  destruct (perp_distinct A B C X HPerp) as [_ HCX].
  exists X, C; split; [apply l6_6, HOut|].
  split; [apply out_trivial; auto|].
  split; [|apply lt1123; auto].
  apply perp_per_1, perp_col2 with A B; Col.
- destruct (segment_construction_3 B D' P Q) as [P' [HOut1 HCong1]];
  [auto|assumption|].
  destruct (out_distinct B D' P' HOut1) as [_ HBP'].
  assert (HColP' := out_col B D' P' HOut1).
  destruct (HG P' B A A B C) as [C' [HLtA HOut2]];
  [assumption|assumption|auto| |].
    {
    apply perp_per_2, perp_col2 with D' B; [Perp|auto|Col|Col].
    }
  destruct (out_distinct B C' A HOut2) as [HBC' _].
  assert (HCol2 := out_col B C' A HOut2).
  destruct (l10_15 B C' C' C) as [D'' [HPerp2 HOS2]];
  [Col|intro; apply HNC; ColR|].
  destruct (perp_distinct B C' D'' C' HPerp2) as [_ HD''C'].
  assert (HNColD'' : ~ collinear B C' D'')
    by (intro; apply (perp_not_col C' B D''); [Perp|Col]).
  destruct (segment_construction_3 C' D'' P Q) as [P'' [HOut3 HCong2]];
  [auto|assumption|].
  destruct (out_distinct C' D'' P'' HOut3) as [_ HC'P''].
  assert (HColP'' := out_col C' D'' P'' HOut3).
  assert (HBP'' : B <> P'') by (intro; subst P''; apply HNColD''; Col).
  destruct (segment_construction_3 B C B P'') as [Z [HOut4 HCong3]];
  [assumption..|].
  destruct (out_distinct B C Z HOut4) as [_ HBZ].
  assert (HCol4 := out_col B C Z HOut4).
  destruct (l8_18_existence A B Z) as [Z' [HCol HPerp3]];
  [intro; apply HNC; ColR|].
  assert (HOut5 : onRay B Z' A).
    {
    apply acute_col_perp__out with Z; [|Col|Perp].
    apply acute_sym, acute_out2__acute with A C;
    [apply out_trivial; auto|apply l6_6, HOut4|assumption].
    }
  destruct (out_distinct B Z' A HOut5) as [HBZ' _].
  assert (HPer1 : rightAngle B Z' Z)
    by (apply perp_per_1, perp_col2 with A B; Col; Perp).
  assert (HPer2 : rightAngle B C' P'').
    {
    apply perp_per_1, perp_col2_bis with C' D''; [|Col|Col|auto].
    apply perp_col2 with B C'; [Perp|auto|Col|Col].
    }
  exists Z', Z; split; [apply l6_6, HOut5|split; [assumption|split]].
  + assumption.
  + apply cong2_lt__lt with C' P'' Z' Z; [|assumption|Cong].
    apply cong_lt_per2__lt_1 with B B; [assumption|assumption| |assumption].
    assert (HPer3 : rightAngle P' B C').
      {
      assert (HPer0 : rightAngle D' B A) by (apply perp_per_1; Perp).
      apply l8_2, per_col with D'; [auto| |Col].
      apply l8_2, per_col with A; [auto|assumption|Col].
      }
    assert (HP'C' : P' <> C') by (intro; subst P'; apply HNColD'; ColR).
    assert (HCongA : congruentAngles B C' P' A B P'').
      {
      destruct (l11_49 P' B C' P'' C' B) as [_ HImp];
      [apply l11_16; auto; Perp|CongR|Cong|].
      destruct HImp as [_ HCongA]; [assumption|].
      apply l11_10 with B P' C' P'';
      [assumption|apply out_trivial; auto|apply out_trivial; auto
      |apply l6_6, HOut2|apply out_trivial; auto].
      }
    assert (HNCol' : ~ collinear B C' P'') by (intro; apply HNColD''; ColR).
    assert (HT : insideAngle P'' Z' B Z).
      {
      apply l11_25 with P'' A C;
      [|assumption|apply l6_6, HOut4|apply out_trivial; auto].
      apply lea_in_angle.
      - apply l11_30 with P' C' B A B C; [apply lta__lea, HLtA| |CongA].
        apply conga_left_comm, HCongA.
      - apply col2_os__os with B C'; [auto|Col|Col|].
        apply one_side_transitivity with D''; [assumption|].
        apply out_one_side_1 with C'; [|Col|assumption].
        intro; apply HNColD''; Col.
      }
    destruct HT as [_ [_ [_ [T [HBet1 [HTB|HOut6]]]]]];
    [subst T; exfalso; apply HNC; apply bet_col in HBet1; ColR|].
    assert (HTZ : T <> Z).
      {
      intro; subst T.
      assert (HZP : Z = P'')
        by (apply (l6_11_uniqueness B B Z P'' Z P''); Cong;
            apply out_trivial; auto).
      subst P''; destruct HLtA as [_ HNConga]; apply HNConga.
      apply conga_trans with A B Z; [apply conga_left_comm, HCongA|].
      apply out2__conga; [apply out_trivial; auto|assumption].
      }
    assert (HLt : lessThan B T B P'').
      {
      apply (cong2_lt__lt B T B Z); Cong.
      destruct (eq_dec_points T Z') as [|HTZ']; [subst T|].
      - destruct (l11_46 B Z' Z) as [HLt _];
        [auto|intro; subst; Col|left; assumption|].
        apply lt_left_comm, HLt.
      - assert (HZ'Z : Z' <> Z) by (intro; subst; apply HNC; ColR).
        destruct (l11_53 Z T Z' B) as [_ HLt];
        [apply per_col with Z; [auto|assumption|apply bet_col in HBet1; Col]
        |auto|auto|auto|Between|].
        apply lt_comm, HLt.
      }
    assert (HBet2 : betweenNonStrict B T P'')
      by (apply l6_13_1; [assumption|Le]).
    assert (HTZ' : T <> Z')
      by (intro; subst T; apply HNCol'; apply bet_col in HBet2; ColR).
    assert (HTP'' : T <> P'')
      by (intro; subst T; destruct HLt as [_ HNCong]; apply HNCong; Cong).
    assert (HPerp4 : perpendicular Z' T A B)
      by (apply perp_col2 with Z Z';
          [Perp|auto|Col|apply bet_col in HBet1; Col]).
    assert (HPerp5 : perpendicular C' P'' A B).
      {
      assert (HPerp : perpendicular D'' C' A B)
        by (apply perp_sym, perp_col2 with B C'; [Perp|auto|Col|Col]).
      apply perp_col2 with D'' C'; [assumption|auto|Col|Col].
      }
    assert (HPar : parallel Z' T C' P'').
      {
      assert (HColC' : collinear A B C') by Col.
      assert (HColT : collinear B T P'') by (apply bet_col; assumption).
      apply l12_9 with A B; [..|assumption|assumption].
      1-2: apply col__coplanar; Col.
      1-2: Cop.
      }
    assert (HNCol3 : ~ collinear C' P'' T)
      by (intro; apply HNCol'; apply bet_col in HBet2; ColR).
    assert (HOS : sameSide C' P'' Z' B).
      {
      apply one_side_transitivity with T.
      - apply l12_6, par_not_col_strict with T; [Par|Col|assumption].
      - apply out_one_side_1 with P''; [assumption|Col|].
        apply bet_out; [auto|Between].
      }
    assert (HOut7 : onRay B Z' C')
      by (apply l6_7 with A; [assumption|apply l6_6, HOut2]).
    destruct HOut7 as [_ [_ [HBet3|HBet3]]].
    * apply bet__lt1213; [|assumption].
      intro; subst Z'; apply one_side_not_col123 in HOS; Col.
    * exfalso; apply (l9_9_bis C' P'' Z' B HOS).
      destruct (eq_dec_points Z' C') as [|HZ'C'];
      [subst; apply one_side_not_col123 in HOS; exfalso; Col|].
      assert (HN1 := one_side_not_col123 C' P'' Z' B HOS).
      assert (HN2 := one_side_not_col124 C' P'' Z' B HOS).
      split; [Col|split; [Col|exists C'; split; [Col|Between]]].
Qed.

(** This proof is inspired by Several topics from geometry, by Franz Rothe *)

Lemma aristotle__obtuse_case_elimination :
  aristotle_s_axiom ->
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
intros aristotle Hoah.
destruct ex_lambert as [Q' [C' [P [Q HLam]]]].
assert (HObtuse : obtuse C' P Q) by (apply <- (lam_obtuse__oah Q'); trivial).
assert (HPar : parallelNonReflexive Q' Q C' P) by (apply lam__pars1423, HLam).
assert (Hdup := HLam);
destruct Hdup as [HQ'C' [HC'P [HPQ [HQ'Q [HPer1 [HPer2 [HPer3 HCop]]]]]]].
destruct (l10_15 P Q P C') as [A' [HPerp HOS]];
[Col|apply not_col_permutation_1, par_strict_not_col_1 with Q'; Par|].
destruct (perp_distinct P Q A' P HPerp) as [_ HA'P].
assert (HLtA : lessThanAngles Q P A' C' P Q) by (apply obtuse_per__lta; Perp).
destruct HLtA as [HLeA HNCongA].
assert (HInAngle : insideAngle A' Q P C')
  by (apply lea_in_angle; Side; apply lea_right_comm; trivial).
destruct (segment_construction C' P C' P) as [C [HC1 HC2]].
destruct (segment_construction A' P A' P) as [A [HA1 HA2]].
assert (HPC : P <> C) by (intro; treat_equalities; auto).
assert (HPA : P <> A) by (intro; treat_equalities; auto).
assert (HInAngle1 : insideAngle C A P Q).
  {
  apply in_angle_reverse with A'; auto.
  apply l11_24, in_angle_reverse with C'; auto.
  apply l11_24; trivial.
  }
assert (HNCol : ~ collinear P C' A').
  {
  intro HCol.
  apply HNCongA, conga_right_comm, out2__conga; [apply out_trivial; auto|].
  apply col_one_side_out with Q; trivial.
  }
assert (HNCol1 : ~ collinear P C A) by (intro; apply HNCol; ColR).
assert (HNCol2 : ~ collinear P Q C)
  by (intro; apply (par_strict_not_col_2 Q' Q C' P); ColR).
assert (HPer : rightAngle A P Q) by (apply l8_2, per_col with A'; Perp; Col).
assert (HOS1 : sameSide A P C Q)
  by (apply in_angle_one_side; Col; apply per_not_col; auto).
destruct (aristotle P Q A P C) as [X [Y [HOutX [HOutY [HPerXY HLt]]]]]; Col.
  {
  exists A, P, Q; split; [Perp|split; [apply inangle__lea; trivial|]].
  intro HCongA.
  assert (HOut : onRay P C Q) by (apply (conga_os__out A); assumption).
  apply HNCol2; Col.
  }
apply (not_and_lt P Q X Y); split; [trivial|].
destruct (l8_18_existence P Q Y) as [Z [HZ1 HZ2]];
[intro; apply HNCol2; apply out_col in HOutY; ColR|].
destruct (out_distinct P A X HOutX) as [_ HPX].
destruct (out_distinct P C Y HOutY) as [_ HPY].
apply lt_transitivity with P Z.
- assert (HPZ : P <> Z).
    {
    intro; subst Z.
    assert (HPer' : rightAngle Q P C)
      by (apply per_col with Y; [auto|Perp|apply out_col in HOutY; Col]).
    apply HNCol1, cop_perp2__col with P Q; Perp; Cop.
    }
  assert (HLam' : lambert P X Y Z).
    {
    destruct (perp_distinct P Q Y Z HZ2) as [_ HYZ].
    repeat split; auto.
    - intro; subst Y; apply HNCol1; apply out_col in HOutY;
      apply out_col in HOutX; ColR.
    - apply per_col with Q; [auto| |Col].
      apply l8_2, per_col with A; [auto|Perp|apply out_col in HOutX; Col].
    - apply perp_per_1, perp_left_comm, perp_col with Q; auto.
    - assert (HIn : insideAngle Y X P Q)
        by (apply l11_25 with C A Q; try (apply l6_6); trivial;
            apply out_trivial; auto).
      apply coplanar_perm_12, col_cop__cop with Q; Col; Cop.
    }
  apply lam_obtuse__lt; trivial.
  apply <- (lam_obtuse__oah P); trivial.
- assert (HCol1 := out_col P C Y HOutY).
  assert (HOut : onRay Q P Z).
    {
    apply col_one_side_out with Q'; Col.
    apply one_side_transitivity with Y.
    - apply l12_6, par_strict_col_par_strict with C'; Par; ColR.
    - apply l12_6, par_not_col_strict with Y; Col.
      + apply l12_9 with P Q; Perp; [Cop..| |Cop].
        apply coplanar_perm_12, col_cop__cop with C; Col.
        apply col_cop__cop with C'; Col; Cop.
      + apply not_col_permutation_1, par_not_col with P C'; Par; ColR.
    }
  destruct (out_distinct Q P Z HOut) as [_ HZQ].
  apply bet__lt1213; [auto|].
  apply out2__bet; trivial.
  apply col_one_side_out with A; Col.
  apply one_side_transitivity with Y.
  + apply l12_6, par_not_col_strict with Y; Col.
    * apply l12_9 with P Q; Perp; [Cop..|].
      apply coplanar_perm_12, col_cop__cop with C; Col; Cop.
    * intro; apply HNCol1; ColR.
  + apply one_side_symmetry, out_out_one_side with C; Side.
Qed.

Lemma aristotle__acute_or_right :
  aristotle_s_axiom ->
  hypothesis_of_acute_saccheri_quadrilaterals \/
  hypothesis_of_right_saccheri_quadrilaterals.
Proof.
intros aristotle.
destruct saccheri_s_three_hypotheses as [HA|[HR|HO]];
[left; assumption|right; assumption|].
exfalso; apply (aristotle__obtuse_case_elimination aristotle), HO.
Qed.

End Aristotle.