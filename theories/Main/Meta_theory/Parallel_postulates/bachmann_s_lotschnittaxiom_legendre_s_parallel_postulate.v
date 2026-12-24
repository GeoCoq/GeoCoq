Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.bachmann_s_lotschnittaxiom_variant.
Require Import GeoCoq.Main.Annexes.suma.
Require Import GeoCoq.Main.Annexes.perp_bisect.
Require Import GeoCoq.Main.Tarski_dev.Ch13_1_projections.

Section bachmann_s_lotschnittaxiom_legendre_s_parallel_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Half of a right angle is an acute angle ABC such that every perpendicular
    to BA at a point of the ray BA meets the ray BC. *)

Lemma bachmann_s_lotschnittaxiom__acute_angle : bachmann_s_lotschnittaxiom ->
  exists A B C, ~ collinear A B C /\ acute A B C /\ forall P Q,
    onRay B A P -> P <> Q -> rightAngle B P Q -> Coplanar A B C Q ->
    exists Y, onRay B C Y /\ collinear P Q Y.
Proof.
rewrite bachmann_s_lotschnittaxiom_aux; intro bla.
destruct lower_dim_ex as [A [B [X HNC0]]].
assert (HAB : A <> B) by (intro; subst; apply HNC0; left; Between).
destruct (exists_cong_per A B A B) as [C [HPer HCong]].
assert (HBC : B <> C)
  by (intro; subst C; apply HAB, (cong_reverse_identity B); Cong).
assert (HNC : ~ collinear A B C) by (apply per_not_col; auto).
assert (HPerp1 : perpendicular B A C B) by (apply per_perp in HPer; Perp).
clear X HNC0.
destruct (midpoint_existence A C) as [D HD].
assert (HDB : D <> B) by (intro; subst; apply HNC; Col).
assert (HNC1 : ~ collinear A B D) by (assert_diffs; intro; apply HNC; ColR).
assert (HNC2 : ~ collinear B C D) by (assert_diffs; intro; apply HNC; ColR).
exists A, B, D; split; [assumption|split].
- exists A, B, C; split; [assumption|apply inangle__lta; [Col|]].
  repeat split; auto.
  exists D; split; [Between|right; Out].
- intros P Q HOut1 HPQ HPerPQ HCop1.
  assert (HBP : B <> P) by (destruct HOut1 as [_ [HPB _]]; auto).
  destruct (l6_11_existence B B P C) as [P' [HOut2 HCong2]]; [auto..|].
  assert (HBP' : B <> P') by (destruct HOut2 as [HP'B _]; auto).
  destruct (ex_perp_cop B C P' A) as [Q' [HPerp2 HCop2]]; [auto|].
  assert (HPerp3 : perpendicular B A Q P).
    {
    apply l8_16_2 with B; Col; Perp.
    apply per_not_col in HPerPQ; auto.
    intro; apply HPerPQ; ColR.
    }
  assert (HCop3 : Coplanar B Q A C)
    by (assert_diffs; apply col2_cop__cop with A D; Col; Cop).
  destruct (bla B A B C P Q P' Q' B P P') as [I [HCol1 HCol2]];
    Col; Perp; [CopR..|].
  assert (HPar1 : parallel B A P' Q') by (apply l12_9 with B C; Perp; Cop).
  assert (HPar2 : parallel B C P Q) by (apply l12_9 with B A; Perp; Cop).
  assert (HOS : sameSide B C P I).
    {
    apply l12_6, par_strict_col_par_strict with Q; Col.
    - intro; treat_equalities; apply (perp_not_col _ _ _ HPerp1).
      destruct (not_strict_par A B P' Q' P) as [HCol3 HCol4];
        [Par|ColR..].
    - apply par_not_col_strict with P; [Par|Col|].
      intro; apply HNC; ColR.
    }
  assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
  exists I; split; [apply l6_4_2; split|Col].
  + destruct (eq_dec_points D I) as [|HDI]; [subst; Col|].
    assert (HCop4 : Coplanar A B C I)
      by (apply col_cop2__cop with P Q; Cop).
    apply cop_perp2__col with A C;
      [Cop|apply perp_bisect_perp, perp_bisect_sym_1, cong_mid_perp_bisect;
           auto; Cong..].
    assert (HPerp4 : perpendicular P I B P).
      {
      apply perp_col0 with A B; [apply perp_col0 with P Q|..]; Col; Perp.
      intro; treat_equalities; apply HNC.
      destruct (not_strict_par B A P' Q' P); ColR.
      }
    assert (HPerp5 : perpendicular P' I B P').
      {
      apply perp_col0 with B C; [apply perp_col0 with P' Q'|..]; Col; Perp.
      intro; treat_equalities; apply HNC.
      destruct (not_strict_par B C P Q P'); ColR.
      }
    destruct (per_lt B P I) as [HLt _]; [auto|assert_diffs; auto|Perp|].
    destruct (l11_52 I P B I P' B) as [_ [_ HCongA2]]; Cong; Le;
      [apply l11_16; Perp; assert_diffs; auto|].
    apply cong2_conga_cong with B B; Cong.
    assert_diffs; apply l11_10 with P I P' I; Out.
  + intro HBet; apply (l9_9_bis _ _ _ _ HOS).
    apply l9_8_2 with D; [|apply one_side_transitivity with A].
    * apply one_side_symmetry, one_side_not_col123 in HOS.
      repeat split; [..|exists B; split]; Col.
    * assert_diffs; apply l9_19 with C; Col; split; Out.
    * apply l9_19 with B; Col.
Qed.

Lemma bachmann_s_lotschnittaxiom__legendre_s_parallel_postulate :
  bachmann_s_lotschnittaxiom -> legendre_s_parallel_postulate.
Proof.
intro bla.
destruct (bachmann_s_lotschnittaxiom__acute_angle bla)
  as [A [B [C [HNC [HAcute HP]]]]].
exists A, B, C; split; [assumption|split; [assumption|]].
intros T HInAngle.
destruct (col_dec A B T) as [HABT|HABT].
- assert (HNC' : ~ collinear B C T) by (intro; apply HNC; ColR).
  destruct (l8_18_existence B C T HNC') as [Y [HC HPerp]].
  assert (HOut : onRay B A T)
    by (apply col_in_angle_out with C; [|intro; apply HNC|]; Col).
  exists T, Y; split; [assumption|split; [|Between]].
  apply l6_6, acute_col_perp__out with T; Col.
  apply acute_conga__acute with A B C; [assumption|].
  apply out213_suma__conga with T B A; [|Out].
  assert_diffs; exists C; split; [CongA|split; [|split; [Cop|CongA]]].
  apply col123__nos; Col.
- destruct (l8_18_existence A B T) as [X [HC HPerp]]; [Col|].
  assert (HOut1 : onRay B A X).
    {
    apply l6_6, acute_col_perp__out with T; Col; Perp.
    apply acute_lea_acute with A B C; [assumption|].
    apply lea_left_comm, l11_29_b.
    assert_diffs; exists C; split; [assumption|CongA].
    }
  destruct (HP X T) as [Y [HOut2 HCol]];
    [assumption|assert_diffs; auto
    |assert_diffs; apply perp_per_1, perp_sym, perp_col0 with A B; Col
    |Cop|].
  exists X, Y; split; [assumption|split; [assumption|]].
  assert (HIn : insideAngle T X B Y).
    {
    apply l11_25 with T A C; [assumption|apply l6_6..|apply out_trivial];
      auto.
    intro; subst; apply HABT; Col.
    }
  assert (HCol1 : collinear B X A) by (apply out_col, l6_6, HOut1).
  assert (HCol2 : collinear B Y C) by (apply out_col, l6_6, HOut2).
  destruct HIn as [_ [_ [_ [Z [HZ1 [HZ2|HZ2]]]]]].
  + subst Z; exfalso; apply HNC; apply bet_col in HZ1; ColR.
  + assert (HZT : Z = T); [|subst; assumption].
    apply l6_21 with X Y B T; Col;
      first [apply out_col; auto|intro; apply HNC; ColR].
Qed.

End bachmann_s_lotschnittaxiom_legendre_s_parallel_postulate.