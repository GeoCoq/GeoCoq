Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Axioms.parallel_postulates.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.proclus_SPP.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.SPP_tarski.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.tarski_playfair.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.playfair_alternate_interior_angles.
Require Import GeoCoq.Main.Annexes.parallel.

Section proclus_aristotle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma proclus__aristotle : proclus_postulate -> aristotle_s_axiom.
Proof.
intros proclus P Q A B C HNCol HAcute.
destruct (l10_15 B A B C) as [D0 [HPerp0 HOS0]]; [Col|Col|].
destruct (segment_construction B D0 P Q) as [D [HBet HCong]].
assert (HNCol1 : ~ collinear B A D0) by (apply perp_not_col; auto).
assert (HBD0 : B <> D0) by (intro; subst; apply HNCol1; Col).
assert (HBA : B <> A) by (intro; subst; apply HNCol1; Col).
assert (HBC : B <> C) by (intro; subst; apply HNCol; Col).
assert (HDB : D <> B) by (intro; treat_equalities; auto).
assert (HNCol2 : ~ collinear D B A) by (intro; apply HNCol1; ColR).
destruct (l10_15 D B D A) as [Y0 [HPerp HOS]]; [Col|Col|].
assert (HPerp1 : perpendicular B A B D)
  by (apply (perp_col1 _ _ _ D0); Perp; Col).
assert (HPar : parallel B A Y0 D) by (apply (l12_9 _ _ _ _ D B); Perp; Cop).
destruct (proclus B A Y0 D B C) as [Y [HCol1 HCol2]];
[assumption|Col|Col|CopR|].
apply (par_not_col_strict _ _ _ _ D) in HPar; [|Col|Col].
assert (HNCol3 : ~ collinear Y B A) by (apply (par_not_col Y0 D); Col; Par).
destruct (l8_18_existence A B Y) as [X [HCol3 HPerp2]]; [Col|].
exists X, Y.
assert (HOS1 : sameSide B A C D)
  by (apply (one_side_transitivity _ _ _ D0); [assumption|];
      apply out_one_side; [Col|Out]).
assert (HLta : lessThanAngles A B C A B D)
  by (apply acute_per__lta; auto; apply perp_per_2; auto).
assert (HNCol4 : ~ collinear B C D).
  {
  intro HCol4.
  destruct (bet_dec C B D) as [HBet'|HNBet].
  - apply (l9_9 B A C D); [|assumption].
    repeat split; [Col|Col|exists B; split; Col].
  - destruct HLta as [_ HNCongA]; apply HNCongA.
    apply out2__conga; [apply out_trivial|apply l6_6, not_bet_out]; Col.
  }
assert (HYD : Y <> D) by (intro; subst Y; Col).
assert (HPars : parallelNonReflexive B D X Y).
  {
  apply (par_not_col_strict _ _ _ _ Y); [|Col|intro; apply HNCol4; ColR].
  apply (l12_9 _ _ _ _ B A); Perp; Cop.
  apply coplanar_perm_12, col_cop__cop with C; Col; Cop.
  }
assert (HIn : insideAngle C A B D) by (apply lea_in_angle; [Lea|Side]).
assert (HOut1 : onRay B C Y).
  {
  apply (col_one_side_out _ A); [Col|].
  apply (one_side_transitivity _ _ _ D); [assumption|].
  apply l12_6, (par_strict_col_par_strict _ _ _ Y0); Par; Col.
  }
assert (HOut2 : onRay B A X).
  {
  apply (col_one_side_out _ D); [Col|].
  apply one_side_symmetry, (one_side_transitivity _ _ _ Y);
  [apply l12_6, HPars|].
  apply (one_side_transitivity _ _ _ C); [apply out_one_side; [Col|Out]|].
  apply invert_one_side, in_angle_one_side; [..|apply l11_24]; Col.
  }
assert (HNCol5 : ~ collinear B D X)
  by (apply (par_strict_not_col_1 _ _ _ Y); assumption).
assert (HBX : B <> X) by (intro; subst; apply HNCol5; Col).
assert (HBY : B <> Y) by (intro; subst; apply HNCol3; Col).
assert (HXY : X <> Y) by (intro; subst; apply HNCol3; Col).
assert (HPer : rightAngle B X Y)
  by (apply perp_per_1, perp_left_comm, (perp_col _ A); Col; Perp).
assert (HCong' : congruent B D X Y).
  {
  assert (aia : alternate_interior_angles_postulate).
    {
    apply playfair__alternate_interior, tarski_s_euclid_implies_playfair,
          strong_parallel_postulate_implies_tarski_s_euclid,
          (proclus_s_postulate_implies_strong_parallel_postulate proclus).
    }
  destruct (l11_50_2 B Y D Y B X) as [HCong1 _]; [| | |Cong|Cong].
  - apply not_col_permutation_5, (par_strict_not_col_4 _ _ X); assumption.
  - apply l11_16; Perp; apply perp_per_2, (perp_col _ Y0); Col; Perp.
  - apply conga_comm, aia.
    + apply l9_2, (l9_8_2 _ _ A).
      * apply (col_preserves_two_sides C B); Col.
        apply in_angle_two_sides; Col.
      * apply invert_one_side, out_one_side; Col.
    + apply par_left_comm, (par_col_par _ _ _ A); Col.
      apply (par_col_par_2 _ Y0); Col; apply par_strict_par; Par.
  }
split; [assumption|split; [assumption|split; [assumption|split]]].
- apply (l5_6 P Q B D); Cong.
  apply le_right_comm; exists D0; split; [Between|Cong].
- intro HCong2.
  absurd (D0 = B); [auto|].
  apply (between_cong D B D0); [Between|].
  apply (cong_transitivity _ _ P Q); [Cong|].
  apply (cong_transitivity _ _ X Y); Cong.
Qed.

End proclus_aristotle.
