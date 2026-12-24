Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.
Require Import GeoCoq.Main.Annexes.parallel.

Section original_spp_inverse_projection_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma original_spp__inverse_projection_postulate :
  alternative_strong_parallel_postulate -> inverse_projection_postulate.
Proof.
intros ospp A B C P Q HAcute HOut HPQ HPer HCop.
assert_diffs; assert_cols.
destruct (col_dec A B C) as [HCol|HNCol1].
- exists P; split; Col.
  apply (l6_7 _ _ A); auto.
  apply not_bet_out; Col.
  intro HBet.
  destruct HAcute as [x [y [z [HPer2 HLta]]]].
  assert_diffs.
  apply (not_and_lta A B C x y z).
  split; auto.
  split; [apply l11_31_2; Between|intro; destruct HLta; CongA].
- assert (HNCol2 : ~ collinear B P Q) by (apply per_not_col; auto).
  destruct (cop_not_par_same_side A B Q P P C) as [Q0 [HColQ0 HOS]];
  Col; Cop; [intro; apply HNCol2; ColR|].
  assert (HNCol3 : ~ collinear A B Q0)
    by (apply (one_side_not_col123 _ _ _ C); Side).
  assert (HPQ0 : P <> Q0) by (intro; subst; Col).
  destruct (ex_suma C B P B P Q0) as [D [E [F HSuma]]]; auto.
  destruct (ospp C B P Q0 D E F) as [Y [HY1 HY2]]; auto;
  [apply (col_one_side _ A); Side| |].
  + intro HBet.
    assert (HLta : lessThanAngles A B C C B P).
      {
      apply acute_per__lta; auto.
      apply (bet_per_suma__per123 _ _ _ B P Q0 D E F); auto.
      apply l8_2, (l8_3 Q); Perp; Col.
      }
    destruct HLta as [HLea HNConga].
    apply HNConga, conga_right_comm.
    apply l6_6 in HOut.
    apply out2__conga; try (apply out_trivial); auto.
  + exists Y; split; [|ColR].
    destruct (l10_15 A B B C) as [B0 [HPerp0 HOS0]]; Col.
    assert (HNCol4 : ~ collinear A B B0)
      by (apply (one_side_not_col123 _ _ _ C); Side).
    assert (HNCol5 : ~ collinear B C P) by (intro; apply HNCol1; ColR).
    assert_diffs.
    assert (HPY : P <> Y) by (intro; subst; auto).
    apply (col_one_side_out _ B0); auto.
    apply (one_side_transitivity _ _ _ P).
    apply (one_side_transitivity _ _ _ A).
    * apply invert_one_side, in_angle_one_side; Col;
      [intro; destruct (l8_16_1 B0 B A C B); Col; Perp;
       assert (HLta : lessThanAngles A B C A B C)
         by (apply acute_per__lta; auto);
       destruct HLta; CongA|].
      apply l11_24, lea_in_angle; Side.
      apply lta__lea, acute_per__lta; auto.
      apply perp_per_1; Perp.
    * apply out_one_side; Col.
    * apply l12_6.
      assert (HPar : parallel B B0 P Y).
        {
        apply (l12_9 _ _ _ _ A B); Perp; Cop.
        - apply coplanar_trans_1 with C; Col; Cop.
        - apply perp_right_comm, (perp_col1 _ _ _ P); Col.
          apply perp_sym, (perp_col1 _ _ _ Q); Perp; ColR.
        }
      destruct HPar as [HPar|HPar]; auto.
      exfalso; spliter; apply HNCol2; ColR.
Qed.

End original_spp_inverse_projection_postulate.
