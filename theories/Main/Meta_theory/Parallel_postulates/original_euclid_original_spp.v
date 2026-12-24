Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.

Section original_euclid_original_spp.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma original_euclid__original_spp :
  euclid_s_parallel_postulate -> alternative_strong_parallel_postulate.
Proof.
intros oe A B C D P Q R HOS HSuma HNBet.
destruct (symmetric_point_construction A B) as [A' HA'].
destruct (symmetric_point_construction D C) as [D' HD'].
assert (Hdiff := HSuma); apply suma_distincts in Hdiff; spliter.
assert_diffs.
destruct (lea_total B C D C B A') as [HLea|HLea]; auto.
- destruct (oe A B C D P Q R) as [Y [HY1 HY2]]; auto.
  + apply (sams_chara _ _ _ _ _ _ A'); Between.
  + exists Y; split; Col.
- assert (HSams : sumAnglesLessThanStraightAngle D' C B C B A')
    by (apply (sams_chara _ _ _ _ _ _ D); Between).
  destruct (ex_suma A' B C B C D') as [P' [Q' [R' HSuma']]]; auto.
  assert (Hdiff' := HSuma'); apply suma_distincts in Hdiff'; spliter.
  destruct (oe A' B C D' P' Q' R') as [Y [HY1 HY2]]; SumA;
  [..|exists Y; split; ColR].
  + assert (HNCol1 : ~ collinear B C A)
      by (apply (one_side_not_col123 _ _ _ D); auto).
    assert (HNCol2 : ~ collinear B C D)
      by (apply (one_side_not_col123 _ _ _ A); Side).
    exists D; split.
    * apply l9_2, (l9_8_2 _ _ A); auto.
      apply bet__ts; Between; Col.
    * apply l9_2, invert_two_sides, bet__ts; Between; Col.
  + intro HBet; apply HNBet.
    apply (suma_suppa__bet A B C B C D); trivial.
    assert (HSuppa : supplementary A' B C B C D')
      by (apply bet_suma__suppa with P' Q' R'; assumption).
    apply (conga2_suppa__suppa B C D' A' B C).
    * apply (suppa2__conga456 A' B C); trivial;
      apply suppa_right_comm, bet__suppa; Between.
    * apply suppa2__conga123 with B C D'; trivial;
      apply suppa_left_comm, bet__suppa; Between.
    * apply suppa_sym; assumption.
Qed.

End original_euclid_original_spp.
