Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.

Section euclid_5_original_euclid.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma euclid_5__original_euclid : euclid_5 -> euclid_s_parallel_postulate.
Proof.
intros eucl A B C D P Q R HOS HIsi HSuma HNBet.
destruct (midpoint_existence B C) as [M HM].
destruct (symmetric_point_construction D C) as [D' HD'].
destruct (symmetric_point_construction D' M) as [E HE].
assert (Hdiff := HSuma); apply suma_distincts in Hdiff; spliter.
assert_diffs.
assert (HNCol1 : ~ collinear B C A)
  by (apply (one_side_not_col123 _ _ _ D); auto).
assert (HNCol2 : ~ collinear B C D)
  by (apply (one_side_not_col123 _ _ _ A); Side).
assert (HNCol3 : ~ collinear M C D) by (intro; apply HNCol2; ColR).
assert (HNCol4 : ~ collinear M C D') by (intro; apply HNCol3; ColR).
assert_diffs.
assert (HNCol5 : ~ collinear D' C B) by (intro; apply HNCol4; ColR).
assert (HNCol6 : ~ collinear M C E) by (intro; apply HNCol4; ColR).
destruct (l11_49 C M D' B M E) as [HCong HSAS]; Cong;
[apply l11_14; Between|].
destruct HSAS as [HConga1 HConga2]; auto.
assert_diffs.
assert (HTS : oppositeSides C B D D') by (apply bet__ts; Between; Col).
assert (HA' : insideAngle A C B E).
  {
  apply lea_in_angle; auto.
  - apply (l11_30 A B C B C D');
    [apply (sams_chara D); Between; SumA|apply conga_pseudo_refl; auto
    |apply (l11_10 M C D' M B E); Out].
  - exists D'; split.
    + repeat split; auto;
      [intro; apply HNCol4; ColR|exists M; split; [Col|Between]].
    + apply (l9_8_2 _ _ D); Side.
  }
destruct HA' as [_ [_ [_ [A' [HBet [Habs|Hout]]]]]];
[subst; exfalso; apply HNCol5; ColR|].
destruct (eucl B C E D' M A') as [Y HY]; Col; Cong; repeat split; Between.
- intro; subst; apply HNCol1; ColR.
- intro; subst; apply HNBet.
  apply (bet_conga__bet D' C D); Between.
  apply (suma2__conga A B C B C D); auto.
  apply l6_6 in Hout.
  apply (conga3_suma__suma D' C B B C D D' C D); try (apply conga_refl); SumA.
  apply (l11_10 D' C M E B M); Out; CongA.
- unfold between in HY; spliter.
  exists Y; split; [apply (l6_7 _ _ A'); Out|apply (l6_2 _ _ D'); Between].
Qed.

End euclid_5_original_euclid.
