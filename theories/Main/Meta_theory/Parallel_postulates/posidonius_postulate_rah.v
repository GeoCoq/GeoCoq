Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.
Require Import GeoCoq.Main.Annexes.parallel.

Section posidonius_postulate_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma posidonius_postulate__rah :
  posidonius_postulate -> postulate_of_right_saccheri_quadrilaterals.
Proof.
intro HPos.
assert (HF : exists A1 A2 B1 B2,
               rightAngle A2 A1 B1 /\ rightAngle A1 A2 B2 /\
               congruent A1 B1 A2 B2 /\ sameSide A1 A2 B1 B2 /\
               forall A3 B3,
                 collinear A1 A2 A3 -> collinear B1 B2 B3 ->
                 perpendicular A1 A2 A3 B3 -> congruent A3 B3 A1 B1).
  {
  destruct HPos as [A1' [A2' [B1 [B2 [HNC [HB1B2 [HCop HF]]]]]]].
  destruct (l8_18_existence _ _ _ HNC) as [A1 [HC1 HPerp1]].
  assert (HA1'A2' : A1' <> A2') by (intro; subst; apply HNC; Col).
  assert (HA1B1 : A1 <> B1) by (intro; subst; apply HNC; Col).
  assert (HPar : parallelNonReflexive A1' A2' B1 B2).
    {
    split; [assumption|intros [I [HI1 HI2]]].
    assert (HB1I : B1 <> I) by (intro; subst; apply HNC; Col).
    destruct (midpoint_existence B1 I) as [B3 HB3].
    assert (HB1B3 : B1 <> B3) by (intro; treat_equalities; auto).
    assert (HB3I : B3 <> I) by (intro; treat_equalities; auto).
    destruct (l8_18_existence A1' A2' B3) as [A3 [HC4 HPerp3]];
    [intro; apply HNC; ColR|].
    assert (HCong : congruent A1 B1 A3 B3) by (apply HF; Perp; ColR).
    assert (HA3I : A3 <> I).
      {
      intro; subst I.
      assert (A1 = A3).
        {
        apply l8_18_uniqueness with A1' A2' B1; Col.
        apply perp_col0 with A3 B3; Col; Perp.
        }
      treat_equalities; apply HB1B3; symmetry.
      apply between_cong with A1; [Between|Cong].
      }
    assert (HA1I : A1 <> I).
      {
      intro; subst I; apply HA3I.
      apply l8_18_uniqueness with A1' A2' B3; Col; Perp.
      - intro; apply HNC; ColR.
      - apply perp_col2_bis with B1 A1; Col.
      }
    destruct (l11_50_2 B1 A1 I B3 A3 I) as [HCong' _]; [| | |Cong|].
    - intro HCol; apply HA3I.
      destruct (perp_not_col2 _ _ _ _ (perp_sym _ _ _ _ HPerp1))
        as [HNCol|HNCol];
      [apply l6_21 with A1 B1 A1' A2'|apply l6_21 with A1 B1 A2' A1']; ColR.
    - assert (HNCol : ~ collinear A3 B3 B1)
        by (intro; apply HA3I; apply l6_21 with A1' A2' B1 B3; Col).
      apply out2__conga; [|Out].
      repeat split; [auto|auto|left].
      apply col_two_sides_bet with B3; [ColR|].
      apply l9_2, l9_8_2 with B1.
      + apply invert_two_sides, bet__ts; Between; Col.
      + apply l12_6, par_not_col_strict with B1; Col.
        apply l12_9 with A1' A2'; Perp; Cop.
        exists I; left; split; Col.
    - assert (HA3B3 : A3 <> B3) by (intro; subst; apply HNC; ColR).
      apply l11_16; auto; apply perp_per_1, perp_col0 with A1' A2'; Perp; Col.
    - apply HB1B3; symmetry; apply between_cong with I; [Between|Cong].
    }
  destruct (l8_18_existence A1' A2' B2) as [A2 [HC2 HPerp2]];
  [apply par_strict_not_col_4 with B1, HPar|].
  assert (HA1A2 : A1 <> A2).
    {
    intro; treat_equalities.
    apply HPar; exists A1; split; [Col|].
    apply cop_perp2__col with A1' A2'; Perp.
    }
  apply perp_right_comm in HPerp1; apply perp_right_comm in HPerp2.
  exists A1, A2, B1, B2.
  repeat split;
  [apply l8_2, perp_per_2, perp_col0 with A1' A2'; auto..|apply HF; Col| |].
  - apply (col2_os__os A1' A2'); Side.
  - intros A3 B3 HC4 HC5 HPerp3.
    apply HF; Col; [ColR|].
    apply perp_col2 with A1 A2; auto; ColR.
  }
destruct HF as [A [D [B [C [HPer1 [HPer2 [HCong [HOS HPosid]]]]]]]].
assert (HSac : saccheri A B C D) by (repeat split; Perp; Cong).
apply (per_sac__rah A B C D); [assumption|].
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence A D) as [N HN].
assert (HPerp := mid2_sac__perp_lower A B C D M N HSac HM HN).
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HDA [HAC HBD]]]]].
assert (HAN : A <> N) by (intro; treat_equalities; auto).
assert (HND : N <> D) by (intro; treat_equalities; auto).
apply (t22_7__per _ _ _ D M N); Between.
- apply perp_per_1, (perp_col1 _ _ _ D); Col; Perp.
- apply cong_left_commutativity, HPosid; Col; Perp.
Qed.

End posidonius_postulate_rah.
