Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section tarski_playfair.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma tarski_s_euclid_implies_playfair :
  tarski_s_parallel_postulate -> playfair_s_postulate.
Proof.
assert (HAux : tarski_s_parallel_postulate ->
  forall A1 A2 B1 B2 C1 C2 P, ~ collinear P A1 A2 ->
  parallel A1 A2 B1 B2 -> collinear P B1 B2 ->
  parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
  collinear C1 B1 B2 /\ collinear C2 B1 B2).
  {
  intros HTE A1 A2 B1 B2 C1 C2 P HNC HParB HColPB HParC HColPC.
  destruct (par_distinct A1 A2 B1 B2 HParB) as [HA1A2 HB1B2].
  destruct (par_distinct A1 A2 C1 C2 HParC) as [_ HC1C2].
  assert (HPar1 : parallelNonReflexive A1 A2 B1 B2)
    by (apply (par_not_col_strict _ _ _ _ P); Col; intro; apply HNC; Col).
  assert (HPar2 : parallelNonReflexive A1 A2 C1 C2)
    by (apply (par_not_col_strict _ _ _ _ P); Col; intro; apply HNC; Col).
  destruct (line_dec B1 B2 C1 C2) as [HLine|HLine]; [assumption|].
  assert (HLine' : ~ collinear C1 B1 B2 \/ ~ collinear C2 B1 B2)
    by (destruct (col_dec C1 B1 B2); destruct (col_dec C2 B1 B2); tauto).
  clear HLine.
  assert (HC' : exists C', collinear C1 C2 C' /\ oppositeSides B1 B2 A1 C').
    {
    assert (HCop1 : Coplanar A1 A2 P A1) by (exists A1; left; split; Col).
    assert (HCopB : Coplanar A1 A2 B1 B2) by (apply par__coplanar, HParB).
    assert (HCopC : Coplanar A1 A2 C1 C2) by (apply par__coplanar, HParC).
    assert (HCop2 : Coplanar A1 A2 P B1)
      by (apply coplanar_perm_1, col_cop__cop with B2; Col).
    assert (HCop3 : Coplanar A1 A2 P B2)
      by (apply coplanar_perm_1, col_cop__cop with B1; Col; Cop).
    assert (HCop4 : Coplanar A1 A2 P C1)
      by (apply coplanar_perm_1, col_cop__cop with C2; Col).
    assert (HCop5 : Coplanar A1 A2 P C2)
      by (apply coplanar_perm_1, col_cop__cop with C1; Col; Cop).
    destruct HLine' as [HNC'|HNC'];
    [destruct (cop_not_par_other_side B1 B2 C1 C2 P A1) as [C' [HCol HTS]]
    |destruct (cop_not_par_other_side B1 B2 C2 C1 P A1) as [C' [HCol HTS]]];
    try exists C'; Col; try (intro; apply HPar1; exists A1; Col);
    apply coplanar_pseudo_trans with A1 A2 P; Col.
    }
  destruct HC' as [C' [HColC' [HNCA1 [HNCC' [B [HColB HBetB]]]]]].
  destruct (symmetric_point_construction C' P) as [C [HBetC HCongC]].
  assert (HD : exists D, betweenNonStrict B D C /\ betweenNonStrict P D A1)
    by (apply inner_pasch with C'; Between).
  destruct HD as [D [HBDC HPDA1]].
  assert (HC'P : C' <> P) by (intro; subst C'; contradiction).
  assert (HParC' : parallel A1 A2 C' P) by (apply par_col2_par with C1 C2; Col).
  assert (HPar3 : parallelNonReflexive A1 A2 C' P)
    by (apply (par_not_col_strict _ _ _ _ P); Col).
  assert (HBP : B <> P).
    {
    intro; subst B.
    apply (par_not_col _ _ _ _ A1) in HPar3; [apply HPar3; Col|Col].
    }
  assert (HPC : P <> C) by (assert_diffs; auto).
  assert (HPD : P <> D) by (intro; subst D; apply HNCC'; ColR).
  destruct (HTE P B C D A1 HPDA1 HBDC HPD) as [X [Y [HPBX [HPCY HXA1Y]]]].
  assert (HPX : P <> X) by (intro; treat_equalities; intuition).
  assert (HPar4 : parallelNonReflexive A1 A2 P X)
    by (apply (par_strict_col2_par_strict _ _ B1 B2); trivial; ColR).
  apply l12_6 in HPar4.
  assert (HPY : P <> Y) by (intro; treat_equalities; intuition).
  assert (HPar5 : parallelNonReflexive A1 A2 P Y)
    by (apply (par_strict_col2_par_strict _ _ C1 C2); trivial; ColR).
  apply l12_6 in HPar5.
  assert (HOS : sameSide A1 A2 X Y)
    by (apply one_side_transitivity with P; Side).
  apply col_one_side_out in HOS; Col.
  exfalso; apply (not_bet_and_out X A1 Y); split; assumption.
  }
intros HTE A1 A2 B1 B2 C1 C2 P HParB HColPB HParC HColPC.
destruct (par_distinct A1 A2 B1 B2 HParB) as [HA1A2 HB1B2].
destruct (par_distinct A1 A2 C1 C2 HParC) as [_ HC1C2].
destruct (col_dec P A1 A2) as [HCol|HNC];
[|apply (HAux HTE A1 A2 _ _ _ _ P); auto].
(** If P is on line A1A2, then the lines A1A2, B1B2 and C1C2 are equal. *)
destruct HParB as [HParB|[_ [_ [HCol1 HCol2]]]];
[exfalso; apply HParB; exists P; split; Col|].
destruct HParC as [HParC|[_ [_ [HCol3 HCol4]]]];
[exfalso; apply HParC; exists P; split; Col|].
split; ColR.
Qed.

End tarski_playfair.
