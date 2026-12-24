Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section tarski_euclid.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma tarski_s_euclid_implies_euclid_5 :
  tarski_s_parallel_postulate ->
  euclid_5.
Proof.
intros HT P Q R S T U [HPTQ [HPT HTQ]] [HRTS [HRT HTS]] [HQUR [HQU HUR]]
       HNC HCong1 HCong2.
assert (HQS : Q <> S) by (intro; subst; apply HNC; Col).
assert (HPar : parallelNonReflexive Q S P R).
  {
  apply par_not_col_strict with P; Col.
  apply l12_17 with T; [auto|split; Cong; Between..].
  }
destruct (par_strict_distinct Q S P R HPar) as [_ [_ [HQR [_ [_ HPR]]]]].
destruct (symmetric_point_construction R P) as [V HMid].
assert (HPV : P <> V) by (intro; treat_equalities; auto).
destruct (inner_pasch V Q R P U) as [W [HPWQ HUWV]]; [Between|Between|].
assert (HPW : P <> W) by (intro; treat_equalities; apply HNC; ColR).
destruct (HT P V U W Q) as [X [Y [HPVX [HPUY HXQY]]]]; [Between|Between|auto|].
assert (HPX : P <> X) by (intro; treat_equalities; auto).
assert (HPar' : parallelNonReflexive Q S P X)
  by (apply par_strict_col_par_strict with R; [auto|assumption|ColR]).
assert (HNCol1 : ~ collinear X Q S)
  by (apply par_strict_not_col_2 with P; Par).
assert (HNCol2 : ~ collinear Y Q S).
  {
  intro HCol.
  assert (Q = Y)
    by (apply l6_21 with Q S X Q; Col; intro; subst; apply HNCol1; Col).
  subst Y.
  assert (Q = U).
    {
    apply l6_21 with Q P R Q; Col.
    apply par_strict_not_col_2 with S; Par.
    }
  contradiction.
  }
assert (HTS1 : oppositeSides Q S P Y).
  {
  apply l9_8_2 with X; [|apply l12_6; Par].
  repeat split; [Col|Col|exists Q; split; Col].
  }
destruct HTS1 as [_ [_ [I [HCol HBet]]]].
exists I.
assert (HPY : P <> Y) by (intro; treat_equalities; auto).
assert (HCol' : collinear P U I) by ColR.
assert (HNCol3 : ~ collinear R Q S)
  by (intro; apply (par_strict_not_col_4 Q S P R HPar); Col).
assert (HPU : P <> U) by (intro; subst; apply HNC; ColR).
assert (HUI : U <> I).
  {
  intro; subst I.
  assert (Q = U) by (apply l6_21 with S Q R Q; Col; intro; apply HNC; ColR).
  contradiction.
  }
assert (HOS1 : sameSide Q S P U).
  {
  apply one_side_transitivity with R; [apply l12_6, HPar|].
  apply l9_19 with Q; [Col|Col|split; [Out|Col]].
  }
assert (HBet1 : betweenNonStrict P U I).
  {
  destruct HCol' as [HBet1|[HBet1|HBet1]]; [assumption|exfalso..].
  - apply (l9_9 Q S P U); [|assumption].
    repeat split; [Col|intro; apply (one_side_not_col124 Q S P U HOS1); Col|].
    exists I; split; [Col|Between].
  - assert (HNCol4 : ~ collinear U P R) by (intro; apply HNC; ColR).
    assert (HOS2 : sameSide P R I U).
      {
      apply one_side_transitivity with Q.
      - destruct (eq_dec_points I Q) as [|HIQ];
        [subst; apply one_side_reflexivity;
         intro; apply (par_strict_not_col_3 Q S P R HPar); Col|].
        apply one_side_symmetry, l12_6, par_strict_col_par_strict with S;
        Par; Col.
      - apply l9_19 with R; [Col|Col|split; [Out|]].
        intro; apply (par_strict_not_col_3 Q S P R HPar); Col.
      }
    apply (l9_9 P R I U); [|assumption].
    repeat split; [intro; apply (one_side_not_col123 P R I U HOS2); Col|Col|].
    exists P; split; [Col|Between].
  }
assert (HPar2 : parallelNonReflexive Q R P S).
  {
  apply par_not_col_strict with P; [|Col|intro; apply HNC; ColR].
  apply l12_17 with T; [auto|split; Cong; Between..].
  }
assert (HTS2 : oppositeSides Q R S I).
  {
  apply l9_8_2 with P; [|apply l12_6; Par].
  repeat split; [intro; apply (par_strict_not_col_3 Q S P R HPar); Col| |
                 exists U; split; Col].
  intro HCol''; destruct (eq_dec_points I Q) as [|HIQ];
  [subst I; apply (par_strict_not_col_3 Q S P R HPar); ColR|
   apply HNCol3; ColR].
  }
assert (HQI : Q <> I) by (intro; subst; destruct HTS2 as [_ [HNCol _]]; Col).
split; [|split; [assumption|split; assumption]].
split; [|split; auto].
apply not_out_bet; [Col|intro HOut].
apply (l9_9 Q R S I HTS2), l9_19 with Q; [Col|Col|].
split; [Out|intro; apply HNC; ColR].
Qed.

End tarski_euclid.
