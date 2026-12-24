Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section SPP_ID.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma strong_parallel_postulate_implies_inter_dec :
  strong_parallel_postulate -> decidability_of_intersection.
Proof.
intros HSPP S Q P U.
destruct (col_dec P Q S) as [HPQS|HPQS]; [left; exists P; Col|].
destruct (eq_dec_points P U) as [|HPU];
[treat_equalities; left; exists Q; Col|].
destruct (midpoint_existence P Q) as [T [HPTQ HCong1]].
destruct (symmetric_point_construction S T) as [R [HRTS HCong2]].
destruct (col_dec P R U) as [HPRU|HPRU].
- assert (HPar : parallelNonReflexive Q S P U).
    {
    apply par_strict_col_par_strict with R; Col.
    apply par_not_col_strict with P; Col.
    apply l12_17 with T; [assert_diffs; auto|split; Between; Cong..].
    }
  destruct HPar as [_ HNI].
  right; intros [I [HCol1 HCol2]]; apply HNI; exists I; Col.
- destruct (cop_dec P Q S U) as [HCop|HNCop].
  + assert (HRTS' : between R T S).
      {
      split; Between.
      assert_cols.
      split; intro; treat_equalities; Col.
      }
    assert (HPTQ' : between P T Q).
      {
      split; auto.
      split; intro; treat_equalities; Col.
      }
    destruct (HSPP P Q R S T U) as [I [HCol1 HCol2]]; Cong;
    [|left; exists I; Col].
    unfold between in *; spliter.
    apply coplanar_trans_1 with S; [Col|exists T; right; right; split; Col|Cop].
  + right; intros [I [HCol1 HCol2]].
    apply HNCop; exists I; right; right; split; Col.
Qed.

End SPP_ID.
