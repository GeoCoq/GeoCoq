Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.
Require Import GeoCoq.Main.Annexes.parallel.

Section playfair_universal_posidonius_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma playfair__universal_posidonius_postulate :
  playfair_s_postulate -> universal_posidonius_postulate.
Proof.
intros HP A1 A2 A3 A4 B1 B2 B3 B4 HPar HC1 HC2 HPerp1 HC3 HC4 HPerp2.
assert (Hdup := HPar); destruct Hdup as [HParS|[HD1 [HD2 [HC5 HC6]]]];
[|assert_diffs; assert_cols;
  destruct (perp_not_col2 _ _ _ _ HPerp1) as [HF|HF];
  exfalso; apply HF; ColR].
destruct (l8_18_existence A1 A2 B1) as [A1' [HC5 HPerp3]];
try apply par_strict_not_col_1 with B2; Par.
assert (HCong : forall A3 B3,
                  collinear A1 A2 A3 -> collinear B1 B2 B3 ->
                  perpendicular A1 A2 A3 B3 -> congruent A3 B3 A1' B1);
[|assert (HCong1 := HCong A3 B3 HC1 HC2 HPerp1);
  assert (HCong2 := HCong A4 B4 HC3 HC4 HPerp2);
  apply cong_transitivity with A1' B1; Cong].
clear HC1 HC2 HC3 HC4 HPerp1 HPerp2 A3 A4 B3 B4.
intros A3 B3 HC1 HC2 HPerp1.
rename HC5 into HC3; rename HPerp3 into HPerp2.
destruct (segment_construction_2 B3 A3 A1' B1) as [B3' [HC4 HCong]];
[assert_diffs; auto|].
destruct (eq_dec_points A1' A3) as [HD|HD]; treat_equalities.
- assert (HC1 : collinear A1' B1 B3).
    {
    apply cop_perp2__col with A1 A2; [|Perp..].
    apply col_cop__cop with B2; [|assert_diffs; easy|Col].
    apply par__coplanar, par_strict_par, HParS.
    }
  assert (B1 = B3); [|treat_equalities; Cong].
  assert_diffs; apply l6_21 with B1 B2 A1' B1; Col.
  destruct (eq_dec_points A1' A1) as [HD1|HD1].
  + treat_equalities; apply par_strict_not_col_1 with A2;
    apply par_strict_col2_par_strict with A1' A2; Col; Par.
  + apply par_strict_not_col_1 with A1;
    apply par_strict_col2_par_strict with A1 A2; Col; Par.
- assert (HParS' : parallelNonReflexive A1' A3 B1 B3').
    {
    apply sac__pars1423; repeat split; [apply perp_per_1..|Cong|].
    - apply perp_col0 with A1 A2; Perp.
    - assert_diffs.
      apply perp_col0 with A3 B3;
      [apply perp_col0 with A1 A2| |destruct HC4|]; Col.
    - apply one_side_transitivity with B3.
      + destruct (eq_dec_points B1 B3) as [HD'|HD'];
        [treat_equalities; apply one_side_reflexivity;
         apply par_strict_not_col_1 in HParS; intro; apply HParS; ColR|].
        apply (col2_os__os A1 A2); Col.
        apply par_strict_one_side with B2; Col.
      + assert_diffs.
        apply invert_one_side, out_one_side; [|repeat split; auto].
        destruct (perp_not_col2 _ _ _ _ HPerp1) as [HNC|HNC];
        [contradiction|].
        left; intro; apply HNC; ColR.
    }
  assert_diffs.
  destruct (HP A1 A2 B1 B2 B1 B3' B1) as [_ HC5]; Col;
  [apply par_symmetry; apply par_col2_par with A1' A3; Par; ColR|].
  assert (B3 = B3'); [|subst; Cong].
  apply l6_21 with B1 B3' A3 B3; Col;
  [apply par_strict_not_col_1 with A1'; Par|ColR|destruct HC4; Col].
Qed.

End playfair_universal_posidonius_postulate.