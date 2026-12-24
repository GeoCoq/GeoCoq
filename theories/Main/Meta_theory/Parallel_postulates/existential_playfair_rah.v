Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.
Require Import GeoCoq.Main.Annexes.perp_bisect.
Require Import GeoCoq.Main.Annexes.parallel.

Section existential_playfair_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma existential_playfair__rah :
  existential_playfair_s_postulate ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros [A1 [A2 [P [HNC1 HP]]]].
destruct (l8_18_existence A1 A2 P) as [Q [HCcol1 HPerp1]]; Col.
assert (HA3 : exists A3, collinear A1 A2 A3 /\ A3 <> Q).
  {
  destruct (eq_dec_points A1 Q) as [|HA1Q].
  - subst; exists A2; assert_diffs; split; Col.
  - exists A1; split; Col.
  }
destruct HA3 as [A3 [HCol3 HA3Q]].
destruct (ex_perp_cop P Q P A3) as [R [HPerp2 HCop]]; [assert_diffs; auto|].
assert (HPar1 : parallel A1 A2 P R).
  {
  apply l12_9 with P Q; Perp;
  [Cop|apply coplanar_perm_3, col_cop__cop with A3; Cop; ColR
  |Cop|apply coplanar_perm_3, col_cop__cop with A3; Cop; ColR].
  }
assert (HCop1 : Coplanar A1 A2 P R) by (apply par__coplanar, HPar1).
assert (HNC2 : parallelNonReflexive A1 A2 P R)
  by (apply par_not_col_strict with P; Col).
apply par_strict_not_col_4 in HNC2.
destruct (l8_18_existence A1 A2 R) as [S [HCcol2 HPerp3]]; Col.
assert (HPar2 : parallel P Q R S) by (apply l12_9 with A1 A2; Perp; Cop).
assert (HNC3 : ~ collinear P Q R) by (apply perp_not_col; Perp).
assert (HNC4 : parallelNonReflexive P Q R S)
  by (apply par_not_col_strict with R; Col).
apply par_strict_not_col_3 in HNC4.
destruct (l8_18_existence R S P) as [R' [HCcol3 HPerp4]]; Col.
assert (HPar3 : parallel A1 A2 P R').
  {
  assert_diffs.
  apply l12_9 with R S; Perp;
  [apply coplanar_perm_5, col_cop__cop with A2; Col; Cop
  |exists R'; left; split; Col
  |apply coplanar_perm_5, col_cop__cop with A1; Col; Cop
  |exists R'; left; split; Col].
  }
destruct (HP P R P R') as [_ HCol4]; Col.
assert (R = R') by (assert_diffs; apply l6_21 with P R S R; Col).
assert (HPs : parallelNonReflexive P Q R S)
  by (apply par_not_col_strict with R; Col).
treat_equalities; rewrite <- (lam_per__rah P Q S R).
- apply perp_in_per_1 with S S; apply l8_14_2_1b_bis; Col.
  assert_diffs; apply perp_col2 with A1 A2; Col.
- assert_diffs.
  repeat split; auto; [Perp..| |Cop].
  apply perp_per_1, perp_left_comm, perp_col0 with A1 A2; Col.
Qed.

End existential_playfair_rah.
