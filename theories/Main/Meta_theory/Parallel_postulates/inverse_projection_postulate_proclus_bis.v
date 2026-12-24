Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Tarski_dev.Ch13_1_projections.

Section inverse_projection_postulate_proclus_bis.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma inverse_projection_postulate__proclus_bis :
  inverse_projection_postulate -> alternative_proclus_postulate.
Proof.
intros ip A B C D P Q HPerp2 HNC1 HCop1 HInter HNC2 HCop2.
assert (HPars : parallelNonReflexive C D A B)
  by (apply (col_cop_perp2__pars_bis P);
      [..|apply coplanar_perm_16|apply perp2_sym]; assumption).
destruct HPerp2 as [P1 [P2 [HP [HPerpAP HPerpCP]]]].
assert (Hdup := HPerpCP); destruct Hdup as [C0 [_ [_ [HC0P [HC0C _]]]]].
assert (Hdup := HPerpAP); destruct Hdup as [P' HPerpP].
assert (P' = P) by (apply (l8_14_2_1b _ P1 P2 A B); Col).
subst P'.
destruct HPerpP as [_ [_ [HPP _]]].
assert (HPC0 : P <> C0) by (intro; subst C0; Col).
apply (perp_col0 _ _ _ _ P C0) in HPerpAP; Col.
apply (perp_col0 _ _ _ _ P C0) in HPerpCP; Col.
clear dependent P1; clear dependent P2.
assert (HPQ : P <> Q) by (intro; subst; auto).
destruct (col_dec P Q C0) as [HCol|HNCol1]; [exists C0; Col|].
assert (HNCol2 : ~ collinear C0 A B) by (apply (par_not_col C D); auto).
destruct (cop_not_par_same_side A B Q P P C0) as [Q0 [HColQ0 HOS]]; Col;
[CopR|].
assert (HNCol3 : ~ collinear A B Q0)
  by (apply (one_side_not_col123 _ _ _ C0); Side).
assert (HPQ0 : P <> Q0) by (intro; subst; auto).
assert (HNCol4 : ~ collinear P C0 Q0) by (intro; apply HNCol1; ColR).
assert_diffs.
assert (HC1 : exists C1, collinear C D C1 /\ C1 <> C0).
  {
  destruct (eq_dec_points C C0) as [|HCC0]; [subst C0; exists D; split; Col|].
  exists C; split; Col.
  }
destruct HC1 as [C1 [HColC1 HC1C0]].
assert (HA0 : exists A0, collinear A B A0 /\ sameSide P C0 Q0 A0).
  {
  destruct (col_dec P C0 A) as [HColA|HNColA].
  - assert (HNColB : ~ collinear P C0 B) by (intro; apply HNCol2; ColR).
    destruct (cop_not_par_same_side P C0 B A P Q0) as [A0 [HColA0 HOSA0]];
    Col; [apply coplanar_perm_22, col_cop__cop with A; Col; Cop|].
    exists A0; split; Col.
  - apply (cop_not_par_same_side _ _ _ _ P); Col.
    apply coplanar_perm_16, coplanar_trans_1 with B; [Col|Cop..].
  }
destruct HA0 as [A0 [HColA0 HOSA0]].
assert (HNCol6 : ~ collinear P C0 A0)
  by (apply (one_side_not_col123 _ _ _ Q0); Side).
assert_diffs.
destruct (ip C0 P Q0 C0 C1) as [Y [HY1 HY2]];
[|Out..|apply (l8_16_1 C D); Col|CopR|exists Y; split; ColR].
exists C0, P, A0; split.
- apply (l8_16_1 A B); Col; Perp.
- split.
  + apply inangle__lea, os2__inangle; Side.
    apply (col2_os__os A B); auto.
  + intro HConga.
    assert (HOut : onRay P Q0 A0) by (apply (conga_os__out C0); Side).
    apply HNCol3; ColR.
Qed.

End inverse_projection_postulate_proclus_bis.
