Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_perp_perp_playfair.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma par_perp_perp_implies_playfair :
  perpendicular_transversal_postulate -> playfair_s_postulate.
Proof.
intros HPTP A1 A2 B1 B2 C1 C2 P HPar1 HCol1.
revert C1 C2.
cut (forall C1 C2, P <> C1 -> parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
       collinear C1 B1 B2 /\ collinear C2 B1 B2).
  {
  intros Haux C1 C2.
  destruct (eq_dec_points P C1) as [HC1|HC1]; [|auto].
  destruct (eq_dec_points P C2) as [HC2|HC2]; intros HPar2 HCol2;
  [subst; split; assumption|].
  destruct (Haux C2 C1); Col; Par.
  }
intros C1 C2 HDiff HPar2 HCol2.
destruct (col_dec A1 A2 P) as [HCol|HNCol].
- destruct HPar1 as [HPar1|[_ [HDiff2 [HCol3 HCol4]]]];
  [exfalso; apply HPar1; exists P; split; Col|].
  destruct HPar2 as [HPar2|[HDiff1 [HDiff3 [HCol5 HCol6]]]];
  [exfalso; apply HPar2; exists P; split; Col|].
  split; ColR.
- destruct (l8_18_existence A1 A2 P HNCol) as [I [HCol' HPerp]].
  assert (HCop1 : Coplanar B1 B2 P I) by (apply col__coplanar; Col).
  assert (HCop2 : Coplanar C1 C2 P I) by (apply col__coplanar; Col).
  assert (HPerp1 := HPTP A1 A2 B1 B2 P I HPar1 HPerp HCop1).
  assert (HPerp2 := HPTP A1 A2 C1 C2 P I HPar2 HPerp HCop2).
  assert_diffs.
  assert (HCop3 : Coplanar A1 A2 P B1)
    by (apply coplanar_perm_1, col_cop__cop with B2; Col;
        apply par__coplanar, HPar1).
  assert (HCop4 : Coplanar A1 A2 P B2)
    by (apply coplanar_perm_1, col_cop__cop with B1; Col;
        apply coplanar_perm_1, par__coplanar, HPar1).
  assert (HCop5 : Coplanar A1 A2 P C1)
    by (apply coplanar_perm_1, col_cop__cop with C2; Col;
        apply par__coplanar, HPar2).
  assert (HCop6 : Coplanar A1 A2 P I) by Cop.
  assert (HPerp3 : perpendicular P C1 P I)
    by (apply perp_left_comm, perp_col with C2; Col).
  assert (HColB1 : collinear P C1 B1).
    {
    destruct (eq_dec_points P B1) as [|HPB1]; [subst; Col|].
    apply cop_perp2__col with P I; [CopR|assumption|].
    apply perp_left_comm, perp_col with B2; Col.
    }
  assert (HColB2 : collinear P C1 B2).
    {
    destruct (eq_dec_points P B2) as [|HPB2]; [subst; Col|].
    apply cop_perp2__col with P I; [CopR|assumption|].
    apply perp_left_comm, perp_col with B1; Col; Perp.
    }
  split; apply (col3 P C1); Col.
Qed.

End par_perp_perp_playfair.
