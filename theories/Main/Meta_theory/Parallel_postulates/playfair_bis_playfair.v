Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section playfair_bis_playfair.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma playfair_bis__playfair :
  alternative_playfair_s_postulate -> playfair_s_postulate.
Proof.
intros playfair_bis A1 A2 B1 B2 C1 C2 P HParAB HPB HParAC HPC.
destruct (col_dec A1 A2 P) as [HCol|HNC1].
- treat_equalities.
  destruct HParAB as [[_ HF]|[HA1A2 [HB1B2 [HCol1 HCol2]]]];
  [exfalso; apply HF; exists P; Col|].
  destruct HParAC as [[_ HF]|[_ [HC1C2 [HCol3 HCol4]]]];
  [exfalso; apply HF; exists P; Col|].
  split; ColR.
- destruct (perp_exists P A1 A2) as [X HPerp1]; [assert_diffs; auto|].
  generalize dependent A2; revert A1.
  cut (forall A1 A2, parallel A1 A2 B1 B2 -> parallel A1 A2 C1 C2 ->
         ~ collinear A1 A2 P -> perpendicular P X A1 A2 ->
         ~ collinear P X A1 -> collinear C1 B1 B2 /\ collinear C2 B1 B2).
    {
    intros Haux A1 A2 HParAB HParAC HNC1 HPerp1.
    destruct (perp_not_col2 _ _ _ _ HPerp1) as [HNC|HNC];
    [apply (Haux A1 A2)|apply (Haux A2 A1)]; Par; Col; Perp.
    }
  intros A1 A2 HParAB HParAC HNC1 HPerp1 HNC2.
  assert (HCop1 : Coplanar P X A1 A2) by Cop.
  assert_diffs.
  destruct (ex_perp_cop P X P A1) as [D [HPerp2 HCop2]]; auto.
  assert_diffs.
  assert (HPerp3 : perpendicular2 A1 A2 P D P)
    by (exists X, P; split; Col; split; Perp).
  assert (HB : collinear B1 P D /\ collinear B2 P D)
    by (apply (playfair_bis A1 A2 _ _ _ _ P); Col; CopR).
  assert (HC : collinear C1 P D /\ collinear C2 P D)
    by (apply (playfair_bis A1 A2 _ _ _ _ P); Col; CopR).
  destruct HB as [HB1 HB2]; destruct HC as [HC1 HC2].
  split; apply (col3 P D); Col.
Qed.

End playfair_bis_playfair.
