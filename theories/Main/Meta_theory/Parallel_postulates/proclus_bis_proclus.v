Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section proclus_bis_proclus.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma proclus_bis__proclus :
  alternative_proclus_postulate -> proclus_postulate.
Proof.
intros proclus_bis A B C D P Q HPar HInter HNCol HCop.
destruct (col_dec C D P) as [HCol|HNCol1]; [exists P; Col|].
apply par_symmetry in HPar.
apply (par_not_col_strict _ _ _ _ P) in HPar; auto.
destruct (l8_18_existence C D P) as [C0 [HCol0 HPerp0]]; auto.
assert (HNCol2 : ~ collinear C0 A B) by (apply (par_not_col C D); Col).
assert_diffs.
assert (HA0 : exists A0, collinear A B A0 /\ ~ collinear C0 P A0).
  {
  destruct (col_dec C0 P A) as [HCol1|HNCol3].
  - assert (HNCol3 : ~ collinear C0 P B) by (intro; apply HNCol2; ColR).
    exists B; split; Col.
  - exists A; split; Col.
  }
destruct HA0 as [A0 [HColA0 HNColA0]].
destruct (l10_15 C0 P P A0) as [A' [HPerp' HOS]]; Col.
assert_diffs.
assert (HCop' : Coplanar C D P A0)
  by (apply col2_cop__cop with A B; Col; Cop).
destruct (col_dec A0 P A') as [HCol'|HNCol'].
- apply (proclus_bis A0 P); Col; [|CopR|intro; apply HNCol; ColR].
  exists C0, P; split; Col.
  split; [|Perp].
  apply perp_right_comm, (perp_col1 _ _ _ A'); Perp; Col.
- exfalso.
  destruct (proclus_bis A' P C D P A0) as [Y [HY1 HY2]]; Col.
  + exists C0, P; repeat split; Col; Perp.
  + CopR.
  + apply (par_not_col C D A B Y); ColR.
Qed.

End proclus_bis_proclus.
