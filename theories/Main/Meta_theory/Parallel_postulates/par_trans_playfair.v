Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_trans_playfair.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma par_trans_implies_playfair :
  postulate_of_transitivity_of_parallelism -> playfair_s_postulate.
Proof.
intros HPT A1 A2 B1 B2 C1 C2 P HPar1 HCol1 HPar2 HCol2.
assert (HPar : parallel C1 C2 B1 B2) by (apply HPT with A1 A2; Par).
destruct HPar as [HParS|[_ [_ [HCol3 HCol4]]]];
[exfalso; apply HParS; exists P; Col|split; Col].
Qed.

End par_trans_playfair.
