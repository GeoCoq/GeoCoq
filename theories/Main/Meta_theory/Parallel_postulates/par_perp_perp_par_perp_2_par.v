Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_perp_perp_par_perp_2_par.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma par_perp_perp_implies_par_perp_2_par :
  perpendicular_transversal_postulate ->
  postulate_of_parallelism_of_perpendicular_transversals.
Proof.
intros HPPP A1 A2 B1 B2 C1 C2 D1 D2 HParAB HPerpAC HPerpBD.
intros HCop1 HCop2 HCop3 HCop4.
apply l12_9 with A1 A2; Perp; try (apply perp_sym, HPPP with B1 B2; Par; Perp).
destruct (perp_not_col2 _ _ _ _ HPerpAC) as [HNC|HNC]; CopR.
Qed.

End par_perp_perp_par_perp_2_par.
