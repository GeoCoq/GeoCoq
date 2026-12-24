Require Export GeoCoq.Main.Annexes.out_lines.
Require Import GeoCoq.Coinc.tactics_axioms.

(** In this file we prove that Tarski neutral dimensionless is a Col_theory. *)

Section Tarski_is_a_Col_theory.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Global Instance Tarski_is_a_Col_theory : (Col_theory Tpoint collinear).
Proof.
exact (Build_Col_theory Tpoint collinear col_trivial_1 col_permutation_1
                               col_permutation_5 col3).
Defined.

End Tarski_is_a_Col_theory.