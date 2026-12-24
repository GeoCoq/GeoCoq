Require Export GeoCoq.Main.Annexes.cong.
Require Import GeoCoq.Coinc.tactics_axioms.

(** In this file we prove that Tarski neutral dimensionless is a Cong_theory. *)

Section Tarski_is_a_Cong_theory.

Context {Tn   : Tarski_neutral}.

Global Instance Tarski_is_a_Cong_theory : (Cong_theory Tpoint congruent).
Proof.
exact (Build_Cong_theory Tpoint congruent cong_reflexivity
                         cong_left_commutativity cong_symmetry
                         cong_transitivity).
Defined.

End Tarski_is_a_Cong_theory.