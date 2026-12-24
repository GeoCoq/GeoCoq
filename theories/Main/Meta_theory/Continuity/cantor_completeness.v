Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Meta_theory.Continuity.completeness.
Require Import GeoCoq.Main.Meta_theory.Continuity.dedekind_completeness.
Require Import GeoCoq.Main.Meta_theory.Continuity.archimedes_cantor_dedekind.

Section Cantor_completeness.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma cantor__completeness :
  (archimedes_axiom \/ ~ archimedes_axiom) -> cantor_s_axiom ->
  line_completeness.
Proof.
intros [HArchi|HNArchi] HCantor.
- apply dedekind_variant__completeness,
        (archimedes_cantor__dedekind_variant HArchi HCantor).
- apply (not_archimedes__line_completeness HNArchi).
Qed.

End Cantor_completeness.