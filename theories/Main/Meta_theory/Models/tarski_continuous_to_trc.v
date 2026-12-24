Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Meta_theory.Continuity.first_order.
Require Import
  GeoCoq.Main.Meta_theory.Continuity.first_order_dedekind_circle_circle.
Require Import GeoCoq.Main.Meta_theory.Continuity.elementary_continuity_props.
Require Import GeoCoq.Main.Annexes.bet_le.

Section Tarski_continuous_to_TRC.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TC   : Tarski_continuous TnEQD TL2D}.

Instance TC_to_TRC : Tarski_ruler_and_compass TnEQD TL2D.
Proof.
split; apply circle_circle_bis__circle_circle_axiom.
apply circle_circle__circle_circle_bis, fod__circle_circle, dedekind__fod.
exact continuity.
Defined.

End Tarski_continuous_to_TRC.