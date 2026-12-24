Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section existential_triangle_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma existential_triangle__rah :
  postulate_of_existence_of_a_triangle_whose_angles_sum_to_two_rights ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros [A [B [C [D [E [F [HNC [HTri HBet]]]]]]]].
apply (t22_14__rah A B C D E F); assumption.
Qed.

End existential_triangle_rah.
