Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section triangle_existential_triangle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma triangle__existential_triangle :
  triangle_postulate ->
  postulate_of_existence_of_a_triangle_whose_angles_sum_to_two_rights.
Proof.
intro triangle.
destruct lower_dim_ex as [A [B [C HNC]]].
assert (HNCol : ~ collinear A B C) by (unfold collinear; assumption).
assert_diffs.
destruct (ex_trisuma A B C) as [D [E [F HTri]]]; auto.
exists A, B, C, D, E, F.
split; [assumption|split; [assumption|apply (triangle A B C); assumption]].
Qed.

End triangle_existential_triangle.
