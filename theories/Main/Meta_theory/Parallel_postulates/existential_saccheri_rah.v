Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section existential_saccheri_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma existential_saccheri__rah :
  postulate_of_existence_of_a_right_saccheri_quadrilateral ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros [A [B [C [D [HSac HPer]]]]].
apply (per_sac__rah A B C D HSac HPer).
Qed.

End existential_saccheri_rah.
