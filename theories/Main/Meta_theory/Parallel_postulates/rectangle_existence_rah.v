Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rectangle_existence_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rectangle_existence__rah :
  postulate_of_existence_of_a_right_lambert_quadrilateral ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros [A [B [C [D [HLam HPer]]]]].
apply (lam_per__rah A B C D); assumption.
Qed.

End rectangle_existence_rah.
