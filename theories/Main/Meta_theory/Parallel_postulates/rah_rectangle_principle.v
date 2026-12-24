Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rah_rectangle_principle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rah__rectangle_principle :
  postulate_of_right_saccheri_quadrilaterals ->
  postulate_of_right_lambert_quadrilaterals.
Proof.
intros rah A B C D HLam.
apply (lam_per__rah A); assumption.
Qed.

End rah_rectangle_principle.
