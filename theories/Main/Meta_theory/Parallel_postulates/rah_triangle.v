Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rah_triangle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rah__triangle :
  postulate_of_right_saccheri_quadrilaterals -> triangle_postulate.
Proof.
intros rah A B C D E F.
apply (t22_14__bet rah).
Qed.

End rah_triangle.
