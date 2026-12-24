Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rah_existential_saccheri.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rah__existential_saccheri :
  postulate_of_right_saccheri_quadrilaterals ->
  postulate_of_existence_of_a_right_saccheri_quadrilateral.
Proof.
intro rah.
destruct ex_saccheri as [A [B [C [D HSac]]]].
exists A, B, C, D; split; [assumption|apply (rah A B C D HSac)].
Qed.

End rah_existential_saccheri.
