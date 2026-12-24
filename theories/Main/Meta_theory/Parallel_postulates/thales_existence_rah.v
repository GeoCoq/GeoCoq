Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section thales_existence_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.


Lemma thales_existence__rah :
  existential_thales_postulate -> postulate_of_right_saccheri_quadrilaterals.
Proof.
intros [A [B [C [M HM]]]]; spliter.
apply (t22_17__rah A B C M); assumption.
Qed.

End thales_existence_rah.
