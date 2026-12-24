Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Axioms.Definitions.

Section playfair_existential_playfair.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma playfair__existential_playfair :
  playfair_s_postulate ->
  existential_playfair_s_postulate.
Proof.
intro HF.
exists PA, PB, PC.
split; [apply lower_dim|]; intros; apply HF with PA PB PC; assumption.
Qed.

End playfair_existential_playfair.
