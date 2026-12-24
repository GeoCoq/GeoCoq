Require Export GeoCoq.Elements.OriginalProofs.lemma_congruencetransitive.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_doublereverse : 
   forall A B C D, 
   Cong A B C D ->
   Cong D C B A /\ Cong B A D C.
Proof.
intros A B C D H.
assert (Cong C D D C) by (conclude cn_equalityreverse).
assert (Cong A B D C) by (conclude lemma_congruencetransitive).
assert (Cong B A A B) by (conclude cn_equalityreverse).
assert (Cong B A D C) by (conclude lemma_congruencetransitive).
close.
Qed.

End Euclid.


