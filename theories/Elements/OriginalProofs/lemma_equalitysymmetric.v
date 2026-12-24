Require Export GeoCoq.Elements.OriginalProofs.euclidean_tactics.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_equalitysymmetric : 
   forall A B, 
   eq B A ->
   eq A B.
Proof.
intros A B H.
assert (eq A B) by (conclude cn_equalitytransitive).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_equalitysymmetric : perm.
