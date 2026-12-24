Require Export GeoCoq.Elements.OriginalProofs.lemma_equalitysymmetric.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_inequalitysymmetric : 
   forall A B, 
   neq A B ->
   neq B A.
Proof.
intros A B H.
assert (~ eq B A).
 {
 intro.
 contradict.
 }
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_inequalitysymmetric : perm.
