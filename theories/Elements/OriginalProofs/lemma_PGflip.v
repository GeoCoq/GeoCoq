Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_PGflip : 
   forall A B C D, 
   PG A B C D ->
   PG B A D C.
Proof.
intros A B C D H.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert (PG B A D C) by (conclude_def PG ).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_PGflip : perm.
