Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_PGsymmetric : 
   forall A B C D, 
   PG A B C D ->
   PG C D A B.
Proof.
intros A B C D H.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert (PG C D A B) by (conclude_def PG ).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_PGsymmetric : perm.
