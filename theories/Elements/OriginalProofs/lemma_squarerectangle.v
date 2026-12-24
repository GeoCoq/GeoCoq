Require Export GeoCoq.Elements.OriginalProofs.lemma_squareparallelogram.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGrectangle.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax1 : euclidean_euclidean ERC}.

Lemma lemma_squarerectangle : 
   forall A B C D, 
   SQ A B C D ->
   RE A B C D.
Proof.
intros A B C D H.
assert (PG A B C D) by (conclude lemma_squareparallelogram).
assert (Per D A B) by (conclude_def SQ ).
assert (RE A B C D) by (conclude lemma_PGrectangle).
close.
Qed.

End Euclid.


