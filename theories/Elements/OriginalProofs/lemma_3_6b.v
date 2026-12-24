Require Export GeoCoq.Elements.OriginalProofs.lemma_3_5b.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_3_6b : 
   forall A B C D, 
   BetS A B C -> BetS A C D ->
   BetS A B D.
Proof.
intros A B C D H H0.
assert (BetS D B A) by (conclude lemma_3_5b).
close.
Qed.

End Euclid.


