Require Export GeoCoq.Elements.OriginalProofs.lemma_3_7a.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_3_7b : 
   forall A B C D, 
   BetS A B C -> BetS B C D ->
   BetS A B D.
Proof.
intros A B C D H H0.
assert (BetS D B A) by (conclude lemma_3_7a).
close.
Qed.

End Euclid.


