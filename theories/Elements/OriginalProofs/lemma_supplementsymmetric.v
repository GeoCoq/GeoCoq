Require Export GeoCoq.Elements.OriginalProofs.lemma_ray5.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_supplementsymmetric : 
   forall A B C D E, 
   Supp A B C E D ->
   Supp D B E C A.
Proof.
intros A B C D E H.
assert ((Out B C E /\ BetS A B D)) by (conclude_def Supp );split_hyps.
assert (Out B E C) by (conclude lemma_ray5).
assert (Supp D B E C A) by (conclude_def Supp ).
close.
Qed.

End Euclid.


