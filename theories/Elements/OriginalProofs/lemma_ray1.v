Require Export GeoCoq.Elements.OriginalProofs.lemma_ray.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_ray1 : 
   forall A B P, 
   Out A B P ->
   (BetS A P B \/ eq B P \/ BetS A B P).
Proof.
intros A B P H.
assert (~ ~ (BetS A P B \/ eq B P \/ BetS A B P)).
 {
 intro.
 assert (neq P B) by (unfold neq, eq in *; intuition congruence).
 assert (BetS A B P) by (conclude lemma_ray).
 contradict.
 }
close.
Qed.

End Euclid.


