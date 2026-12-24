Require Export GeoCoq.Elements.OriginalProofs.proposition_05.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_supplements.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_05b : 
   forall A B C F G, 
   isosceles A B C -> BetS A B F -> BetS A C G ->
   CongA C B F B C G.
Proof.
intros A B C F G H H0 H1.
assert (CongA A B C A C B) by (conclude proposition_05).
assert (nCol A C B) by (conclude lemma_equalanglesNC).
assert (~ eq B C).
 {
 intro.
 assert (Col A B C) by (conclude_def Col ).
 contradict.
 }
assert (Out B C C) by (conclude lemma_ray4).
assert (Supp A B C C F) by (conclude_def Supp ).
assert (Out C B B) by (conclude lemma_ray4).
assert (Supp A C B B G) by (conclude_def Supp ).
assert (CongA C B F B C G) by (conclude lemma_supplements).
close.
Qed.

End Euclid.


