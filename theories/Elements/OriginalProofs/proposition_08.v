Require Export GeoCoq.Elements.OriginalProofs.lemma_inequalitysymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ray4.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_congruenceflip.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_08 : 
   forall A B C D E F, 
   Triangle A B C -> Triangle D E F -> Cong A B D E -> Cong A C D F -> Cong B C E F ->
   CongA B A C E D F /\ CongA C B A F E D /\ CongA A C B D F E.
Proof.
intros A B C D E F H H0 H1 H2 H3.
assert (nCol A B C) by (conclude_def Triangle ).
assert (nCol D E F) by (conclude_def Triangle ).
assert (~ eq A B).
 {
 intro.
 contradict.
 }
assert (~ eq B C).
 {
 intro.
 contradict.
 }
assert (~ eq D E).
 {
 intro.
 contradict.
 }
assert (~ eq A C).
 {
 intro.
 contradict.
 }
assert (~ eq D F).
 {
 intro.
 contradict.
 }
assert (~ eq E F).
 {
 intro.
 contradict.
 }
assert (Out D E E) by (conclude lemma_ray4).
assert (Out D F F) by (conclude lemma_ray4).
assert (Out A B B) by (conclude lemma_ray4).
assert (Out A C C) by (conclude lemma_ray4).
assert (~ Col B A C).
 {
 intro.
 contradict.
 }
assert (CongA B A C E D F) by (conclude_def CongA ).
assert (Out E F F) by (conclude lemma_ray4).
assert (Out E D D) by (conclude lemma_ray4).
assert (Out B C C) by (conclude lemma_ray4).
assert (Out B A A) by (conclude lemma_ray4).
assert (~ Col C B A).
 {
 intro.
 contradict.
 }
assert (CongA C B A F E D) by (conclude_def CongA ).
assert (Out F D D) by (conclude lemma_ray4).
assert (Out F E E) by (conclude lemma_ray4).
assert (Out C A A) by (conclude lemma_ray4).
assert (Out C B B) by (conclude lemma_ray4).
assert (~ Col A C B).
 {
 intro.
 contradict.
 }
assert (CongA A C B D F E) by (conclude_def CongA ).
close.
Qed.

End Euclid.


