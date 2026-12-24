Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.proposition_04.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_05 : 
   forall A B C, 
   isosceles A B C ->
   CongA A B C A C B.
Proof.
intros A B C H.
assert ((Triangle A B C /\ Cong A B A C)) by (conclude_def isosceles );split_hyps.
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ Col C A B).
 {
 intro.
 contradict.
 }
assert (CongA C A B B A C) by (conclude lemma_ABCequalsCBA).
assert ((Cong C B B C /\ CongA A C B A B C /\ CongA A B C A C B)) by (conclude proposition_04);split_hyps.
close.
Qed.

End Euclid.


