Require Export GeoCoq.Elements.OriginalProofs.lemma_26helper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_trichotomy1.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_26B : 
   forall A B C D E F, 
   Triangle A B C -> Triangle D E F -> CongA A B C D E F -> CongA B C A E F D -> Cong A B D E ->
   Cong B C E F /\ Cong A C D F /\ CongA B A C E D F.
Proof.
intros A B C D E F H H0 H1 H2 H3.
assert (~ Lt E F B C) by (conclude lemma_26helper).
assert (~ Lt B C E F) by (conclude lemma_26helper).
assert (~ eq B C).
 {
 intro.
 assert (nCol A B C) by (conclude_def Triangle ).
 contradict.
 }
assert (~ eq E F).
 {
 intro.
 assert (nCol D E F) by (conclude_def Triangle ).
 contradict.
 }
assert (Cong B C E F) by (conclude lemma_trichotomy1).
assert ((Cong A C D F /\ CongA B A C E D F /\ CongA B C A E F D)) by (conclude proposition_04);split_hyps.
close.
Qed.

End Euclid.


