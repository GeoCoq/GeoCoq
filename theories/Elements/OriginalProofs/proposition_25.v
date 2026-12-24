Require Export GeoCoq.Elements.OriginalProofs.proposition_24.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angletrichotomy2.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma proposition_25 : 
   forall A B C D E F, 
   Triangle A B C -> Triangle D E F -> Cong A B D E -> Cong A C D F -> Lt E F B C ->
   LtA E D F B A C.
Proof.
intros A B C D E F H H0 H1 H2 H3.
assert (~ LtA B A C E D F).
 {
 intro.
 assert (Lt B C E F) by (conclude proposition_24).
 assert (~ Lt E F B C) by (conclude lemma_trichotomy2).
 contradict.
 }
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ Col B A C).
 {
 intro.
 contradict.
 }
assert (nCol D E F) by (conclude_def Triangle ).
assert (~ Col E D F).
 {
 intro.
 contradict.
 }
assert (~ CongA E D F B A C).
 {
 intro.
 assert (Cong B C E F) by (conclude proposition_04).
 assert (Lt B C B C) by (conclude lemma_lessthancongruence2).
 assert (~ Lt B C B C) by (conclude lemma_trichotomy2).
 contradict.
 }
assert (LtA E D F B A C) by (conclude lemma_angletrichotomy2).
close.
Qed.

End Euclid.
