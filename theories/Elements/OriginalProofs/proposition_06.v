Require Export GeoCoq.Elements.OriginalProofs.proposition_06a.
Require Export GeoCoq.Elements.OriginalProofs.lemma_trichotomy1.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_06 : 
   forall A B C, 
   Triangle A B C -> CongA A B C A C B ->
   Cong A B A C.
Proof.
intros A B C H H0.
assert (~ Lt A C A B) by (conclude proposition_06a).
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ Col A C B).
 {
 intro.
 contradict.
 }
assert (Triangle A C B) by (conclude_def Triangle ).
assert (~ Lt A B A C) by (conclude proposition_06a).
assert_diffs.
assert (Cong A B A C) by (conclude lemma_trichotomy1).
close.
Qed.

End Euclid.


