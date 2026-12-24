Require Export GeoCoq.Elements.OriginalProofs.lemma_angletrichotomy.
Require Export GeoCoq.Elements.OriginalProofs.proposition_18.
Require Export GeoCoq.Elements.OriginalProofs.lemma_trichotomy1.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_19 : 
   forall A B C, 
   Triangle A B C -> LtA B C A A B C ->
   Lt A B A C.
Proof.
intros A B C H H0.
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ Cong A C A B).
 {
 intro.
 assert (isosceles A B C) by (conclude_def isosceles ).
 assert (CongA A B C A C B) by (conclude proposition_05).
 assert (CongA B C A A C B) by (conclude lemma_ABCequalsCBA).
 assert (CongA B C A A B C) by (conclude lemma_equalanglestransitive).
 assert (LtA B C A B C A) by (conclude lemma_angleorderrespectscongruence).
 assert (~ LtA B C A B C A) by (conclude lemma_angletrichotomy).
 contradict.
 }
assert (~ Lt A C A B).
 {
 intro.
 assert (Triangle A C B) by (conclude_def Triangle ).
 assert (LtA C B A A C B) by (conclude proposition_18).
 assert (CongA A B C C B A) by (conclude lemma_ABCequalsCBA).
 assert (LtA A B C A C B) by (conclude lemma_angleorderrespectscongruence2).
 assert (CongA B C A A C B) by (conclude lemma_ABCequalsCBA).
 assert (LtA A B C B C A) by (conclude lemma_angleorderrespectscongruence).
 assert (~ LtA A B C B C A) by (conclude lemma_angletrichotomy).
 contradict.
 }
assert (CongA A B C A B C) by (conclude lemma_equalanglesreflexive).
assert (~ ~ Lt A B A C).
 {
 intro.
 assert_diffs.
 assert (Cong A C A B) by (perm_apply lemma_trichotomy1).
 contradict.
 }
close.
Qed.

End Euclid.


