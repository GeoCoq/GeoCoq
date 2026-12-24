Require Export GeoCoq.Elements.OriginalProofs.proposition_19.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_20 : 
   forall A B C, 
   Triangle A B C ->
   TG B A A C B C.
Proof.
intros A B C H.
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ eq B A).
 {
 intro.
 assert (Col B A C) by (conclude_def Col ).
 contradict.
 }
assert (~ eq B C).
 {
 intro.
 contradict.
 }
assert (~ eq C A).
 {
 intro.
 assert (Col B C A) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists D, (BetS B A D /\ Cong A D C A)) by (conclude lemma_extension);destruct Tf as [D];spliter.
assert (~ Col A D C).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (~ eq D C).
 {
 intro.
 assert (Col A D C) by (conclude_def Col ).
 contradict.
 }
assert (Triangle A D C) by (conclude_def Triangle ).
assert (isosceles A D C) by (conclude_def isosceles ).
assert (CongA A D C A C D) by (conclude proposition_05).
assert (~ Col A C D).
 {
 intro.
 contradict.
 }
assert (CongA A C D D C A) by (conclude lemma_ABCequalsCBA).
assert (CongA A D C D C A) by (conclude lemma_equalanglestransitive).
assert (~ eq C D).
 {
 intro.
 assert (Col A C D) by (conclude_def Col ).
 contradict.
 }
assert (Out C D D) by (conclude lemma_ray4).
assert (Out C B B) by (conclude lemma_ray4).
assert (LtA A D C D C B) by (conclude_def LtA ).
assert_diffs.
assert (Out D A B) by (conclude lemma_ray4).
assert (Out D C C) by (conclude lemma_ray4).
assert (Out D B B) by (conclude lemma_ray4).
assert (Cong D B D B) by (conclude cn_congruencereflexive).
assert (Cong D C D C) by (conclude cn_congruencereflexive).
assert (Cong B C B C) by (conclude cn_congruencereflexive).
assert (CongA A D C B D C) by (conclude_def CongA ).
assert (LtA B D C D C B) by (conclude lemma_angleorderrespectscongruence2).
assert (~ Col B C D).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (~ Col C D B).
 {
 intro.
 contradict.
 }
assert (CongA C D B B D C) by (conclude lemma_ABCequalsCBA).
assert (CongA B C D D C B) by (conclude lemma_ABCequalsCBA).
assert (LtA C D B D C B) by (conclude lemma_angleorderrespectscongruence2).
assert (LtA C D B B C D) by (conclude lemma_angleorderrespectscongruence).
assert (Triangle B C D) by (conclude_def Triangle ).
assert (Lt B C B D) by (conclude proposition_19).
assert (TG B A A C B C) by (conclude_def TG ).
close.
Qed.

End Euclid.


