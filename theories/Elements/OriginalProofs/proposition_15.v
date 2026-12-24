Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.lemma_supplements.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglestransitive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_15 : 
   forall A B C D E, 
   BetS A E B -> BetS C E D -> nCol A E C ->
   CongA A E C D E B /\ CongA C E B A E D.
Proof.
intros A B C D E H H0 H1.
assert (~ Col B E D).
 {
 intro.
 assert (Col A E C) by ColR.
 contradict.
 }
assert_diffs.
assert (Out E D D) by (conclude lemma_ray4).
assert (Out E B B) by (conclude lemma_ray4).
assert (Supp B E D D A) by (conclude_def Supp ).
assert (Supp D E B B C) by (conclude_def Supp ).
assert (~ Col A E D).
 {
 intro.
 assert (Col A E C) by ColR.
 contradict.
 }
assert (CongA B E D D E B) by (conclude lemma_ABCequalsCBA).
assert (CongA D E A B E C) by (conclude lemma_supplements).
assert (~ Col B E C).
 {
 intro.
 assert (Col A E C) by ColR.
 contradict.
 }
assert (CongA B E C C E B) by (conclude lemma_ABCequalsCBA).
assert (CongA D E A C E B) by (conclude lemma_equalanglestransitive).
assert (CongA A E D D E A) by (conclude lemma_ABCequalsCBA).
assert (CongA A E D C E B) by (conclude lemma_equalanglestransitive).
assert (~ eq E C).
 {
 intro.
 contradict.
 }
assert (Out E C C) by (conclude lemma_ray4).
assert (Supp B E C C A) by (conclude_def Supp ).
assert (Supp C E B B D) by (conclude_def Supp ).
assert (~ Col A E C).
 {
 intro.
 contradict.
 }
assert (CongA B E C C E B) by (conclude lemma_ABCequalsCBA).
assert (CongA C E A B E D) by (conclude lemma_supplements).
assert (~ Col B E D).
 {
 intro.
 contradict.
 }
assert (CongA B E D D E B) by (conclude lemma_ABCequalsCBA).
assert (CongA C E A D E B) by (conclude lemma_equalanglestransitive).
assert (CongA A E C C E A) by (conclude lemma_ABCequalsCBA).
assert (CongA A E C D E B) by (conclude lemma_equalanglestransitive).
close.
Qed.

Lemma proposition_15a :
 forall A B C D E : Point,
       BetS A E B ->
       BetS C E D -> nCol A E C -> CongA A E C D E B.
Proof.
intros A B C D E H H0 H1.
apply (proposition_15 A B C D E);assumption.
Qed.

Lemma proposition_15b :
 forall A B C D E : Point,
       BetS A E B ->
       BetS C E D -> nCol A E C ->
       CongA C E B A E D.
Proof.
intros A B C D E H H0 H1.
apply (proposition_15 A B C D E);assumption.
Qed.

End Euclid.


