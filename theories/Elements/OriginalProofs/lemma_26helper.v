Require Export GeoCoq.Elements.OriginalProofs.proposition_16.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angletrichotomy.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_26helper : 
   forall A B C D E F, 
   Triangle A B C -> CongA A B C D E F -> CongA B C A E F D -> Cong A B D E ->
   ~ Lt E F B C.
Proof.
intros A B C D E F H H0 H1 H2.
assert (nCol A B C) by (conclude_def Triangle ).
assert (CongA A B C A B C) by (conclude lemma_equalanglesreflexive).
assert (~ Lt E F B C).
 {
 intro.
 rename_H H;let Tf:=fresh in
 assert (Tf:exists H, (BetS B H C /\ Cong B H E F)) by (conclude_def Lt );destruct Tf as [H];spliter.
 assert (CongA A B C A B C) by (conclude lemma_equalanglesreflexive).
 assert_diffs.
 assert (Out B A A) by (conclude lemma_ray4).
 assert (Out B C H) by (conclude lemma_ray4).
 assert (CongA A B C A B H) by (conclude lemma_equalangleshelper).
 assert (CongA A B H D E F) by (conclude lemma_equalanglestransitive).
 assert ((Cong A H D F /\ CongA B A H E D F /\ CongA B H A E F D)) by (conclude proposition_04);split_hyps.
 assert (~ Col A C H).
  {
  intro.
  assert (Col A B C) by ColR.
  contradict.
  }
 assert (Triangle A C H) by (conclude_def Triangle ).
 assert (LtA H C A A H B) by (conclude proposition_16).
 assert (Out C B H) by (conclude lemma_ray4).
 assert (Out C A A) by (conclude lemma_ray4).
 assert (~ Col B C A).
  {
  intro.
  contradict.
  }
 assert (CongA B C A B C A) by (conclude lemma_equalanglesreflexive).
 assert (CongA B C A H C A) by (conclude lemma_equalangleshelper).
 assert (LtA B C A A H B) by (conclude lemma_angleorderrespectscongruence2).
 assert (LtA E F D A H B) by (conclude lemma_angleorderrespectscongruence2).
 assert (~ Col A H B).
  {
  intro.
  assert (Col A B C) by ColR.
  contradict.
  }
 assert (CongA A H B B H A) by (conclude lemma_ABCequalsCBA).
 assert (CongA A H B E F D) by (conclude lemma_equalanglestransitive).
 assert (LtA A H B A H B) by (conclude lemma_angleorderrespectscongruence2).
 assert (~ LtA A H B A H B) by (conclude lemma_angletrichotomy).
 contradict.
 }
close.
Qed.

End Euclid.


