Require Export GeoCoq.Elements.OriginalProofs.lemma_diagonalsmeet.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29B.
Require Export GeoCoq.Elements.OriginalProofs.proposition_26A.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_34 : 
   forall A B C D, 
   PG A C D B ->
   Cong A B C D /\ Cong A C B D /\ CongA C A B B D C /\ CongA A B D D C A /\ Cong_3 C A B B D C.
Proof.
intros A B C D H.
assert ((Par A C D B /\ Par A B C D)) by (conclude_def PG );split_hyps.
let Tf:=fresh in
assert (Tf:exists M, (BetS A M D /\ BetS C M B)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
assert (Col B M C) by (conclude_def Col ).
assert (~ Meet A B C D) by (conclude_def Par ).
assert (~ Col B C A).
 {
 intro.
 assert (Col C D C) by (conclude_def Col ).
 assert_diffs.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (TS A B C D) by (conclude_def TS ).
assert (CongA A B C B C D) by (conclude proposition_29B).
assert (~ Col B C D).
 {
 intro.
 assert (Col A B B) by (conclude_def Col ).
 assert_diffs.
 assert (Meet A B C D) by (conclude_def Meet ).
 assert (~ Meet A B C D) by (conclude_def Par ).
 contradict.
 }
assert (CongA B C D D C B) by (conclude lemma_ABCequalsCBA).
assert (CongA A B C D C B) by (conclude lemma_equalanglestransitive).
assert (nCol C B A).
 {
 assert (nCol B C A) by auto.
 Perm.
 }
assert (TS A C B D) by (conclude_def TS ).
assert (CongA A C B C B D) by (conclude proposition_29B).
assert (CongA B C A A C B) by (conclude lemma_ABCequalsCBA).
assert (CongA B C A C B D) by (conclude lemma_equalanglestransitive).
assert (Triangle A B C) by (conclude_def Triangle ).
assert (nCol D C B) by (conclude lemma_equalanglesNC).
assert (Triangle D C B) by (conclude_def Triangle ).
assert (Cong B C C B) by (conclude cn_equalityreverse).
assert ((Cong A B D C /\ Cong A C D B /\ CongA B A C C D B)) by (conclude proposition_26A);split_hyps.
assert (Cong C B B C) by (conclude cn_equalityreverse).
assert (Cong_3 C A B B D C) by (conclude_def Cong_3 ).
assert (Cong A D D A) by (conclude cn_equalityreverse).
assert (neq C D) by (forward_using lemma_angledistinct).
assert (neq B A) by (forward_using lemma_angledistinct).
assert (neq D B) by (forward_using lemma_angledistinct).
assert_diffs.
assert (Out C A A) by (conclude lemma_ray4).
assert (Out C D D) by (conclude lemma_ray4).
assert (Out B A A) by (conclude lemma_ray4).
assert (Out B D D) by (conclude lemma_ray4).
assert (~ Col A B D).
 {
 intro.
 assert (Col C D D) by (conclude_def Col ).
 assert_diffs.
 assert_diffs.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (CongA A B D D C A) by (conclude_def CongA ).
close.
Qed.

End Euclid.


