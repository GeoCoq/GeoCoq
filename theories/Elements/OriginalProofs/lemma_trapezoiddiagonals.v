Require Export GeoCoq.Elements.OriginalProofs.lemma_diagonalsbisect.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_trapezoiddiagonals : 
   forall A B C D E, 
   PG A B C D -> BetS A E D ->
   exists X, BetS B X D /\ BetS C X E.
Proof.
intros A B C D E H H0.
assert (Par A B C D) by (conclude_def PG ).
assert (Par A D B C) by (conclude_def PG ).
assert (~ Meet A B C D) by (conclude_def Par ).
let Tf:=fresh in
assert (Tf:exists M, (Midpoint A M C /\ Midpoint B M D)) by (conclude lemma_diagonalsbisect);destruct Tf as [M];spliter.
assert (BetS A M C) by (conclude_def Midpoint ).
assert (Cong A M M C) by (conclude_def Midpoint ).
assert (BetS B M D) by (conclude_def Midpoint ).
assert (Cong B M M D) by (conclude_def Midpoint ).
assert (~ Col B D C).
 {
 intro.
 assert (Col A B B) by (conclude_def Col ).
 assert_diffs.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists P, (BetS B E P /\ BetS C D P)) by (conclude postulate_Euclid5);destruct Tf as [P];spliter.
assert (~ Col B P C).
 {
 intro.
 assert (Col C D B) by ColR.
 assert (Col A B B) by (conclude_def Col ).
 assert_diffs.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists H', (BetS B H' D /\ BetS C H' E)) by (conclude postulate_Pasch_inner);destruct Tf as [H'];spliter.
close.
Qed.

End Euclid.

