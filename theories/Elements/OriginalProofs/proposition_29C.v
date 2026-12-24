Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_29C : 
   forall B D E G H, 
   Par G B H D -> OS B D G H -> BetS E G H ->
   CongA E G B G H D /\ RT B G H G H D.
Proof.
intros B D E G H H0 H1 H2.
assert (nCol G B H) by (forward_using lemma_parallelNC).
assert (~ eq G B).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists A, (BetS B G A /\ Cong G A B G)) by (conclude lemma_extension);destruct Tf as [A];spliter.
assert (Col A B G) by (conclude_def Col ).
assert_diffs.
assert (Par H D A B) by (conclude lemma_collinearparallel).
assert (Par H D G A) by (conclude lemma_collinearparallel).
let Tf:=fresh in
assert (Tf:exists a g h d m, (neq A G /\ neq H D /\ Col A G a /\ Col A G g /\ neq a g /\ Col H D h /\ Col H D d /\ neq h d /\ ~ Meet A G H D /\ BetS a m d /\ BetS h m g)) by (conclude_def Par );destruct Tf as [a[g[h[d[m]]]]];spliter.
let Tf:=fresh in
assert (Tf:exists C, (BetS D H C /\ Cong H C D H)) by (conclude lemma_extension);destruct Tf as [C];spliter.
assert (neq C D) by (forward_using lemma_betweennotequal).
assert (Col A G B) by (conclude_def Col ).
assert (Col A B a) by ColR.
assert (Col A B g) by ColR.
assert (Col D H C) by (conclude_def Col ).
assert (Col C D h) by ColR.
assert (Col C D d) by ColR.
assert (~ Meet A B C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists M, (neq A B /\ neq C D /\ Col A B M /\ Col C D M)) by (conclude_def Meet );destruct Tf as [M];spliter.
 assert (Col A G M) by ColR.
 assert (Col H D M) by ColR.
 assert (Meet A G H D) by (conclude_def Meet ).
 contradict.
 }
assert_diffs.
assert_diffs.
assert (Par A B C D) by (conclude_def Par ).
assert (Col G H G) by (conclude_def Col ).
assert (nCol G H B) by (forward_using lemma_parallelNC).
assert (TS B G H A) by (conclude_def TS ).
assert (TS D G H A) by (conclude lemma_planeseparation).
assert ((CongA A G H G H D /\ CongA E G B G H D /\ RT B G H G H D)) by (conclude proposition_29);split_hyps.
close.
Qed.

End Euclid.


