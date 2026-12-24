Require Export GeoCoq.Elements.OriginalProofs.lemma_crisscross.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_30helper : 
   forall A B E F G H, 
   Par A B E F -> BetS A G B -> BetS E H F -> ~ CR A F G H ->
   CR A E G H.
Proof.
intros A B E F G H H0 H1 H2 H3.
assert (Col A G B) by (conclude_def Col ).
assert (Col E H F) by (conclude_def Col ).
assert_diffs.
assert (Par A B H E) by (conclude lemma_collinearparallel).
assert (Par A B H F) by (conclude lemma_collinearparallel).
assert (Par H F G A) by (conclude lemma_collinearparallel).
assert (CR A H F G) by (conclude lemma_crisscross).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M H /\ BetS F M G)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (nCol A E F) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists p, (BetS A p E /\ BetS F M p)) by (conclude postulate_Pasch_outer);destruct Tf as [p];spliter.
assert (nCol A G H) by (forward_using lemma_parallelNC).
assert (Col p G F) by ColR.
assert (~ Meet A B H E) by (conclude_def Par ).
assert (BetS G p F) by (conclude lemma_collinearbetween).
assert (BetS M p G) by (conclude lemma_3_6a).
assert (nCol A G H) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists m, (BetS G m H /\ BetS A p m)) by (conclude postulate_Pasch_outer);destruct Tf as [m];spliter.
assert (Col A p m) by (conclude_def Col ).
assert (Col A p E) by (conclude_def Col ).
assert (Col p m E) by ColR.
assert (Col m E A) by ColR.
assert (Par H F B G) by (conclude lemma_collinearparallel).
assert (~ Meet G B F H) by (conclude_def Par ).
assert (BetS A m E) by (conclude lemma_collinearbetween).
assert (CR A E G H) by (conclude_def CR ).
close.
Qed.

End Euclid.


