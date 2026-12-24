Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paralleldef2B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_parallelPasch : 
   forall A B C D E, 
   PG A B C D -> BetS A D E ->
   exists X, BetS B X E /\ BetS C X D.
Proof.
intros A B C D E H H0.
assert (Par A B C D) by (conclude_def PG ).
assert (Par A D B C) by (conclude_def PG ).
assert (TP C D A B) by (conclude lemma_paralleldef2B).
assert (OS A B C D) by (conclude_def TP ).
assert (Col A D D) by (conclude_def Col ).
assert (Col A D E) by (conclude_def Col ).
assert (Col E D D) by ColR.
assert (Col C D D) by (conclude_def Col ).
assert (nCol C D A) by (forward_using lemma_parallelNC).
assert (TS A C D E) by (conclude_def TS ).
assert (TS B C D E) by (conclude lemma_planeseparation).
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS B H E /\ Col C D H /\ nCol C D B)) by (conclude_def TS );destruct Tf as [H];spliter.
assert (~ Meet A D B C) by (conclude_def Par ).
assert (~ Meet E D C B).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists p, (neq E D /\ neq C B /\ Col E D p /\ Col C B p)) by (conclude_def Meet );destruct Tf as [p];spliter.
 assert (Col A D p) by ColR.
 assert_diffs.
 assert (Meet A D B C) by (conclude_def Meet ).
 contradict.
 }
assert (neq E D) by (forward_using lemma_betweennotequal).
assert (neq B C) by (conclude_def Par ).
assert_diffs.
assert (Col C C B) by ColR.
assert_diffs.
assert_diffs.
assert (BetS D H C) by (conclude lemma_collinearbetween).
close.
Qed.

End Euclid.


