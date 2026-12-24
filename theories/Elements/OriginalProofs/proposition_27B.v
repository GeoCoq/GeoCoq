Require Export GeoCoq.Elements.OriginalProofs.proposition_27.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_27B : 
   forall A D E F, 
   CongA A E F E F D -> TS A E F D ->
   Par A E F D.
Proof.
intros A D E F H H0.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists B, (BetS A E B /\ Cong E B A E)) by (conclude lemma_extension);destruct Tf as [B];spliter.
let Tf:=fresh in
assert (Tf:exists C, (BetS D F C /\ Cong F C F D)) by (conclude lemma_extension);destruct Tf as [C];spliter.
assert (Par A B C D) by (conclude proposition_27).
assert (Col D F C) by (conclude_def Col ).
assert (Par A B F D) by (conclude lemma_collinearparallel).
assert (Col A E B) by (conclude_def Col ).
assert (Par F D E A) by (conclude lemma_collinearparallel).
close.
Qed.

End Euclid.


