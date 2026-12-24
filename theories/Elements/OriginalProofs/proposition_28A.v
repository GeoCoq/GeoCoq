Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_27.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_28A : 
   forall A B C D E G H, 
   BetS A G B -> BetS C H D -> BetS E G H -> CongA E G B G H D -> OS B D G H ->
   Par A B C D.
Proof.
intros A B C D E G H H0 H1 H2 H3 H4.
assert (nCol E G B) by (conclude_def CongA ).
assert (Col G H G) by (conclude_def Col ).
assert (~ Col G H A).
 {
 intro.
 assert (Col E G B) by ColR.
 contradict.
 }
assert (TS A G H B) by (conclude_def TS ).
assert (CongA E G B A G H) by (conclude proposition_15a).
assert (CongA A G H G H D) by (conclude lemma_equalanglestransitive).
assert (TS D G H A) by (conclude lemma_planeseparation).
assert (Par A B C D) by (conclude proposition_27).
close.
Qed.

End Euclid.


