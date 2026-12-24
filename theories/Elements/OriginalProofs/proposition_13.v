Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesreflexive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_13 : 
   forall A B C D, 
   BetS D B C -> nCol A B C ->
   RT C B A A B D.
Proof.
intros A B C D H H0.
assert_diffs.
assert (Out B A A) by (conclude lemma_ray4).
assert (Supp C B A A D) by (conclude_def Supp ).
assert (nCol D B A) by nColR.
assert (CongA A B D A B D) by (conclude lemma_equalanglesreflexive).
assert (CongA C B A C B A) by (conclude lemma_equalanglesreflexive).
assert (RT C B A A B D) by (conclude_def RT ).
close.
Qed.

End Euclid.