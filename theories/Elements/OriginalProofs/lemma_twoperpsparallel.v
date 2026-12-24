Require Export GeoCoq.Elements.OriginalProofs.lemma_Euclid4.
Require Export GeoCoq.Elements.OriginalProofs.proposition_28C.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_twoperpsparallel : 
   forall A B C D, 
   Per A B C -> Per B C D -> OS A D B C ->
   Par A B C D.
Proof.
intros A B C D H H0 H1.
assert (nCol A B C) by (conclude lemma_rightangleNC).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS B C E /\ Cong C E B C)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Col B C E) by (conclude_def Col ).
assert_diffs.
assert (Per E C D) by (conclude lemma_collinearright).
assert (nCol B C D) by (conclude lemma_rightangleNC).
assert (Out C D D) by (conclude lemma_ray4).
assert (Supp B C D D E) by (conclude_def Supp ).
assert (CongA A B C B C D) by (conclude lemma_Euclid4).
assert (CongA B C D D C E) by (conclude lemma_Euclid4).
assert (RT A B C B C D) by (conclude_def RT ).
assert (Par B A C D) by (conclude proposition_28C).
close.
Qed.

End Euclid.


