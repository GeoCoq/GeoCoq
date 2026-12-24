Require Export GeoCoq.Elements.OriginalProofs.lemma_extension.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_11 : 
   forall A B C, 
   BetS A C B ->
   exists X, Per A C X.
Proof.
intros A B C H.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS A C E /\ Cong C E A C)) by (conclude lemma_extension);destruct Tf as [E];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists F, (equilateral A E F /\ Triangle A E F)) by (conclude proposition_01);destruct Tf as [F];spliter.
assert (Cong E F F A) by (conclude_def equilateral ).
assert (~ eq C F).
 {
 intro.
 assert (Col A C E) by (conclude_def Col ).
 assert (Col A F E) by (conclude cn_equalitysub).
 assert (nCol A E F) by (conclude_def Triangle ).
 contradict.
 }
assert (Per A C F) by (conclude_def Per ).
close.
Qed.

End Euclid.


