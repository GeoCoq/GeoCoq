Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearright.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_supplementofright : 
   forall A B C D F, 
   Supp A B C D F -> Per A B C ->
   Per F B D /\ Per D B F.
Proof.
intros A B C D F H H0.
assert ((Out B C D /\ BetS A B F)) by (conclude_def Supp );split_hyps.
assert (Col A B F) by (conclude_def Col ).
assert (neq F B) by (forward_using lemma_betweennotequal).
assert_diffs.
assert_diffs.
assert (Per F B C) by (conclude lemma_collinearright).
assert (Per F B D) by (conclude lemma_8_3).
close.
Qed.

End Euclid.


