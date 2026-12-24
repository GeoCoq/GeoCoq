Require Export GeoCoq.Elements.OriginalProofs.euclidean_tactics.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_3_6a : 
   forall A B C D, 
   BetS A B C -> BetS A C D ->
   BetS B C D.
Proof.
intros A B C D H H0.
assert (BetS D C B) by (conclude axiom_innertransitivity).
close.
Qed.

End Euclid.

