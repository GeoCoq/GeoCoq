Require Export GeoCoq.Elements.OriginalProofs.lemma_8_2.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_squareflip : 
   forall A B C D, 
   SQ A B C D ->
   SQ B A D C.
Proof.
intros A B C D H.
assert ((Cong A B C D /\ Cong A B B C /\ Cong A B D A /\ Per D A B /\ Per A B C /\ Per B C D /\ Per C D A)) by (conclude_def SQ );split_hyps.
assert (SQ B A D C) by (conclude_def SQ ).
close.
Qed.

End Euclid.


