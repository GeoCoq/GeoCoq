Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear5.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_NChelper : 
   forall A B C P Q, 
   nCol A B C -> Col A B P -> Col A B Q -> neq P Q ->
   nCol P Q C.
Proof.
intros A B C P Q H H0 H1 H2.
assert (~ eq A B).
 {
 intro.
 contradict.
 }
assert (~ Col P Q C).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
close.
Qed.

End Euclid.


