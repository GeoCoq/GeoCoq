Require Export GeoCoq.Axioms.euclidean_area_axioms.
Require Export GeoCoq.Elements.euclid_to_area.
Require Export GeoCoq.Elements.OriginalProofs.lemma_TCreflexive.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma lemma_ETreflexive :
   forall A B C,
   Triangle A B C ->
   ET A B C A B C.
Proof.
intros A B C H.
assert (nCol A B C) by (conclude_def Triangle ).
assert (Cong_3 A B C A B C) by (conclude lemma_TCreflexive).
assert (ET A B C A B C) by (conclude axiom_congruentequal).
close.
Qed.

End Euclid.