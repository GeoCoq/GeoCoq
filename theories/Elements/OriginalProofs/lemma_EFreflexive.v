Require Export GeoCoq.Axioms.euclidean_area_axioms.
Require Export GeoCoq.Elements.euclid_to_area.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Export GeoCoq.Elements.OriginalProofs.lemma_TCreflexive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma lemma_EFreflexive : 
   forall a b c d p, 
   BetS a p c -> BetS b p d -> nCol a b c ->
   EF a b c d a b c d.
Proof.
intros a b c d p H H0 H1.
assert (~ Col a c d).
 {
 intro.
 assert (Col a b c) by ColR.
 contradict.
 }
assert (Triangle a c d) by (conclude_def Triangle ).
assert (Triangle a c b) by (conclude_def Triangle ).
assert (Cong_3 a c d a c d) by (conclude lemma_TCreflexive).
assert (Cong_3 a c b a c b) by (conclude lemma_TCreflexive).
assert (ET a c d a c d) by (conclude axiom_congruentequal).
assert (ET a c b a c b) by (conclude axiom_congruentequal).
assert (Col a c p) by (conclude_def Col ).
assert (TS b a c d) by (conclude_def TS ).
assert (EF a b c d a b c d) by (conclude axiom_paste3).
close.
Qed.

End Euclid.