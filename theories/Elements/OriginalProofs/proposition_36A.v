Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel2.
Require Export GeoCoq.Elements.OriginalProofs.proposition_33.
Require Export GeoCoq.Elements.OriginalProofs.proposition_35.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGsymmetric.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_36A :
   forall A B C D E F G H M,
   PG A B C D -> PG E F G H -> Col A D E -> Col A D H -> Col B C F -> Col B C G -> Cong B C F G -> BetS B M H -> BetS C M E ->
   EF A B C D E F G H.
Proof.
intros A B C D E F G H M H0 H1 H2 H3 H4 H5 H6 H7 H8.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert ((Par E F G H /\ Par E H F G)) by (conclude_def PG );split_hyps.
assert (nCol A C D) by (forward_using lemma_parallelNC).
assert (Cong A D B C) by (forward_using proposition_34).
assert (Cong E H F G) by (forward_using proposition_34).
assert (Cong B C E H) by (conclude lemma_congruencetransitive).
assert (nCol A B C) by (forward_using lemma_parallelNC).
assert_diffs.
assert (Par B C E H) by (conclude lemma_collinearparallel2).
assert ((Par B E C H /\ Cong B E C H)) by (conclude proposition_33);split_hyps.
assert (PG E B C H) by (conclude_def PG ).
assert (EF A B C D E B C H) by (conclude proposition_35).
assert (nCol A B C) by (forward_using lemma_parallelNC).
assert (Col G F C) by ColR.
assert (Col G F B) by ColR.
assert (EF G H E F C H E B) by (conclude proposition_35).
assert (EF G H E F E B C H) by (forward_using axiom_EFpermutation).
assert (EF E B C H G H E F) by (conclude axiom_EFsymmetric).
assert (EF A B C D G H E F) by (conclude axiom_EFtransitive).
assert (EF A B C D E F G H) by (forward_using axiom_EFpermutation).
close.
Qed.

End Euclid.