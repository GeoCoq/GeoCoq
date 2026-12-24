Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crisscross.
Require Export GeoCoq.Elements.OriginalProofs.proposition_33.
Require Export GeoCoq.Elements.OriginalProofs.proposition_35_bis.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_36_bis :
   forall A B C D E F G H,
   PG A B C D -> PG E F G H -> Col A D E -> Col A D H -> Col B C F -> Col B C G -> Cong B C F G ->
   EF A B C D E F G H.
Proof.
intros A B C D E F G H.
intros H0 H1 H2 H3 H4 H5 H6.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert ((Par E F G H /\ Par E H F G)) by (conclude_def PG );split_hyps.
assert (nCol E H G) by (forward_using lemma_parallelNC).
assert (nCol A B C) by (forward_using lemma_parallelNC).
assert (Cong F G E H) by (forward_using proposition_34).
assert (Cong B C E H) by (conclude lemma_congruencetransitive).
assert_diffs.
assert (Par B C E H) by (conclude lemma_collinearparallel2).
assert (Par E H B C) by (Perm).
assert (~ ~ (CR E C B H \/ CR E B H C)).
 {
 intro.
 assert (CR E C B H) by (conclude lemma_crisscross).
 contradict.
 }
assert (EF A B C D E F G H).
by cases on (CR E C B H \/ CR E B H C).
{
 let Tf:=fresh in
 assert (Tf:exists M, (BetS E M C /\ BetS B M H)) by (conclude_def CR );destruct Tf as [M];spliter.
 assert ((Par E B H C /\ Cong E B H C)) by (conclude proposition_33);split_hyps.
 assert (PG E B C H) by (conclude_def PG ).
 assert (EF A B C D E B C H) by (conclude proposition_35_bis).
 assert (Col G F C) by ColR.
 assert (Col G F B) by ColR.
 assert (Par E F G H) by (conclude_def PG ).
 assert (PG G H E F) by (conclude_def PG ).
 assert (PG C H E B) by (conclude_def PG ).
 assert (EF G H E F C H E B) by (conclude proposition_35_bis).
 assert (EF G H E F E B C H) by (forward_using axiom_EFpermutation).
 assert (EF E B C H G H E F) by (conclude axiom_EFsymmetric).
 assert (EF A B C D G H E F) by (conclude axiom_EFtransitive).
 assert (EF A B C D E F G H) by (forward_using axiom_EFpermutation).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists M, (BetS E M B /\ BetS H M C)) by (conclude_def CR );destruct Tf as [M];spliter.
 assert ((Par H B E C /\ Cong H B E C)) by (conclude proposition_33);split_hyps.
 assert (PG H B C E) by (conclude_def PG ).
 assert (EF A B C D H B C E) by (conclude proposition_35_bis).
 assert (Col F G C) by ColR.
 assert (Col B G F) by ColR.
 assert (PG F E H G) by (conclude_def PG ).
 assert (PG C E H B) by (conclude_def PG ).
 assert (EF F E H G C E H B) by (conclude proposition_35_bis).
 assert (EF F E H G H B C E) by (forward_using axiom_EFpermutation).
 assert (EF H B C E F E H G) by (conclude axiom_EFsymmetric).
 assert (EF A B C D F E H G) by (conclude axiom_EFtransitive).
 assert (EF A B C D E F G H) by (forward_using axiom_EFpermutation).
 close.
 }
close.
Qed.

End Euclid.