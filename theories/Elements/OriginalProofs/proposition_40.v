Require Export GeoCoq.Elements.OriginalProofs.proposition_31short.
Require Export GeoCoq.Elements.OriginalProofs.proposition_38.
Require Export GeoCoq.Elements.OriginalProofs.proposition_39.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_40 :
   forall A B C D E H,
   Cong B C H E -> ET A B C D H E -> Triangle A B C -> Triangle D H E -> Col B C H -> Col B C E -> OS A D B C -> neq A D ->
   Par A D B C.
Proof.
intros A B C D E H H0 H1 H2 H3 H4 H5 H6 H7.
assert (nCol D H E) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists R, (BetS E H R /\ Cong H R E H)) by (conclude lemma_extension);destruct Tf as [R];spliter.
assert (Col R H E) by (conclude_def Col ).
assert (Col H E E) by (conclude_def Col ).
assert (nCol R E D) by nColR.
let Tf:=fresh in
assert (Tf:exists P Q M, (BetS P D Q /\ CongA P D H D H E /\ Par P Q R E /\ BetS P M E /\ BetS D M H)) by (conclude proposition_31short);destruct Tf as [P[Q[M]]];spliter.
assert (Par P Q H E) by (conclude lemma_collinearparallel).
assert (Col P D Q) by (conclude_def Col ).
assert (nCol A B C) by (conclude_def Triangle ).
assert (Col H E B) by ColR.
assert (Col H E C) by ColR.
assert (ET D H E D B C) by (conclude proposition_38).
assert (ET A B C D B C) by (conclude axiom_ETtransitive).
assert (nCol D B C) by nColR.
assert (Triangle D B C) by (conclude_def Triangle ).
assert (Par A D B C) by (conclude proposition_39).
close.
Qed.

End Euclid.