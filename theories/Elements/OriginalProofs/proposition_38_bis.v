Require Export GeoCoq.Elements.OriginalProofs.lemma_triangletoparallelogram.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGrotate.
Require Export GeoCoq.Elements.OriginalProofs.proposition_36_bis.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_38_bis :
   forall A B C D E F P Q,
   Par P Q B C -> Col P Q A -> Col P Q D -> Cong B C E F -> Col B C E -> Col B C F ->
   ET A B C D E F.
Proof.
intros A B C D E F P Q H H0 H1 H2 H3 H4.
let Tf:=fresh in
assert (Tf:exists G, (PG A G B C /\ Col P Q G)) by (conclude lemma_triangletoparallelogram);destruct Tf as [G];spliter.
assert (nCol P B C) by (forward_using lemma_parallelNC).
assert_diffs.
assert (Par P Q E F) by (conclude lemma_collinearparallel2).
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (PG D H F E /\ Col P Q H)) by (conclude lemma_triangletoparallelogram);destruct Tf as [H];spliter.
assert (nCol P Q B) by (forward_using lemma_parallelNC).
assert (Col G A H) by ColR.
assert (Col G A D) by ColR.
assert (EF G B C A H F E D) by (conclude proposition_36_bis).
assert (EF G B C A E F H D) by (forward_using axiom_EFpermutation).
assert (EF E F H D G B C A) by (conclude axiom_EFsymmetric).
assert (EF E F H D C B G A) by (forward_using axiom_EFpermutation).
let Tf:=fresh in
assert (Tf:exists M, (BetS D M F /\ BetS H M E)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
assert (Col D M F) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists m, (BetS A m B /\ BetS G m C)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
assert (Col A m B) by (conclude_def Col ).
assert (Par A G B C) by (conclude_def PG ).
assert (nCol B A G) by (forward_using lemma_parallelNC).
assert (Par D H F E) by (conclude_def PG ).
assert (nCol F D H) by (forward_using lemma_parallelNC).
assert (TS G B A C) by (conclude_def TS ).
assert (TS H F D E) by (conclude_def TS ).
assert (Cong_3 F H D D E F) by (conclude proposition_34).
assert (Triangle F H D) by (conclude_def Triangle ).
assert (ET F H D D E F) by (conclude axiom_congruentequal).
assert (ET F H D E F D) by (forward_using axiom_ETpermutation).
assert (ET E F D F H D) by (conclude axiom_ETsymmetric).
assert (ET E F D F D H) by (forward_using axiom_ETpermutation).
assert (Cong_3 B G A A C B) by (conclude proposition_34).
assert (Triangle B G A) by (conclude_def Triangle ).
assert (ET B G A A C B) by (conclude axiom_congruentequal).
assert (ET B G A C B A) by (forward_using axiom_ETpermutation).
assert (ET C B A B G A) by (conclude axiom_ETsymmetric).
assert (ET C B A B A G) by (forward_using axiom_ETpermutation).
assert (ET E F D C B A) by (conclude axiom_halvesofequals).
assert (ET E F D A B C) by (forward_using axiom_ETpermutation).
assert (ET A B C E F D) by (conclude axiom_ETsymmetric).
assert (ET A B C D E F) by (forward_using axiom_ETpermutation).
close.
Qed.

End Euclid.