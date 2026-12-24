Require Export GeoCoq.Elements.OriginalProofs.lemma_triangletoparallelogram.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGrotate.
Require Export GeoCoq.Elements.OriginalProofs.proposition_35.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_37 :
   forall A B C D,
   Par A D B C ->
   ET A B C D B C.
Proof.
intros A B C D H.
assert (Col A D A) by (conclude_def Col ).
assert (Col A D D) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists E, (PG A E B C /\ Col A D E)) by (conclude lemma_triangletoparallelogram);destruct Tf as [E];spliter.
let Tf:=fresh in
assert (Tf:exists F, (PG D F B C /\ Col A D F)) by (conclude lemma_triangletoparallelogram);destruct Tf as [F];spliter.
assert (nCol C A D) by (forward_using lemma_parallelNC).
assert (Col E A F) by ColR.
assert (EF E B C A F B C D) by (conclude proposition_35).
assert (Cong_3 B E A A C B) by (conclude proposition_34).
assert (Cong_3 B F D D C B) by (conclude proposition_34).
let Tf:=fresh in
assert (Tf:exists M, (BetS E M C /\ BetS B M A)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists m, (BetS F m C /\ BetS B m D)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
assert (Col B M A) by (conclude_def Col ).
assert (Col B m D) by (conclude_def Col ).
assert (Par E B C A) by (conclude_def PG ).
assert (nCol B A E) by (forward_using lemma_parallelNC).
assert (TS E B A C) by (conclude_def TS ).
assert (Par D F B C) by (conclude_def PG ).
assert (nCol B D F) by (forward_using lemma_parallelNC).
assert (TS F B D C) by (conclude_def TS ).
assert (Triangle B E A) by (conclude_def Triangle ).
assert (ET B E A A C B) by (conclude axiom_congruentequal).
assert (ET B E A C B A) by (forward_using axiom_ETpermutation).
assert (ET C B A B E A) by (conclude axiom_ETsymmetric).
assert (ET C B A B A E) by (forward_using axiom_ETpermutation).
assert (Triangle B F D) by (conclude_def Triangle ).
assert (ET B F D D C B) by (conclude axiom_congruentequal).
assert (ET B F D C B D) by (forward_using axiom_ETpermutation).
assert (ET C B D B F D) by (conclude axiom_ETsymmetric).
assert (ET C B D B D F) by (forward_using axiom_ETpermutation).
assert (EF E B C A C B F D) by (forward_using axiom_EFpermutation).
assert (EF C B F D E B C A) by (conclude axiom_EFsymmetric).
assert (EF C B F D C B E A) by (forward_using axiom_EFpermutation).
assert (EF C B E A C B F D) by (conclude axiom_EFsymmetric).
assert (ET C B A C B D) by (conclude axiom_halvesofequals).
assert (ET C B A D B C) by (forward_using axiom_ETpermutation).
assert (ET D B C C B A) by (conclude axiom_ETsymmetric).
assert (ET D B C A B C) by (forward_using axiom_ETpermutation).
assert (ET A B C D B C) by (conclude axiom_ETsymmetric).
close.
Qed.

End Euclid.