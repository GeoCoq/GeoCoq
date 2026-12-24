Require Export GeoCoq.Elements.OriginalProofs.proposition_47B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_squareflip.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_47 : 
   forall A B C D E F G H K, 
   Triangle A B C -> Per B A C -> SQ A B F G -> TS G B A C -> SQ A C K H -> TS H C A B -> SQ B C E D -> TS D C B A ->
   exists X Y, PG B X Y D /\ BetS B X C /\ PG X C E Y /\ BetS D Y E /\ EF A B F G B X Y D /\ EF A C K H X C E Y.
Proof.
intros A B C D E F G H K H0 H1 H2 H3 H4 H5 H6 H7.
let Tf:=fresh in
assert (Tf:exists M L, (PG B M L D /\ BetS B M C /\ PG M C E L /\ BetS D L E /\ BetS L M A /\ Per D L A /\ EF A B F G B M L D)) by (conclude proposition_47B);destruct Tf as [M[L]];spliter.
assert (nCol A B C) by (conclude_def Triangle ).
assert (Triangle A C B) by (conclude_def Triangle ).
assert (SQ C B D E) by (conclude lemma_squareflip).
assert (PG B C E D) by (conclude lemma_squareparallelogram).
assert (Par B C E D) by (conclude_def PG ).
assert (TP B C E D) by (conclude lemma_paralleldef2B).
assert (OS E D B C) by (conclude_def TP ).
assert (TS E B C A) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists m l, (PG C m l E /\ BetS C m B /\ PG m B D l /\ BetS E l D /\ BetS l m A /\ Per E l A /\ EF A C K H C m l E)) by (conclude proposition_47B);destruct Tf as [m[l]];spliter.
assert (Col E l D) by (conclude_def Col ).
assert (Col D L E) by (conclude_def Col ).
assert (Col E l L) by ColR.
assert_diffs.
assert (Per E L A) by (conclude lemma_collinearright).
assert (eq l L) by (conclude lemma_droppedperpendicularunique).
assert (BetS L m A) by (conclude cn_equalitysub).
assert (~ neq M m).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (EF A C K H C M l E) by (conclude cn_equalitysub).
assert (EF A C K H C M L E) by (conclude cn_equalitysub).
assert (EF A C K H M C E L) by (forward_using axiom_EFpermutation).
close.
Qed.

End Euclid.


