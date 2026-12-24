Require Export GeoCoq.Elements.OriginalProofs.proposition_47A.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleaddition.
Require Export GeoCoq.Elements.OriginalProofs.proposition_41.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_47B : 
   forall A B C D E F G, 
   Triangle A B C -> Per B A C -> SQ A B F G -> TS G B A C -> SQ B C E D -> TS D C B A ->
   exists X Y, PG B X Y D /\ BetS B X C /\ PG X C E Y /\ BetS D Y E /\ BetS Y X A /\ Per D Y A /\ EF A B F G B X Y D.
Proof.
intros A B C D E F G H H0 H1 H2 H3 H4.
let Tf:=fresh in
assert (Tf:exists M L, (PG B M L D /\ BetS B M C /\ PG M C E L /\ BetS D L E /\ BetS L M A /\ Per D L A)) by (conclude proposition_47A);destruct Tf as [M[L]];spliter.

let Tf:=fresh in
assert (Tf:exists N, (BetS D N A /\ Col C B N /\ nCol C B D)) by (conclude_def TS );destruct Tf as [N];spliter.
assert (Per G A B) by (conclude_def SQ ).
assert (BetS G A C) by (conclude lemma_righttogether).
assert (Per A B F) by (conclude_def SQ ).
assert (Per D B C) by (conclude_def SQ ).
assert (nCol A B C) by (conclude_def Triangle ).
assert (PG A B F G) by (conclude lemma_squareparallelogram).
assert (Par A B F G) by (conclude_def PG ).
assert (TP A B G F) by (conclude lemma_paralleldef2B).
assert (OS G F A B) by (conclude_def TP ).
assert (TS F A B C) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists a, (BetS F a C /\ Col A B a /\ nCol A B F)) by (conclude_def TS );destruct Tf as [a];spliter.
assert (Par A G B F) by (conclude_def PG ).
assert (Col G A C) by (conclude_def Col ).
assert_diffs.
assert (Par F B C G) by (conclude lemma_collinearparallel).
assert (~ Meet F B G C) by (conclude_def Par ).
assert (nCol A B F) by (forward_using lemma_parallelNC).
assert (Col F B B) by (conclude_def Col ).
assert (BetS B a A) by (conclude lemma_collinearbetween).
assert_diffs.
assert (Out B a A) by (conclude lemma_ray4).
assert (Out B F F) by (conclude lemma_ray4).
assert (nCol F B A) by (forward_using lemma_parallelNC).
assert (CongA F B A F B A) by (conclude lemma_equalanglesreflexive).
assert (Out B A a) by (conclude lemma_ray5).
assert (CongA F B A F B a) by (conclude lemma_equalangleshelper).
assert (Out B C C) by (conclude lemma_ray4).
assert (CongA A B C A B C) by (conclude lemma_equalanglesreflexive).
assert (CongA A B C a B C) by (conclude lemma_equalangleshelper).
assert (SumA F B A A B C F B C) by (conclude_def SumA ).
let Tf:=fresh in
assert (Tf:exists c, (BetS D c A /\ Col C B c /\ nCol C B D)) by (conclude_def TS );destruct Tf as [c];spliter.
assert (PG B C E D) by (conclude lemma_squareparallelogram).
assert (Par B D C E) by (conclude_def PG ).
assert (Col B M C) by (conclude_def Col ).
assert (Col B M c) by (conclude lemma_collinear4).
assert (Par B D M L) by (conclude_def PG ).
assert (Col L M A) by (conclude_def Col ).
assert (Par B D A L) by (conclude lemma_collinearparallel).
assert (~ Meet D B L A) by (conclude_def Par ).
assert (nCol B D L) by (forward_using lemma_parallelNC).
assert (Col D B B) by (conclude_def Col ).
assert (BetS B c M) by (conclude lemma_collinearbetween).
assert (BetS B c C) by (conclude lemma_3_6b).
assert (nCol D B A) by (forward_using lemma_parallelNC).
assert (~ eq B c).
 {
 intro.
 assert (Col D B c) by (conclude_def Col ).
 assert (Col D c A) by (conclude_def Col ).
 assert (Col D B A) by (conclude lemma_collinear4).
 contradict.
 }
assert (Out B c C) by (conclude lemma_ray4).
assert (Out B C c) by (conclude lemma_ray5).
assert (CongA C B A C B A) by (conclude lemma_equalanglesreflexive).
assert (Out B A A) by (conclude lemma_ray4).
assert (CongA C B A c B A) by (conclude lemma_equalangleshelper).
assert (nCol C D B) by (forward_using lemma_parallelNC).
assert (CongA D B C D B C) by (conclude lemma_equalanglesreflexive).
assert (Out B D D) by (conclude lemma_ray4).
assert (CongA D B C D B c) by (conclude lemma_equalangleshelper).
assert (SumA D B C C B A D B A) by (conclude_def SumA ).
assert (CongA F B A D B C) by (conclude lemma_Euclid4).
assert (CongA A B C C B A) by (conclude lemma_ABCequalsCBA).
assert (CongA F B C D B A) by (conclude lemma_angleaddition).
assert (~ Col C B F).
 {
 intro.
 assert (Per C B A) by (conclude lemma_collinearright).
 assert (~ Per C B A) by (conclude lemma_8_7).
 contradict.
 }
assert (nCol F B C) by (assert (nCol C B F) by auto;Perm).
assert (CongA F B C C B F) by (conclude lemma_ABCequalsCBA).
assert (CongA D B A C B F) by (conclude lemma_equalanglestransitive).
assert (Cong A B B F) by (conclude_def SQ ).
assert (Cong B C D B) by (conclude_def SQ ).
assert ((Cong D A C F /\ CongA B D A B C F /\ CongA B A D B F C)) by (conclude proposition_04);split_hyps.
assert (nCol B A D) by (conclude lemma_equalanglesNC).
assert (Triangle A B D) by (conclude_def Triangle ).
assert (Cong_3 A B D F B C) by (conclude_def Cong_3 ).
assert (ET A B D F B C) by (conclude axiom_congruentequal).
assert (Par B M L D) by (conclude_def PG ).
assert (Par B D M L) by (conclude_def PG ).
assert (PG M B D L) by (conclude_def PG ).
assert (ET M B D A B D) by (conclude proposition_41).
assert (PG B A G F) by (perm_apply lemma_squareparallelogram).
assert (Col G A C) by (conclude_def Col ).
assert (ET A B F C B F) by (conclude proposition_41).
assert (ET A B F F B C) by (forward_using axiom_ETpermutation).
assert (ET F B C A B D) by (conclude axiom_ETsymmetric).
assert (ET A B F A B D) by (conclude axiom_ETtransitive).
assert (ET A B D M B D) by (conclude axiom_ETsymmetric).
assert (ET A B F M B D) by (conclude axiom_ETtransitive).
assert (Cong_3 A B F F G A) by (conclude proposition_34).
assert (ET A B F F G A) by (conclude axiom_congruentequal).
assert (Cong_3 M B D D L M) by (conclude proposition_34).
assert (nCol M B D) by (forward_using lemma_parallelNC).
assert (Triangle M B D) by (conclude_def Triangle ).
assert (ET M B D D L M) by (conclude axiom_congruentequal).
assert (ET F G A A B F) by (conclude axiom_ETsymmetric).
assert (ET F G A A B D) by (conclude axiom_ETtransitive).
assert (ET F G A M B D) by (conclude axiom_ETtransitive).
assert (ET F G A D L M) by (conclude axiom_ETtransitive).
assert (ET F G A D M L) by (forward_using axiom_ETpermutation).
assert (ET D M L F G A) by (conclude axiom_ETsymmetric).
assert (ET D M L F A G) by (forward_using axiom_ETpermutation).
assert (ET F A G D M L) by (conclude axiom_ETsymmetric).
assert (ET A B F D M B) by (forward_using axiom_ETpermutation).
assert (ET D M B A B F) by (conclude axiom_ETsymmetric).
assert (ET D M B F A B) by (forward_using axiom_ETpermutation).
assert (ET F A B D M B) by (conclude axiom_ETsymmetric).
let Tf:=fresh in
assert (Tf:exists m, (Midpoint A m F /\ Midpoint B m G)) by (conclude lemma_diagonalsbisect);destruct Tf as [m];spliter.
assert (BetS A m F) by (conclude_def Midpoint ).
assert (BetS B m G) by (conclude_def Midpoint ).
let Tf:=fresh in
assert (Tf:exists n, (Midpoint B n L /\ Midpoint M n D)) by (conclude lemma_diagonalsbisect);destruct Tf as [n];spliter.
assert (BetS B n L) by (conclude_def Midpoint ).
assert (BetS M n D) by (conclude_def Midpoint ).
assert (Col M n D) by (conclude_def Col ).
assert (nCol D M B) by (forward_using lemma_parallelNC).
assert (EF F B A G D B M L) by (conclude axiom_paste3).
assert (EF F B A G B M L D) by (forward_using axiom_EFpermutation).
assert (EF B M L D F B A G) by (conclude axiom_EFsymmetric).
assert (EF B M L D A B F G) by (forward_using axiom_EFpermutation).
assert (EF A B F G B M L D) by (conclude axiom_EFsymmetric).
close.
Qed.

End Euclid.


