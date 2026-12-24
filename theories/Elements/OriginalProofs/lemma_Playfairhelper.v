Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidetransitive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_Playfairhelper : 
   forall A B C D E, 
   Par A B C D -> Par A B C E -> CR A D B C -> CR A E B C ->
   Col C D E.
Proof.
intros A B C D E H H0 H1 H2.
let Tf:=fresh in
assert (Tf:exists M, (BetS A M D /\ BetS B M C)) by (conclude_def CR );destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists m, (BetS A m E /\ BetS B m C)) by (conclude_def CR );destruct Tf as [m];spliter.
assert (Col B M C) by (conclude_def Col ).
assert (Col B m C) by (conclude_def Col ).
assert (nCol C B E) by (forward_using lemma_parallelNC).
assert (nCol C B D) by (forward_using lemma_parallelNC).
assert (TS E C B A) by (conclude_def TS ).
assert (TS D C B A) by (conclude_def TS ).
assert (CongA E C B C B A) by (conclude proposition_29B).
assert (CongA C B A D C B) by (perm_apply proposition_29B).
assert (CongA E C B D C B) by (conclude lemma_equalanglestransitive).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists e, (Out C E e /\ Cong C e C D)) by (conclude lemma_layoff);destruct Tf as [e];spliter.
assert (Out C B B) by (conclude lemma_ray4).
assert (Cong C B C B) by (conclude cn_congruencereflexive).
assert (CongA E C B E C B) by (conclude lemma_equalanglesreflexive).
assert (CongA e C B E C B) by (perm_apply lemma_equalangleshelper).
assert (CongA e C B D C B) by (conclude lemma_equalanglestransitive).
assert (Col C E e) by (conclude lemma_rayimpliescollinear).
assert (Col C E C) by (conclude_def Col ).
assert_diffs.
assert (nCol e C B) by (perm_apply lemma_NChelper).
assert (Triangle e C B) by (conclude_def Triangle ).
assert (Triangle D C B) by (conclude_def Triangle ).
assert (Cong e B D B) by (conclude proposition_04).
assert (nCol C B E) by (forward_using lemma_parallelNC).
assert (nCol C B D) by (forward_using lemma_parallelNC).
assert (OS E D C B) by (conclude_def OS ).
assert (Col C C B) by ColR.
assert (Out C e E) by (conclude lemma_ray5).
assert (OS e e C B) by (conclude lemma_samesidereflexive).
assert (OS e E C B) by (conclude lemma_sameside2).
assert (OS e D C B) by (conclude lemma_samesidetransitive).
assert (eq e D) by (conclude proposition_07).
assert (Col C E D) by (conclude cn_equalitysub).
close.
Qed.

End Euclid.


