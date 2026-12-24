Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_07.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_14 : 
   forall A B C D E, 
   RT A B C D B E -> Out B C D -> TS E D B A ->
   Supp A B C D E /\ BetS A B E.
Proof.
intros A B C D E H H0 H1.
let Tf:=fresh in
assert (Tf:exists a b c d e, (Supp a b c d e /\ CongA A B C a b c /\ CongA D B E d b e)) by (conclude_def RT );destruct Tf as [a[b[c[d[e]]]]];spliter.
assert (nCol A B C) by (conclude lemma_equalanglesNC).
assert (nCol D B E) by (conclude lemma_equalanglesNC).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists T, (BetS A B T /\ Cong B T B E)) by (conclude lemma_extension);destruct Tf as [T];spliter.
assert (Cong B D B D) by (conclude cn_congruencereflexive).
assert (Supp A B C D T) by (conclude_def Supp ).
assert (CongA d b e D B T) by (conclude lemma_supplements).
assert (CongA D B E D B T) by (conclude lemma_equalanglestransitive).
assert (Col A B B) by (conclude_def Col ).
assert (Col B C D) by (conclude lemma_rayimpliescollinear).
assert (Col C B B) by (conclude_def Col ).
assert (nCol D B T) by nColR.
assert (Cong T D E D) by (perm_apply proposition_04).
assert (Col D B B) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists m, (BetS A m E /\ Col D B m /\ nCol D B A)) by (conclude_def TS );destruct Tf as [m];spliter.
assert (OS T E D B) by (conclude_def OS ).
assert (eq T E) by (conclude proposition_07).
assert (BetS A B E) by (conclude cn_equalitysub).
assert (Supp A B C D E) by (conclude_def Supp ).
close.
Qed.

End Euclid.


