Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Export GeoCoq.Elements.OriginalProofs.proposition_16.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crossbar.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.


Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_17 : 
   forall A B C, 
   Triangle A B C ->
   exists X Y Z, SumA A B C B C A X Y Z.
Proof.
intros A B C H.
assert (nCol A B C) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists D, (BetS B C D /\ Cong C D B C)) by (conclude lemma_extension);destruct Tf as [D];spliter.
assert (nCol B D A) by nColR.
assert (LtA C B A A C D) by (conclude proposition_16).
assert (CongA A B C C B A) by (conclude lemma_ABCequalsCBA).
assert (LtA A B C A C D) by (conclude lemma_angleorderrespectscongruence2).
let Tf:=fresh in
assert (Tf:exists a d e, (BetS a e d /\ Out C A a /\ Out C D d /\ CongA A B C A C e)) by (conclude_def LtA );destruct Tf as [a[d[e]]];spliter.
assert (Out C a A) by (conclude lemma_ray5).
assert (Out C d D) by (conclude lemma_ray5).
assert (Col C D d) by (conclude lemma_rayimpliescollinear).
assert_diffs.
assert (nCol C d A) by nColR.
assert (Col C A a) by (conclude lemma_rayimpliescollinear).
assert (nCol a C d) by nColR.
assert (nCol D A C) by nColR.
assert (Triangle a C d) by (conclude_def Triangle ).
let Tf:=fresh in
assert (Tf:exists E, (Out C e E /\ BetS A E D)) by (conclude lemma_crossbar);destruct Tf as [E];spliter.
assert (Out C E e) by (conclude lemma_ray5).
assert (nCol E A C) by nColR.
assert (Col C E e) by (conclude lemma_rayimpliescollinear).
assert (nCol C e A) by nColR.
assert (Col C A a) by (conclude lemma_rayimpliescollinear).
assert (nCol a C e) by nColR.
assert (CongA a C e a C e) by (conclude lemma_equalanglesreflexive).
assert (CongA a C e A C E) by (conclude lemma_equalangleshelper).
assert (Out C e e) by (conclude lemma_ray4).
assert (CongA A C e A C e) by (conclude lemma_equalanglesreflexive).
assert (CongA A C e a C e) by (conclude lemma_equalangleshelper).
assert (CongA A B C a C e) by (conclude lemma_equalanglestransitive).
assert (CongA A B C A C E) by (conclude lemma_equalanglestransitive).
let Tf:=fresh in
assert (Tf:exists F, (BetS A F C /\ BetS B F E)) by (conclude postulate_Pasch_inner);destruct Tf as [F];spliter.
assert (nCol F C B) by nColR.
assert (CongA A C E E C A) by (conclude lemma_ABCequalsCBA).
assert (CongA A B C E C A) by (conclude lemma_equalanglestransitive).
assert (CongA E C A E C A) by (conclude lemma_equalanglesreflexive).
assert_diffs.
assert (Out C F A) by (conclude lemma_ray4).
assert (Out C A F) by (conclude lemma_ray5).
assert (Out C E E) by (conclude lemma_ray4).
assert (CongA E C A E C F) by (conclude lemma_equalangleshelper).
assert (CongA A B C E C F) by (conclude lemma_equalanglestransitive).
assert (CongA B C A B C A) by (conclude lemma_equalanglesreflexive).
assert (Out C B B) by (conclude lemma_ray4).
assert (CongA B C A B C F) by (conclude lemma_equalangleshelper).
assert (CongA B C F F C B) by (conclude lemma_ABCequalsCBA).
assert (CongA B C A F C B) by (conclude lemma_equalanglestransitive).
assert (SumA A B C B C A E C B) by (conclude_def SumA ).
close.
Qed.

End Euclid.

