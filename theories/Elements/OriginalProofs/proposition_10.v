Require Export GeoCoq.Elements.OriginalProofs.proposition_01.
Require Export GeoCoq.Elements.OriginalProofs.proposition_03.
Require Export GeoCoq.Elements.OriginalProofs.lemma_interior5.
Require Export GeoCoq.Elements.OriginalProofs.lemma_twolines.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_10 : 
   forall A B, 
   neq A B ->
   exists X, BetS A X B /\ Cong X A X B.
Proof.
intros A B H.
let Tf:=fresh in
assert (Tf:exists C, (equilateral A B C /\ Triangle A B C)) by (conclude proposition_01);destruct Tf as [C];spliter.
assert (nCol A B C) by (conclude_def Triangle ).
assert ((Cong A B B C /\ Cong B C C A)) by (conclude_def equilateral );split_hyps.
assert (~ eq C B).
 {
 intro.
 assert (Col A C B) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists D, (BetS C B D /\ Cong B D A B)) by (conclude lemma_extension);destruct Tf as [D];spliter.
assert (~ eq C A).
 {
 intro.
 assert (Col B C A) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS C A E /\ Cong A E A B)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (~ Col D C E).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (BetS D F A /\ BetS E F B)) by (conclude postulate_Pasch_inner);destruct Tf as [F];spliter.
assert (~ Col A D C).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS A M B /\ BetS C M F)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
assert (Cong B D A E) by (conclude lemma_congruencetransitive).
assert (Cong A B B A) by (conclude cn_equalityreverse).
assert (Cong B E A D) by (conclude axiom_5_line).
assert (Cong B F B F) by (conclude cn_congruencereflexive).
assert (Lt B F B E) by (conclude_def Lt ).
let Tf:=fresh in
assert (Tf:exists G, (BetS A G D /\ Cong A G B F)) by (conclude proposition_03);destruct Tf as [G];spliter.
assert (Cong G D F E) by (conclude lemma_differenceofparts).
assert (Cong B A A B) by (conclude cn_equalityreverse).
assert (Cong F A G B) by (conclude lemma_interior5).
assert (Cong E D D E) by (conclude cn_equalityreverse).
assert (Cong F D G E) by (conclude lemma_interior5).
assert (BetS B G E) by (conclude lemma_betweennesspreserved).
assert (~ Col A D E).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (~ Col A D B).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (Cut A D E B G) by (conclude_def Cut ).
assert (Cut A D E B F) by (conclude_def Cut ).
assert (~ Col D E B).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (eq G F) by (conclude lemma_twolines).
assert (Cong A F B F) by (conclude cn_equalitysub).
assert (Cong C M C M) by (conclude cn_congruencereflexive).
assert (Cong M F M F) by (conclude cn_congruencereflexive).
assert (Cong M A M B) by (conclude lemma_interior5).
close.
Qed.

End Euclid.


