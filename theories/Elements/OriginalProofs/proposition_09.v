Require Export GeoCoq.Elements.OriginalProofs.proposition_10.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglestransitive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_09 : 
   forall A B C, 
   nCol B A C ->
   exists X, CongA B A X X A C /\ InAngle B A C X.
Proof.
intros A B C H.
assert (~ eq A B).
 {
 intro.
 assert (Col B A C) by (conclude_def Col ).
 contradict.
 }
assert (~ eq A C).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (Out A C E /\ Cong A E A B)) by (conclude lemma_layoff);destruct Tf as [E];spliter.
assert (~ eq B E).
 {
 intro.
 assert (Col A C E) by (conclude lemma_rayimpliescollinear).
 assert (Col B A C) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (BetS B F E /\ Cong F B F E)) by (conclude proposition_10);destruct Tf as [F];spliter.
assert (Cong A F A F) by (conclude cn_congruencereflexive).
assert (~ Col B A F).
 {
 intro.
 assert (Col A C E) by (conclude lemma_rayimpliescollinear).
 assert_diffs.
 assert (Col B A C) by ColR.
 contradict.
 }
assert (Out A B B) by (conclude lemma_ray4).
assert (~ eq A F).
 {
 intro.
 assert (Col B A F) by (conclude_def Col ).
 contradict.
 }
assert (Out A F F) by (conclude lemma_ray4).
assert (CongA B A F C A F) by (conclude_def CongA ).
assert (nCol C A F) by (conclude_def CongA ).
assert (CongA C A F F A C) by (conclude lemma_ABCequalsCBA).
assert (CongA B A F F A C) by (conclude lemma_equalanglestransitive).
assert (InAngle B A C F) by (conclude_def InAngle ).
close.
Qed.

End Euclid.


