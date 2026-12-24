Require Export GeoCoq.Elements.OriginalProofs.proposition_10.
Require Export GeoCoq.Elements.OriginalProofs.proposition_15.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesreflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleorderrespectscongruence.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleorderrespectscongruence2.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_16 : 
   forall A B C D, 
   Triangle A B C -> BetS B C D ->
   LtA B A C A C D /\ LtA C B A A C D.
Proof.
intros A B C D H H0.
assert (nCol A B C) by (conclude_def Triangle ).
assert (~ eq A C).
 {
 intro.
 contradict.
 }
assert (~ eq B C).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS A E C /\ Cong E A E C)) by (conclude proposition_10);destruct Tf as [E];spliter.
assert (~ eq B E).
 {
 intro.
 assert (BetS A B C) by (conclude cn_equalitysub).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (BetS B E F /\ Cong E F E B)) by (conclude lemma_extension);destruct Tf as [F];spliter.
assert (~ eq A C).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert_diffs.
assert (Tf:exists G, (BetS A C G /\ Cong C G E C)) by (conclude lemma_extension);destruct Tf as [G];spliter.
assert (~ Col B E A).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (CongA B E A C E F) by (conclude proposition_15a).
assert (~ Col A E B).
 {
 intro.
 contradict.
 }
assert (CongA A E B B E A) by (conclude lemma_ABCequalsCBA).
assert (CongA A E B C E F) by (conclude lemma_equalanglestransitive).
assert (~ Col E A B).
 {
 intro.
 contradict.
 }
assert ((Cong A B C F /\ CongA E A B E C F /\ CongA E B A E F C)) by (conclude proposition_04);split_hyps.
assert (~ Col B A E).
 {
 intro.
 contradict.
 }
assert (Out A C E) by (conclude lemma_ray4).
assert (Out A B B) by (conclude lemma_ray4).
assert (~ Col B A C).
 {
 intro.
 contradict.
 }
assert (CongA B A C B A C) by (conclude lemma_equalanglesreflexive).
assert (CongA B A C B A E) by (conclude lemma_equalangleshelper).
assert (CongA B A E E A B) by (conclude lemma_ABCequalsCBA).
assert (CongA B A C E A B) by (conclude lemma_equalanglestransitive).
assert (CongA B A C E C F) by (conclude lemma_equalanglestransitive).
assert (Out C E A) by (conclude lemma_ray4).
assert (~ Col E C F).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (~ eq C F).
 {
 intro.
 assert (Col E C F) by (conclude_def Col ).
 contradict.
 }
assert (Out C F F) by (conclude lemma_ray4).
assert (CongA E C F E C F) by (conclude lemma_equalanglesreflexive).
assert (CongA E C F A C F) by (conclude lemma_equalangleshelper).
assert (CongA B A C A C F) by (conclude lemma_equalanglestransitive).
assert (~ Col D B F).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
rename_H H;
let Tf:=fresh in
assert (Tf:exists H, (BetS D H E /\ BetS F H C)) by (conclude postulate_Pasch_inner);destruct Tf as [H];spliter.
assert (Out C F H) by (conclude lemma_ray4).
assert (Out C A A) by (conclude lemma_ray4).
assert (CongA B A C A C H) by (conclude lemma_equalangleshelper).
assert (CongA B A C A C F) by (conclude lemma_equalangleshelper).
assert (Out C A E) by (conclude lemma_ray5).
assert (Out C D D) by (conclude lemma_ray4).
assert (CongA B A C A C H) by (conclude lemma_equalanglestransitive).
assert (LtA B A C A C D) by (conclude_def LtA ).
let Tf:=fresh in
assert (Tf:exists e, (BetS B e C /\ Cong e B e C)) by (conclude proposition_10);destruct Tf as [e];spliter.
assert (~ eq A e).
 {
 intro.
 assert (BetS B A C) by (conclude cn_equalitysub).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists f, (BetS A e f /\ Cong e f e A)) by (conclude lemma_extension);destruct Tf as [f];spliter.
assert (~ eq B C).
 {
 intro.
 contradict.
 }
assert (~ Col A e B).
 {
 intro.
 assert (Col B A C) by ColR.
 contradict.
 }
assert (CongA A e B C e f) by (conclude proposition_15a).
assert (~ Col B e A).
 {
 intro.
 contradict.
 }
assert (CongA B e A A e B) by (conclude lemma_ABCequalsCBA).
assert (CongA B e A C e f) by (conclude lemma_equalanglestransitive).
assert (~ Col e B A).
 {
 intro.
 contradict.
 }
assert ((Cong B A C f /\ CongA e B A e C f /\ CongA e A B e f C)) by (conclude proposition_04);split_hyps.
assert (~ Col A B e).
 {
 intro.
 contradict.
 }
assert (Out B C e) by (conclude lemma_ray4).
assert (Out B A A) by (conclude lemma_ray4).
assert (~ Col A B C).
 {
 intro.
 contradict.
 }
assert (CongA A B C A B C) by (conclude lemma_equalanglesreflexive).
assert (CongA A B C A B e) by (conclude lemma_equalangleshelper).
assert (CongA A B e e B A) by (conclude lemma_ABCequalsCBA).
assert (CongA A B C e B A) by (conclude lemma_equalanglestransitive).
assert (CongA A B C e C f) by (conclude lemma_equalanglestransitive).
assert_diffs.
assert (Out C e B) by (conclude lemma_ray4).
assert (nCol e C f) by (conclude lemma_equalanglesNC).
assert (~ eq C f).
 {
 intro.
 contradict.
 }
assert (Out C f f) by (conclude lemma_ray4).
assert (~ Col e C f).
 {
 intro.
 contradict.
 }
assert (CongA e C f e C f) by (conclude lemma_equalanglesreflexive).
assert (CongA e C f B C f) by (conclude lemma_equalangleshelper).
assert (CongA A B C B C f) by (conclude lemma_equalanglestransitive).
assert (~ Col G A f).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists h, (BetS G h e /\ BetS f h C)) by (conclude postulate_Pasch_inner);destruct Tf as [h];spliter.
assert_diffs.
assert (Out C h f) by (conclude lemma_ray4).
assert (Out C f h) by (conclude lemma_ray5).
assert (Out C B B) by (conclude lemma_ray4).
assert (CongA A B C B C h) by (conclude lemma_equalangleshelper).
assert (CongA A B C B C f) by (conclude lemma_equalangleshelper).
assert (Out C e B) by (conclude lemma_ray4).
assert (Out C B e) by (conclude lemma_ray5).
assert (Out C G G) by (conclude lemma_ray4).
assert (CongA A B C B C h) by (conclude lemma_equalanglestransitive).
assert (LtA A B C B C G) by (conclude_def LtA ).
assert (~ Col G C B).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (CongA G C B D C A) by (conclude proposition_15a).
assert (~ Col A C D).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
assert (CongA G C B B C G) by (conclude lemma_ABCequalsCBA).
assert (LtA A B C G C B) by (conclude lemma_angleorderrespectscongruence).
assert (~ Col D C A).
 {
 intro.
 contradict.
 }
assert (CongA D C A A C D) by (conclude lemma_ABCequalsCBA).
assert (CongA A C D G C B) by (perm_apply lemma_equalanglestransitive).
assert (LtA A B C A C D) by (conclude lemma_angleorderrespectscongruence).
assert (~ Col C B A).
 {
 intro.
 contradict.
 }
assert (CongA C B A A B C) by (conclude lemma_ABCequalsCBA).
assert (LtA C B A A C D) by (conclude lemma_angleorderrespectscongruence2).
close.
Qed.

End Euclid.


