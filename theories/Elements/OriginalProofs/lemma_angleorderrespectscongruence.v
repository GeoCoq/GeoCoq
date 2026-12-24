Require Export GeoCoq.Elements.OriginalProofs.proposition_03.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglestransitive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_angleorderrespectscongruence : 
   forall A B C D E F P Q R, 
   LtA A B C D E F -> CongA P Q R D E F ->
   LtA A B C P Q R.
Proof.
intros A B C D E F P Q R H H0.
rename_H H;let Tf:=fresh in
assert (Tf:exists G H J, (BetS G H J /\ Out E D G /\ Out E F J /\ CongA A B C D E H)) by (conclude_def LtA );destruct Tf as [G[H[J]]];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists U, (Out Q P U /\ Cong Q U E G)) by (conclude lemma_layoff);destruct Tf as [U];spliter.
let Tf:=fresh in
assert (Tf:exists V, (Out Q R V /\ Cong Q V E J)) by (conclude lemma_layoff);destruct Tf as [V];spliter.
assert (Cong G H G H) by (conclude cn_congruencereflexive).
assert (Lt G H G J) by (conclude_def Lt ).
assert (CongA D E F U Q V) by (conclude lemma_equalangleshelper).
assert (CongA U Q V G E J) by (conclude lemma_equalangleshelper).
assert ((Cong G J U V /\ CongA E G J Q U V /\ CongA E J G Q V U)) by (conclude proposition_04);split_hyps.
let Tf:=fresh in
assert (Tf:exists W, (BetS U W V /\ Cong U W G H)) by (conclude proposition_03);destruct Tf as [W];spliter.
assert (Out E H H) by (conclude lemma_ray4).
assert (CongA A B C G E H) by (conclude lemma_equalangleshelper).
assert (nCol G E H) by (conclude lemma_equalanglesNC).
assert_diffs.
assert (Out U V W) by (conclude lemma_ray4).
assert (nCol U Q V) by (conclude lemma_equalanglesNC).
assert (Out U Q Q) by (conclude lemma_ray4).
assert (~ eq G E).
 {
 intro.
 contradict.
 }
assert (Out G E E) by (conclude lemma_ray4).
assert (CongA E G J Q U W) by (conclude lemma_equalangleshelper).
assert (Out G J H) by (conclude lemma_ray4).
assert (CongA Q U W E G H) by (conclude lemma_equalangleshelper).
assert (nCol Q U W) by (conclude lemma_equalanglesNC).
assert (~ Col W U Q).
 {
 intro.
 contradict.
 }
assert (CongA Q U W W U Q) by (conclude lemma_ABCequalsCBA).
assert (CongA E G H W U Q) by (conclude lemma_equalanglestransitive).
assert (CongA H G E E G H) by (conclude lemma_ABCequalsCBA).
assert (CongA H G E W U Q) by (conclude lemma_equalanglestransitive).
assert ((Cong H E W Q /\ CongA G H E U W Q /\ CongA G E H U Q W)) by (conclude proposition_04);split_hyps.
assert (CongA A B C U Q W) by (conclude lemma_equalanglestransitive).
assert (~ eq Q W).
 {
 intro.
 contradict.
 }
assert (Out Q W W) by (conclude lemma_ray4).
assert (Out Q U P) by (conclude lemma_ray5).
assert (CongA A B C P Q W) by (conclude lemma_equalangleshelper).
assert (LtA A B C P Q R) by (conclude_def LtA ).
close.
Qed.

End Euclid.
