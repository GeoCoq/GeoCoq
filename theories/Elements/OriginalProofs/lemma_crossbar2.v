Require Export GeoCoq.Elements.OriginalProofs.lemma_crossbar.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesreflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_sameside2.
Require Export GeoCoq.Elements.OriginalProofs.proposition_07.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_crossbar2 : 
   forall A G H P S T, 
   LtA H G A H G P -> OS A P G H -> Out G H S -> Out G P T ->
   exists X, BetS T X S /\ Out G A X.
Proof.
intros A G H P S T H0 H1 H2 H3.
assert (nCol G H P) by (conclude_def OS ).
let Tf:=fresh in
assert (Tf:exists J K L, (BetS L K J /\ Out G H L /\ Out G P J /\ CongA H G A H G K)) by (conclude_def LtA );destruct Tf as [J[K[L]]];spliter.
assert (nCol H G K) by (conclude lemma_equalanglesNC).
assert (~ Col L G J).
 {
 intro.
 assert (Col G H L) by (conclude lemma_rayimpliescollinear).
 assert (Col G P J) by (conclude lemma_rayimpliescollinear).
 assert_diffs.
 assert (Col G H P) by ColR.
 contradict.
 }
assert (Triangle L G J) by (conclude_def Triangle ).
assert (Out G J T) by (conclude lemma_ray3).
assert (Out G L S) by (conclude lemma_ray3).
let Tf:=fresh in
assert (Tf:exists M, (Out G K M /\ BetS S M T)) by (conclude lemma_crossbar);destruct Tf as [M];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists N, (Out G A N /\ Cong G N G M)) by (conclude lemma_layoff);destruct Tf as [N];spliter.
assert (~ eq G H).
 {
 intro.
 contradict.
 }
assert (Out G H H) by (conclude lemma_ray4).
assert (~ Col H G M).
 {
 intro.
 assert (Col G K M) by (conclude lemma_rayimpliescollinear).
 assert (Col H G K) by ColR.
 contradict.
 }
assert (CongA H G M H G M) by (conclude lemma_equalanglesreflexive).
assert (Out G M K) by (conclude lemma_ray5).
assert (CongA H G M H G K) by (conclude lemma_equalangleshelper).
assert (CongA H G M H G A) by (conclude lemma_equalanglestransitive).
assert (nCol H G A) by (conclude lemma_equalanglesNC).
assert (CongA H G A H G A) by (conclude lemma_equalanglesreflexive).
assert (CongA H G A H G N) by (conclude lemma_equalangleshelper).
assert (CongA H G N H G M) by (perm_apply lemma_equalanglestransitive).
assert (Cong G H G H) by (conclude cn_congruencereflexive).
assert (Col G G H) by ColR.
assert (OS A T G H) by (conclude lemma_sameside2).
assert (Out S M T) by (conclude lemma_ray4).
assert (Out S T M) by (conclude lemma_ray5).
assert (Col G S H) by (perm_apply lemma_rayimpliescollinear).
assert (OS M A G H) by (perm_apply lemma_sameside2).
assert (OS M N G H) by (conclude lemma_sameside2).
assert (Cong N H M H) by (perm_apply proposition_04).
assert (eq M N) by (conclude proposition_07).
assert (Out G A M) by (conclude cn_equalitysub).
close.
Qed.

End Euclid.


