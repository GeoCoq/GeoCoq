Require Export GeoCoq.Elements.OriginalProofs.proposition_33.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_Playfair.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_triangletoparallelogram : 
   forall A C D E F, 
   Par D C E F -> Col E F A ->
   exists X, PG A X C D /\ Col E F X.
Proof.
intros A C D E F H H0.
assert (nCol D C E) by (forward_using lemma_parallelNC).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists B, (BetS C D B /\ Cong D B C D)) by (conclude lemma_extension);destruct Tf as [B];spliter.
assert (nCol C E F) by (forward_using lemma_parallelNC).
assert (~ Col B C A).
 {
 intro.
 assert (Col C D B) by (conclude_def Col ).
 assert_diffs.
 assert (Col C A D) by (conclude lemma_collinear4).
 assert (Meet D C E F) by (conclude_def Meet ).
 assert (~ Meet D C E F) by (conclude_def Par ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists c b M, (BetS c A b /\ CongA b A D A D B /\ CongA b A D B D A /\ CongA D A b B D A /\ CongA c A D A D C /\ CongA c A D C D A /\ CongA D A c C D A /\ Par c b B C /\ Cong c A D C /\ Cong A b B D /\ Cong A M M D /\ Cong c M M C /\ Cong B M M b /\ BetS c M C /\ BetS B M b /\ BetS A M D)) by (conclude proposition_31);destruct Tf as [c[b[M]]];spliter.
assert (nCol b B C) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists R, (BetS b R D /\ BetS C R M)) by (conclude postulate_Pasch_inner);destruct Tf as [R];spliter.
assert (BetS C R c) by (conclude lemma_3_6b).
assert (nCol b c C) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists Q, (BetS b Q R /\ BetS C Q A)) by (conclude postulate_Pasch_inner);destruct Tf as [Q];spliter.
assert (BetS b Q D) by (conclude lemma_3_6b).
assert (Col C D B) by (conclude_def Col ).
assert (Par c b D C) by (conclude lemma_collinearparallel).
assert (Col c A b) by (conclude_def Col ).
assert_diffs.
assert (Par D C A b) by (conclude lemma_collinearparallel).
assert (Cong B D D B) by (conclude cn_equalityreverse).
assert (Cong A b D B) by (conclude lemma_congruencetransitive).
assert (Cong b A C D) by (perm_apply lemma_congruencetransitive).
assert ((Par b C A D /\ Cong b C A D)) by (conclude proposition_33);split_hyps.
assert (PG A b C D) by (conclude_def PG ).
assert (Col E F E) by (conclude_def Col ).
assert (Col E F b).
by cases on (eq A F \/ neq A F).
{
 assert (neq A E) by (conclude cn_equalitysub).
 assert (Par D C A E) by (conclude lemma_collinearparallel2).
 assert (Col A b E) by (conclude lemma_Playfair).
 assert (Col F b E) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Par D C A F) by (conclude lemma_collinearparallel).
 assert (Col A F b) by (perm_apply lemma_Playfair).
 assert (Col F b E) by (conclude lemma_collinear4).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


