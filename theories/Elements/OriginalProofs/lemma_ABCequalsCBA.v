Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ray4.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_ABCequalsCBA : 
   forall A B C, 
   nCol A B C ->
   CongA A B C C B A.
Proof.
intros A B C H.
assert (~ eq B A).
 {
 intro.
 assert (Col A B C) by (conclude_def Col ).
 contradict.
 }
assert (~ eq C B).
 {
 intro.
 assert (Col C B A) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS B A E /\ Cong A E C B)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (~ eq B C).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (BetS B C F /\ Cong C F A B)) by (conclude lemma_extension);destruct Tf as [F];spliter.
assert (Cong B E F B) by (conclude cn_sumofparts).
assert (Cong F B B F) by (conclude cn_equalityreverse).
assert (Cong B E B F) by (conclude lemma_congruencetransitive).
assert (Cong E F F E) by (conclude cn_equalityreverse).
assert (Out B A E) by (conclude lemma_ray4).
assert (Out B C F) by (conclude lemma_ray4).
assert (CongA A B C C B A) by (conclude_def CongA ).
close.
Qed.

End Euclid.


