Require Export GeoCoq.Elements.OriginalProofs.proposition_20.
Require Export GeoCoq.Elements.OriginalProofs.lemma_TGsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_TGflip.
Require Export GeoCoq.Elements.OriginalProofs.proposition_22.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_23 : 
   forall A B C D E, 
   neq A B -> nCol D C E ->
   exists X Y, Out A B Y /\ CongA X A Y D C E.
Proof.
intros A B C D E H H0.
assert (~ Col E C D).
 {
 intro.
 contradict.
 }
assert (~ Col C E D).
 {
 intro.
 contradict.
 }
assert (Triangle D C E) by (conclude_def Triangle ).
assert (Triangle C E D) by (conclude_def Triangle ).
assert (Triangle E C D) by (conclude_def Triangle ).
assert (TG C D D E C E) by (conclude proposition_20).
assert (TG C E E D C D) by (conclude proposition_20).
assert (TG E C C D E D) by (conclude proposition_20).
assert (TG C D E C E D) by (conclude lemma_TGsymmetric).
assert (TG C D D E E C) by (forward_using lemma_TGflip).
assert (TG D E C D E C) by (conclude lemma_TGsymmetric).
assert (TG E D C D E C) by (forward_using lemma_TGflip).
assert (TG C D E D E C) by (conclude lemma_TGsymmetric).
assert (TG E C E D C D) by (forward_using lemma_TGflip).
let Tf:=fresh in
assert (Tf:exists G F, (Cong A G E C /\ Cong A F C D /\ Cong G F E D /\ Out A B G /\ Triangle A G F)) 
 by (conclude proposition_22);destruct Tf as [G[F]];spliter.
assert (~ eq C E).
 {
 intro.
 contradict.
 }
assert (~ eq C D).
 {
 intro.
 assert (Col C D E) by (conclude_def Col ).
 contradict.
 }
assert (Out C E E) by (conclude lemma_ray4).
assert (Out C D D) by (conclude lemma_ray4).
assert (~ Col F A G).
 {
 intro.
 assert (nCol A G F) by (conclude_def Triangle ).
 contradict.
 }
assert (~ eq A F).
 {
 intro.
 assert (Col A F G) by (conclude_def Col ).
 contradict.
 }
assert (Out A F F) by (conclude lemma_ray4).
assert (~ eq A G).
 {
 intro.
 assert (Col A G F) by (conclude_def Col ).
 contradict.
 }
assert (Out A G G) by (conclude lemma_ray4).
assert (CongA F A G D C E) by (conclude_def CongA ).
close.
Qed.

End Euclid.


