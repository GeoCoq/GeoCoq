Require Export GeoCoq.Elements.OriginalProofs.lemma_droppedperpendicularunique.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.


Lemma lemma_8_7 : 
   forall A B C, 
   Per C B A ->
   ~ Per A C B.
Proof.
intros A B C H.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS B C E /\ Cong C E C B)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Col B C E) by (conclude_def Col ).
assert (Out B C E) by (conclude lemma_ray4).
assert (Per E B A) by (perm_apply lemma_8_3).
assert (~ Per A C B).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists F, (BetS B C F /\ Cong B C F C /\ Cong B A F A /\ neq C A)) by (conclude_def Per );destruct Tf as [F];spliter.
 assert (Cong C F C E) by (conclude lemma_congruencetransitive).
 assert (eq F E) by (conclude lemma_extensionunique).
 assert (Cong F A B A) by (Perm).
 assert (Cong E A B A) by (conclude cn_equalitysub).
 assert (Per E C A) by (conclude_def Per ).
 assert (eq C B) by (conclude lemma_droppedperpendicularunique).
 contradict.
 }
close.
Qed.

End Euclid.


