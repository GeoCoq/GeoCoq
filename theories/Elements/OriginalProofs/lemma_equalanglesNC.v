Require Export GeoCoq.Elements.OriginalProofs.lemma_ray2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_rayimpliescollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearitypreserved.
Require Export GeoCoq.Elements.OriginalProofs.lemma_raystrict.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_equalanglesNC : 
   forall A B C a b c, 
   CongA A B C a b c ->
   nCol a b c.
Proof.
intros A B C a b c H.
let Tf:=fresh in
assert (Tf:exists U V u v, (Out B A U /\ Out B C V /\ Out b a u /\ Out b c v /\ Cong B U b u /\ Cong B V b v /\ Cong U V u v /\ nCol A B C)) by (conclude_def CongA );destruct Tf as [U[V[u[v]]]];spliter.
assert_diffs.
assert (Col B A U) by (conclude lemma_rayimpliescollinear).
assert (Col B C V) by (conclude lemma_rayimpliescollinear).
assert (Col b a u) by (conclude lemma_rayimpliescollinear).
assert (Col b c v) by (conclude lemma_rayimpliescollinear).
assert (~ Col a b c).
 {
 intro.
 assert (Col b u c) by (conclude lemma_collinear4).
 assert (Col b u v) by (conclude lemma_collinear4).
 assert (Col B U V) by (conclude lemma_collinearitypreserved).
 assert (Col U V A) by (conclude lemma_collinear4).
 assert (Col V A B).
 by cases on (eq U V \/ neq U V).
 {
  assert (Col B A V) by (conclude cn_equalitysub).
  close.
  }
 {
  assert (Col V A B) by (conclude lemma_collinear4).
  close.
  }
(** cases *)
 assert (Col A B C) by ColR.
 contradict.
 }
close.
Qed.

End Euclid.
