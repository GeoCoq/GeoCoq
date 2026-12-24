Require Export GeoCoq.Elements.OriginalProofs.lemma_rayimpliescollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ray2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearitypreserved.
Require Export GeoCoq.Elements.OriginalProofs.lemma_raystrict.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_equalanglessymmetric : 
   forall A B C a b c, 
   CongA A B C a b c ->
   CongA a b c A B C.
Proof.
intros A B C a b c H.
let Tf:=fresh in
assert (Tf:exists U V u v, (Out B A U /\ Out B C V /\ Out b a u /\ Out b c v /\ Cong B U b u /\ Cong B V b v /\ Cong U V u v /\ nCol A B C)) by (conclude_def CongA );destruct Tf as [U[V[u[v]]]];spliter.
assert (~ Col a b c).
 {
 intro.
 assert (Col b a u) by (conclude lemma_rayimpliescollinear).
 assert (Col b c v) by (conclude lemma_rayimpliescollinear).
 assert (Col B A U) by (conclude lemma_rayimpliescollinear).
 assert (Col B C V) by (conclude lemma_rayimpliescollinear).
 assert (neq b a) by (conclude lemma_ray2).
 assert (Col b u c) by (conclude lemma_collinear4).
 assert (neq b c) by (conclude lemma_ray2).
 assert (Col b u v) by (conclude lemma_collinear4).
 assert (Col B U V) by (conclude lemma_collinearitypreserved).
 assert (neq B U) by (conclude lemma_raystrict).
 assert (Col B V A) by (conclude lemma_collinear4).
 assert (neq B V) by (conclude lemma_raystrict).
 assert (Col B A C) by (conclude lemma_collinear4).
 contradict.
 }
assert (CongA a b c A B C) by (conclude_def CongA ).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_equalanglessymmetric : perm.
