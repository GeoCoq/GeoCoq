Require Export GeoCoq.Elements.OriginalProofs.lemma_angleordertransitive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_sameside2.
Require Export GeoCoq.Elements.OriginalProofs.proposition_07.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_angletrichotomy : 
   forall A B C D E F, 
   LtA A B C D E F ->
   ~ LtA D E F A B C.
Proof.
intros A B C D E F H.
assert (~ LtA D E F A B C).
 {
 intro.
 assert (LtA A B C A B C) by (conclude lemma_angleordertransitive).
 rename_H H;let Tf:=fresh in
 assert (Tf:exists G H J, (BetS G H J /\ Out B A G /\ Out B C J /\ CongA A B C A B H)) by (conclude_def LtA );destruct Tf as [G[H[J]]];spliter.
 let Tf:=fresh in
 assert (Tf:exists U V u v, (Out B A U /\ Out B C V /\ Out B A u /\ Out B H v /\ Cong B U B u /\ Cong B V B v /\ Cong U V u v /\ nCol A B C)) by (conclude_def CongA );destruct Tf as [U[V[u[v]]]];spliter.
 assert (~ eq A B).
  {
  intro.
  contradict.
  }
 assert (eq U u) by (conclude lemma_layoffunique).
 assert (Cong U V U v) by (conclude cn_equalitysub).
 assert (Col B A U) by (conclude lemma_rayimpliescollinear).
 assert (Col B A G) by (conclude lemma_rayimpliescollinear).
 assert (neq H G) by (forward_using lemma_betweennotequal).
 let Tf:=fresh in
 assert_diffs.
 assert (Tf:exists P, (BetS H G P /\ Cong G P H G)) by (conclude lemma_extension);destruct Tf as [P];spliter.
 assert (BetS J G P) by (conclude lemma_3_7a).
 assert (~ Col B A J).
  {
  intro.
  assert (Col B C J) by (conclude lemma_rayimpliescollinear).
  assert (Col A B C) by ColR.
  contradict.
  }
 assert (TS J B A P) by (conclude_def TS ).
 assert (~ Col B U H).
  {
  intro.
  assert (Col B A U) by (conclude lemma_rayimpliescollinear).
  assert (~ neq H B).
   {
   intro.
   assert (Col B A J) by ColR.
   contradict.
   }
  assert (BetS G B J) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Out B G U) by (conclude lemma_ray3).
 assert (Col B U G) by (perm_apply lemma_rayimpliescollinear).
 assert (TS H B U P) by (conclude_def TS ).
 assert (BetS J G P) by (conclude lemma_3_7a).
 assert (~ Col B U J).
  {
  intro.
  assert (Col B C J) by (conclude lemma_rayimpliescollinear).
  assert (Col B A U) by (conclude lemma_rayimpliescollinear).
  assert (Col B C J) by (conclude lemma_rayimpliescollinear).
  assert (Col A B C) by ColR.
  contradict.
  }
 assert (OS J H B U) by (conclude_def OS ).
 assert (Out B J V) by (conclude lemma_ray3).
 assert (Col B B U) by ColR.
 assert (OS V H B U) by (perm_apply lemma_sameside2).
 assert (OS V v B U) by (conclude lemma_sameside2).
 assert (neq B U) by (conclude lemma_raystrict).
 assert (eq V v) by (conclude proposition_07).
 assert (Out B H V) by (conclude cn_equalitysub).
 assert (Col B H V) by (conclude lemma_rayimpliescollinear).
 assert (Col B J V) by (conclude lemma_rayimpliescollinear).
 assert (Col B C J) by (conclude lemma_rayimpliescollinear).
 assert (Col B A G) by (conclude lemma_rayimpliescollinear).
 assert (Col A B C) by ColR.
 contradict.
 }
close.
Qed.

End Euclid.


