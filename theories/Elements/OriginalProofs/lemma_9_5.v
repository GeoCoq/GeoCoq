Require Export GeoCoq.Elements.OriginalProofs.lemma_ray1.
Require Export GeoCoq.Elements.OriginalProofs.lemma_rayimpliescollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_9_5a.
Require Export GeoCoq.Elements.OriginalProofs.lemma_9_5b.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_9_5 : 
   forall A B C P Q R, 
   TS P A B C -> Out R Q P -> Col A B R ->
   TS Q A B C.
Proof.
intros A B C P Q R H H0 H1.
assert ((BetS R P Q \/ eq Q P \/ BetS R Q P)) by (conclude lemma_ray1).
assert (TS Q A B C).
by cases on (nCol C P R \/ Col C P R).
{
 assert (TS Q A B C).
 by cases on (BetS R P Q \/ eq Q P \/ BetS R Q P).
 {
  assert (~ Col R Q C).
   {
   intro.
   assert (Col R Q P) by (conclude lemma_rayimpliescollinear).
   assert (Col C P R) by ColR.
   contradict.
   }
  assert (TS Q A B C) by (conclude lemma_9_5a).
  close.
  }
 {
  assert (TS Q A B C) by (conclude cn_equalitysub).
  close.
  }
 {
  assert (TS Q A B C) by (conclude lemma_9_5b).
  close.
  }
(** cases *)
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists L, (BetS P L C /\ Col A B L /\ nCol A B P)) by (conclude_def TS );destruct Tf as [L];spliter.
 assert (Col R Q P) by (conclude lemma_rayimpliescollinear).
 assert (~ eq A B).
  {
  intro.
  contradict.
  }
 assert (~ neq L R).
  {
  intro.
  assert (~ neq R B).
   {
   intro.
   assert (Col A B P) by ColR.
   contradict.
   }
  assert (neq R A) by (conclude cn_equalitysub).
  assert (Col A B P) by ColR.
  contradict.
  }
 assert (BetS P R C) by (conclude cn_equalitysub).
 assert (BetS C R Q).
 by cases on (BetS R P Q \/ eq Q P \/ BetS R Q P).
 {
  assert (BetS C R Q) by (conclude lemma_3_7b).
  close.
  }
 {
  assert (BetS C R Q) by (conclude cn_equalitysub).
  close.
  }
 {
  assert (BetS C R Q) by (conclude axiom_innertransitivity).
  close.
  }
(** cases *)
 assert (~ Col A B Q).
  {
  intro.
  assert (Col R Q P) by (conclude lemma_rayimpliescollinear).
  assert (~ neq R B).
   {
   intro.
   assert (Col A B P) by ColR.
   contradict.
   }
  assert (neq R A) by (conclude cn_equalitysub).
  assert (Col A B P) by ColR.
  contradict.
  }
 assert (TS Q A B C) by (conclude_def TS ).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


