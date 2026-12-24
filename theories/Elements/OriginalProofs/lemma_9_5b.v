Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_9_5b : 
   forall A B C P Q R, 
   TS P A B C -> BetS R Q P -> nCol C P R -> Col A B R ->
   TS Q A B C.
Proof.
intros A B C P Q R H H0 H1 H2.
let Tf:=fresh in
assert (Tf:exists S, (BetS P S C /\ Col A B S /\ nCol A B P)) by (conclude_def TS );destruct Tf as [S];spliter.
let Tf:=fresh in
assert (Tf:exists F, (BetS C F Q /\ BetS R F S)) by (conclude postulate_Pasch_inner);destruct Tf as [F];spliter.
assert (Col R S F) by (conclude_def Col ).
assert (~ eq A B).
 {
 intro.
 assert (Col A B P) by (conclude_def Col ).
 contradict.
 }
assert (Col R S B) by (perm_apply lemma_collinear4).
assert_diffs.
assert (Col S B F) by (perm_apply lemma_collinear4).
assert (Col A B F).
by cases on (eq S B \/ neq S B).
{
 assert (Col R S F) by (conclude_def Col ).
 assert (Col R B F) by (conclude cn_equalitysub).
 assert (~ eq R B).
  {
  intro.
  assert (eq R S) by (conclude cn_equalitysub).
  assert (neq R B) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Col B F A) by (conclude lemma_collinear4).
 close.
 }
{
 assert (Col B A F) by (conclude lemma_collinear4).
 close.
 }
(** cases *)
assert (~ Col A B Q).
 {
 intro.
 assert (Col B R Q) by (perm_apply lemma_collinear4).
 assert (Col B R F) by (conclude lemma_collinear4).
 assert (Col R Q F).
 by cases on (eq B R \/ neq B R).
 {
  assert (~ eq A R).
   {
   intro.
   assert (eq A B) by (conclude cn_equalitysub).
   contradict.
   }
  assert (Col A R F) by (conclude lemma_collinear4).
  assert (Col A R Q) by (conclude lemma_collinear4).
  assert (Col R Q F) by (perm_apply lemma_collinear4).
  close.
  }
 {
  assert (Col R Q F) by (conclude lemma_collinear4).
  close.
  }
(** cases *)
 assert (Col C F Q) by (conclude_def Col ).
 assert (Col Q R C) by (conclude lemma_collinear4).
 assert (Col R Q P) by (conclude_def Col ).
 assert (Col R C P) by (conclude lemma_collinear4).
 contradict.
 }
assert (TS Q A B C) by (conclude_def TS ).
close.
Qed.

End Euclid.


