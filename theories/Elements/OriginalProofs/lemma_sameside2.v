Require Export GeoCoq.Elements.OriginalProofs.lemma_rayimpliescollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ray1.
Require Export GeoCoq.Elements.OriginalProofs.lemma_raystrict.
Require Export GeoCoq.Elements.OriginalProofs.lemma_9_5b.
Require Export GeoCoq.Elements.OriginalProofs.lemma_9_5a.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_sameside2 : 
   forall A B C E F G, 
   OS E F A C -> Col A B C -> Out B F G ->
   OS E G A C.
Proof.
intros A B C E F G H H0 H1.
let Tf:=fresh in
assert (Tf:exists Q U V, (Col A C U /\ Col A C V /\ BetS E U Q /\ BetS F V Q /\ nCol A C E /\ nCol A C F)) by (conclude_def OS );destruct Tf as [Q[U[V]]];spliter.
assert (TS F A C Q) by (conclude_def TS ).
assert (~ eq A C).
 {
 intro.
 contradict.
 }
assert (Col B F G) by (conclude lemma_rayimpliescollinear).
assert (~ ~ TS G A C Q).
 {
 intro.
 assert (~ eq F G).
  {
  intro.
  assert (TS G A C Q) by (conclude cn_equalitysub).
  contradict.
  }
 assert (~ eq B V).
  {
  intro.
  assert (BetS F B Q) by (conclude cn_equalitysub).
  assert ((BetS B G F \/ eq F G \/ BetS B F G)) by (conclude lemma_ray1).
  assert (BetS G B Q).
  by cases on (BetS B G F \/ eq F G \/ BetS B F G).
  {
   assert (BetS G B Q) by (conclude lemma_3_6a).
   close.
   }
  {
   assert (~ ~ BetS G B Q).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (BetS G B Q) by (conclude lemma_3_7a).
   close.
   }
(** cases *)
  assert (~ Col A C G).
   {
   intro.
   assert (~ neq B C).
    {
    intro.
    assert (Col A C F) by ColR.
    contradict.
    }
   assert (Col A B G) by (conclude cn_equalitysub).
   assert (neq A B) by (conclude cn_equalitysub).
   assert (Col A B F) by ColR.
   assert (Col A C F) by (conclude cn_equalitysub).
   contradict.
   }
  assert (TS G A C Q) by (conclude_def TS ).
  contradict.
  }
 assert (~ Col Q F B).
  {
  intro.
  assert (~ neq V C).
   {
   intro.
   assert (Col A C F) by ColR.
   contradict.
   }
  assert (neq A V) by (conclude cn_equalitysub).
  assert (Col A C F) by ColR.
  contradict.
  }
 assert ((BetS B G F \/ eq F G \/ BetS B F G)) by (conclude lemma_ray1).
 assert (TS G A C Q).
 by cases on (BetS B G F \/ eq F G \/ BetS B F G).
 {
  assert (TS G A C Q) by (conclude lemma_9_5b).
  close.
  }
 {
  assert (TS G A C Q) by (conclude cn_equalitysub).
  close.
  }
 {
  assert (~ Col B G Q).
   {
   intro.
   assert (Col Q F B) by ColR.
   contradict.
   }
  assert (TS G A C Q) by (conclude lemma_9_5a).
  close.
  }
(** cases *)
 contradict.
 }
rename_H H;
let Tf:=fresh in
assert (Tf:exists H, (BetS G H Q /\ Col A C H /\ nCol A C G)) by (conclude_def TS );destruct Tf as [H];spliter.
assert (OS E G A C) by (conclude_def OS ).
close.
Qed.

End Euclid.


