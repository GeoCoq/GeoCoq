Require Export GeoCoq.Elements.OriginalProofs.lemma_midpointunique.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_rightangleNC : 
   forall A B C, 
   Per A B C ->
   nCol A B C.
Proof.
intros A B C H.
let Tf:=fresh in
assert (Tf:exists D, (BetS A B D /\ Cong A B D B /\ Cong A C D C /\ neq B C)) by (conclude_def Per );destruct Tf as [D];spliter.
assert (Midpoint A B D) by (conclude_def Midpoint ).
assert (~ BetS A C D).
 {
 intro.
 assert (Midpoint A C D) by (conclude_def Midpoint ).
 assert (eq B C) by (conclude lemma_midpointunique).
 contradict.
 }
assert (~ eq C A).
 {
 intro.
 assert (Cong C C D C) by (conclude cn_equalitysub).
 assert (~ neq D C).
  {
  intro.
  assert_diffs.
  contradict.
  }
 assert (eq D A) by (conclude cn_equalitytransitive).
 assert_diffs.
 contradict.
 }
assert (~ eq C D).
 {
 intro.
 assert (Cong A C D D) by (conclude cn_equalitysub).
 assert (~ neq A C).
  {
  intro.
  assert_diffs.
  contradict.
  }
 contradict.
 }
assert (~ BetS C A D).
 {
 intro.
 assert (~ Cong C A C D) by (conclude lemma_partnotequalwhole).
 contradict.
 }
assert (~ BetS A D C).
 {
 intro.
 assert (~ Cong C D C A) by (conclude lemma_partnotequalwhole).
 contradict.
 }
assert (~ Col A B C).
 {
 intro.
 assert (Col A C D) by ColR.
 assert ((eq A C \/ eq A D \/ eq C D \/ BetS C A D \/ BetS A C D \/ BetS A D C)) by (conclude_def Col ).
 assert (nCol A B C).
 by cases on (eq A C \/ eq A D \/ eq C D \/ BetS C A D \/ BetS A C D \/ BetS A D C).
 {
  assert (~ Col A B C).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ Col A B C).
   {
   intro.
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (~ Col A B C).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ Col A B C).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ Col A B C).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ Col A B C).
   {
   intro.
   contradict.
   }
  close.
  }
(* cases *)
 contradict.
 }
close.
Qed.

End Euclid.
