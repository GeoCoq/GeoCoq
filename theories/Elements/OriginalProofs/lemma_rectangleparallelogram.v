Require Export GeoCoq.Elements.OriginalProofs.lemma_8_7.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_rectangleparallelogram : 
   forall A B C D, 
   RE A B C D ->
   PG A B C D.
Proof.
intros A B C D H.
assert ((Per D A B /\ Per A B C /\ Per B C D /\ Per C D A /\ CR A C B D)) by (conclude_def RE );split_hyps.
assert (nCol D A B) by (conclude lemma_rightangleNC).
assert (nCol A B C) by (conclude lemma_rightangleNC).
assert (nCol C D A) by (conclude lemma_rightangleNC).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (~ Meet A B C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists P, (neq A B /\ neq C D /\ Col A B P /\ Col C D P)) by (conclude_def Meet );destruct Tf as [P];spliter.
 assert (~ eq A P).
  {
  intro.
  assert (Col C D A) by (conclude cn_equalitysub).
  contradict.
  }
 assert (~ eq D P).
  {
  intro.
  assert (Col A B D) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Per P A D) by (conclude lemma_collinearright).
 assert (Per P D A) by (conclude lemma_collinearright).
 assert (~ Per P A D) by (conclude lemma_8_7).
 contradict.
 }
assert (neq D C) by (forward_using lemma_NCdistinct).
assert (Col A B A) by (conclude_def Col ).
assert (Col A B B) by (conclude_def Col ).
assert (Col C D C) by (conclude_def Col ).
assert (Col C D D) by (conclude_def Col ).
assert_diffs.
assert_diffs.
assert (Par A B C D) by (conclude_def Par ).
assert (~ Meet A D B C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists P, (neq A D /\ neq B C /\ Col A D P /\ Col B C P)) by (conclude_def Meet );destruct Tf as [P];spliter.
 assert (~ eq A P).
  {
  intro.
  assert (Col B C A) by (conclude cn_equalitysub).
  contradict.
  }
 assert (~ eq B P).
  {
  intro.
  assert (Col A D B) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Per P A B) by (conclude lemma_collinearright).
 assert (Per P B A) by (conclude lemma_collinearright).
 assert (~ Per P B A) by (conclude lemma_8_7).
 contradict.
 }
assert (neq A D) by (forward_using lemma_NCdistinct).
assert (neq B C) by (forward_using lemma_NCdistinct).
assert (Col A D A) by (conclude_def Col ).
assert (Col A D D) by (conclude_def Col ).
assert (Col B C B) by (conclude_def Col ).
assert (Col B C C) by (conclude_def Col ).
assert_diffs.
assert_diffs.
assert (Par A D B C) by (conclude_def Par ).
assert (PG A B C D) by (conclude_def PG ).
close.
Qed.

End Euclid.


