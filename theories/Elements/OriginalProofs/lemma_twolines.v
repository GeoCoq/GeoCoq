Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_twolines : 
   forall A B C D E F, 
   Cut A B C D E -> Cut A B C D F -> nCol B C D ->
   eq E F.
Proof.
intros A B C D E F H H0 H1.
assert ((BetS A E B /\ BetS C E D /\ nCol A B C /\ nCol A B D)) by (conclude_def Cut );split_hyps.
assert ((BetS A F B /\ BetS C F D /\ nCol A B C /\ nCol A B D)) by (conclude_def Cut );split_hyps.
assert (~ neq E F).
 {
 intro.
 assert (~ eq F B).
  {
  intro.
  assert (Col F C D) by (conclude_def Col ).
  assert (Col B C D) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Col B C D) by ColR.
 contradict.
 }
close.
Qed.

End Euclid.


