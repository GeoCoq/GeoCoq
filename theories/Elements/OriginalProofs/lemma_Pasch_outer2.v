Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_Pasch_outer2 : 
   forall A B C P Q, 
   BetS A P C -> BetS B C Q -> nCol B P A ->
   exists X, BetS A X Q /\ BetS B P X.
Proof.
intros A B C P Q H H0 H1.
assert (~ Col B Q A).
 {
 intro.
 assert (Col B C Q) by (conclude_def Col ).
 assert (Col B Q C) by (Perm).
 assert (~ eq Q A).
  {
  intro.
  assert (Col B A C) by (conclude cn_equalitysub).
  assert (Col B P A) by ColR.
  contradict.
  }
 assert (Col B P A) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS A E Q /\ BetS B P E)) by (conclude postulate_Pasch_outer);destruct Tf as [E];spliter.
close.
Qed.

End Euclid.


