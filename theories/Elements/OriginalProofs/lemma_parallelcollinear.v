Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelcollinear1.
Require Export GeoCoq.Elements.OriginalProofs.lemma_tarskiparallelflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelcollinear2.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_parallelcollinear : 
   forall A B C c d, 
   TP A B c d -> Col c d C -> neq C d ->
   TP A B C d.
Proof.
intros A B C c d H H0 H1.
assert ((neq A B /\ neq c d /\ ~ Meet A B c d /\ OS c d A B)) by (conclude_def TP );split_hyps.
assert ((eq c d \/ eq c C \/ eq d C \/ BetS d c C \/ BetS c d C \/ BetS c C d)) by (conclude_def Col ).
assert (TP A B C d).
by cases on (eq c d \/ eq c C \/ eq d C \/ BetS d c C \/ BetS c d C \/ BetS c C d).
{
 assert (~ ~ TP A B C d).
  {
  intro Hn.
  contradict.
  }
 close.
 }
{
 assert (TP A B C d) by (conclude cn_equalitysub).
 close.
 }
{
 assert (~ ~ TP A B C d).
  {
  intro Hn.
  contradict.
  }
 close.
 }
{
 assert (TP A B C d) by (conclude lemma_parallelcollinear1).
 close.
 }
{
 assert (TP A B C c) by (conclude lemma_parallelcollinear1).
 assert (TP A B d C) by (conclude lemma_parallelcollinear2).
 close.
 }
{
 assert (TP A B C d) by (conclude lemma_parallelcollinear2).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


