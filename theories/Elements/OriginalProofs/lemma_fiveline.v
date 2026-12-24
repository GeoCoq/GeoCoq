Require Export GeoCoq.Elements.OriginalProofs.lemma_betweennesspreserved.
Require Export GeoCoq.Elements.OriginalProofs.lemma_interior5.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_fiveline : 
   forall A B C D a b c d, 
   Col A B C -> Cong A B a b -> Cong B C b c -> Cong A D a d -> Cong C D c d -> Cong A C a c -> neq A C ->
   Cong B D b d.
Proof.
intros A B C D a b c d H H0 H1 H2 H3 H4 H5.
assert ((eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B)) by (conclude_def Col ).
assert (Cong B D b d).
by cases on (eq A B \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B).
{
 assert (Cong B B a b) by (conclude cn_equalitysub).
 assert (~ neq a b).
  {
  intro.
  assert_diffs.
  contradict.
  }
 assert (Cong B D a d) by (conclude cn_equalitysub).
 assert (Cong B D b d) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Cong B B b c) by (conclude cn_equalitysub).
 assert (~ neq b c).
  {
  intro.
  assert_diffs.
  contradict.
  }
 assert (Cong B D c d) by (conclude cn_equalitysub).
 assert (Cong B D b d) by (conclude cn_equalitysub).
 close.
 }
{
 assert (BetS c a b) by (conclude lemma_betweennesspreserved).
 assert (Cong D B d b) by (conclude axiom_5_line).
 close.
 }
{
 assert (BetS a b c) by (conclude lemma_betweennesspreserved).
 assert (Cong B D b d) by (conclude lemma_interior5).
 close.
 }
{
 assert (BetS a c b) by (conclude lemma_betweennesspreserved).
 assert (Cong D B d b) by (conclude axiom_5_line).
 close.
 }
(* cases *)
close.
Qed.

End Euclid.
