Require Export GeoCoq.Elements.OriginalProofs.lemma_congruencetransitive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_betweennesspreserved.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_collinearitypreserved : 
   forall A B C a b c, 
   Col A B C -> Cong A B a b -> Cong A C a c -> Cong B C b c ->
   Col a b c.
Proof.
intros A B C a b c H H0 H1 H2.
assert (Cong C B B C) by (conclude cn_equalityreverse).
assert (Cong C B b c) by (conclude lemma_congruencetransitive).
assert (Cong b c c b) by (conclude cn_equalityreverse).
assert (Cong C B c b) by (conclude lemma_congruencetransitive).
assert (Cong a b b a) by (conclude cn_equalityreverse).
assert (Cong A B b a) by (conclude lemma_congruencetransitive).
assert (Cong A B B A) by (conclude cn_equalityreverse).
assert (Cong B A b a) by (conclude lemma_congruencetransitive).
assert ((eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B)) by (conclude_def Col ).
assert (Col a b c).
by cases on (eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B).
{
 assert (Cong A A a b) by (conclude cn_equalitysub).
 assert (~ neq a b).
  {
  intro.
  assert (neq A A) by (conclude axiom_nocollapse).
  contradict.
  }
 assert (eq a b) by (conclude cn_stability).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
{
 assert (Cong A A a c) by (conclude cn_equalitysub).
 assert (~ neq a c).
  {
  intro.
  assert (neq A A) by (conclude axiom_nocollapse).
  contradict.
  }
 assert (eq a c) by (conclude cn_stability).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
{
 assert (Cong B B b c) by (conclude cn_equalitysub).
 assert (~ neq b c).
  {
  intro.
  assert (neq B B) by (conclude axiom_nocollapse).
  contradict.
  }
 assert (eq b c) by (conclude cn_stability).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
{
 assert (BetS b a c) by (conclude lemma_betweennesspreserved).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
{
 assert (BetS a b c) by (conclude lemma_betweennesspreserved).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
{
 assert (BetS a c b) by (conclude lemma_betweennesspreserved).
 assert (Col a b c) by (conclude_def Col ).
 close.
 }
(* cases *)
close.
Qed.

End Euclid.
