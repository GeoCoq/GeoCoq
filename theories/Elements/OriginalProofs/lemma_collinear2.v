Require Export GeoCoq.Elements.OriginalProofs.lemma_equalitysymmetric.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_collinear2 : 
   forall A B C, 
   Col A B C ->
   Col B C A.
Proof.
intros A B C H.
assert ((eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B)) by (conclude_def Col ).
assert (Col B C A).
by cases on (eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B).
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
{
 assert (Col B C A) by (conclude_def Col ).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


