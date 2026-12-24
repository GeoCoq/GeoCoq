Require Export GeoCoq.Elements.OriginalProofs.lemma_8_2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_8_3.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_collinearright : 
   forall A B C D, 
   Per A B D -> Col A B C -> neq C B ->
   Per C B D.
Proof.
intros A B C D H H0 H1.
assert ((eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B)) by (conclude_def Col ).
assert (nCol A B D) by (conclude lemma_rightangleNC).
assert (~ eq A B).
 {
 intro.
 assert (nCol A A D) by (conclude cn_equalitysub).
 contradict.
 }
assert (Per D B A) by (Perm).
assert (Per D B C).
by cases on (eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B).
{
 assert (~ ~ Per D B C).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (Per D B C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (~ ~ Per D B C).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (Out B A C) by (conclude lemma_ray4).
 assert (Per D B C) by (conclude lemma_8_3).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists E, (BetS A B E /\ Cong A B E B /\ Cong A D E D /\ neq B D)) by (conclude_def Per );destruct Tf as [E];spliter.
 assert (Per E B D) by (conclude_def Per ).
 assert (Out B E C) by (conclude_def Out ).
 assert (Per D B C) by (conclude lemma_8_3).
 close.
 }
{
 assert (Out B C A) by (conclude lemma_ray4).
 assert (Out B A C) by (conclude lemma_ray5).
 assert (Per D B C) by (conclude lemma_8_3).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


