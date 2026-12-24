Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_twolines2 : 
   forall A B C D P Q, 
   neq A B -> neq C D -> Col P A B -> Col P C D -> Col Q A B -> Col Q C D -> ~ (Col A C D /\ Col B C D) ->
   eq P Q.
Proof.
intros A B C D P Q H H0 H1 H2 H3 H4 H5.
assert (~ neq P Q).
 {
 intro.
 assert (Col P Q B) by ColR.
 assert (~ eq Q C).
  {
  intro.
  assert (Col Q P B) by (Perm).
  assert (Col Q P A) by ColR.
  assert (Col C P B) by (conclude cn_equalitysub).
  assert (Col C P A) by (conclude cn_equalitysub).
  assert (~ eq P C).
   {
   intro.
   assert (eq P Q) by (conclude cn_equalitysub).
   contradict.
   }
  assert (Col A C D) by ColR.
  assert (Col B C D) by ColR.
  contradict.
  }
 assert (Col B C D) by ColR.
 assert (~ eq B A).
  {
  intro.
  contradict.
  }
 assert (Col A C D) by ColR.
 contradict.
 }
close.
Qed.

End Euclid.


