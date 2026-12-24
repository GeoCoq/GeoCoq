Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_collinear5 : 
   forall A B C D E, 
   neq A B -> Col A B C -> Col A B D -> Col A B E ->
   Col C D E.
Proof.
intros A B C D E H H0 H1 H2.
assert (Col C D E).
by cases on (neq B C \/ eq B C).
{
 assert (Col C D E) by ColR.
 close.
 }
{
 assert (Col B D E) by ColR.
 assert (Col C D E) by (conclude cn_equalitysub).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


