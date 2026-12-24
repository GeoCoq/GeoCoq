Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_collinearparallel2 : 
   forall A B C D E F, 
   Par A B C D -> Col C D E -> Col C D F -> neq E F ->
   Par A B E F.
Proof.
intros A B C D E F H H0 H1 H2.
assert (nCol A C D) by (forward_using lemma_parallelNC).
assert (Par A B E F).
by cases on (eq E D \/ neq E D).
{
 assert (neq D F) by (conclude cn_equalitysub).
 assert (Par A B F D) by (conclude lemma_collinearparallel).
 assert (Col F D E).
 by cases on (eq C F \/ neq C F).
 {
  assert (Col F D E) by (conclude cn_equalitysub).
  close.
  }
 {
  assert (Col F D E) by ColR.
  close.
  }
(** cases *)
 assert (Par A B E F) by (conclude lemma_collinearparallel).
 close.
 }
{
 assert (Par A B D E) by (perm_apply lemma_collinearparallel).
 assert (Col D E F) by ColR.
 assert (Par A B F E) by (conclude lemma_collinearparallel).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


