Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear1.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_collinearorder : 
   forall A B C, 
   Col A B C ->
   Col B A C /\ Col B C A /\ Col C A B /\ Col A C B /\ Col C B A.
Proof.
intros A B C H.
assert (Col B C A) by (conclude lemma_collinear2).
assert (Col C A B) by (conclude lemma_collinear2).
assert (Col B A C) by (conclude lemma_collinear1).
assert (Col A C B) by (conclude lemma_collinear2).
assert (Col C B A) by (conclude lemma_collinear2).
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma col_perm_213 : forall A B C,
  Col A B C -> Col B A C.
Proof.
intros; forward_using lemma_collinearorder.
Qed.

Lemma col_perm_231 : forall A B C,
  Col A B C -> Col B C A.
Proof.
intros; forward_using lemma_collinearorder.
Qed.

Lemma col_perm_312 : forall A B C,
  Col A B C -> Col C A B.
Proof.
intros; forward_using lemma_collinearorder.
Qed.

Lemma col_perm_132 : forall A B C,
  Col A B C -> Col A C B.
Proof.
intros; forward_using lemma_collinearorder.
Qed.

Lemma col_perm_321 : forall A B C,
  Col A B C -> Col C B A.
Proof.
intros; forward_using lemma_collinearorder.
Qed.

End Euclid.

#[global]
Hint Resolve col_perm_213 col_perm_231 col_perm_312 col_perm_132 col_perm_321 : perm.
