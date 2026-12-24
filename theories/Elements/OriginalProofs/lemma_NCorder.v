Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_NCorder : 
   forall A B C, 
   nCol A B C ->
   nCol B A C /\ nCol B C A /\ nCol C A B /\ nCol A C B /\ nCol C B A.
Proof.
intros A B C H.
assert (~ Col B A C).
 {
 intro.
 contradict.
 }
assert (~ Col B C A).
 {
 intro.
 contradict.
 }
assert (~ Col C A B).
 {
 intro.
 contradict.
 }
assert (~ Col A C B).
 {
 intro.
 contradict.
 }
assert (~ Col C B A).
 {
 intro.
 contradict.
 }
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma ncol_perm_213 : forall A B C,
  nCol A B C -> nCol B A C.
Proof.
intros; forward_using lemma_NCorder.
Qed.

Lemma ncol_perm_231 : forall A B C,
  nCol A B C -> nCol B C A.
Proof.
intros; forward_using lemma_NCorder.
Qed.

Lemma ncol_perm_312 : forall A B C,
  nCol A B C -> nCol C A B.
Proof.
intros; forward_using lemma_NCorder.
Qed.

Lemma ncol_perm_132 : forall A B C,
  nCol A B C -> nCol A C B.
Proof.
intros; forward_using lemma_NCorder.
Qed.

Lemma ncol_perm_321 : forall A B C,
  nCol A B C -> nCol C B A.
Proof.
intros; forward_using lemma_NCorder.
Qed.

End Euclid.

#[global]
Hint Resolve ncol_perm_213 ncol_perm_231 ncol_perm_312 ncol_perm_132 ncol_perm_321 : perm.
