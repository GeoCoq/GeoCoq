Require Export GeoCoq.Elements.OriginalProofs.lemma_congruencetransitive.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_congruenceflip : 
   forall A B C D, 
   Cong A B C D ->
   Cong B A D C /\ Cong B A C D /\ Cong A B D C.
Proof.
intros A B C D H.
assert (Cong B A A B) by (conclude cn_equalityreverse).
assert (Cong C D D C) by (conclude cn_equalityreverse).
assert (Cong B A C D) by (conclude lemma_congruencetransitive).
assert (Cong A B D C) by (conclude lemma_congruencetransitive).
assert (Cong B A D C) by (conclude lemma_congruencetransitive).
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma cong_perm_2143 : forall A B C D,
  Cong A B C D -> Cong B A D C.
Proof.
intros; forward_using lemma_congruenceflip.
Qed.

Lemma cong_perm_2134 : forall A B C D,
  Cong A B C D -> Cong B A C D.
Proof.
intros; forward_using lemma_congruenceflip.
Qed.

Lemma cong_perm_1243 : forall A B C D,
  Cong A B C D -> Cong A B D C.
Proof.
intros; forward_using lemma_congruenceflip.
Qed.

End Euclid.

#[global]
Hint Resolve cong_perm_2143 cong_perm_2134 cong_perm_1243 : perm.
