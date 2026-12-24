Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_samesidesymmetric : 
   forall A B P Q, 
   OS P Q A B ->
   OS Q P A B /\ OS P Q B A /\ OS Q P B A.
Proof.
intros A B P Q H.
let Tf:=fresh in
assert (Tf:exists E F G, (Col A B E /\ Col A B F /\ BetS P E G /\ BetS Q F G /\ nCol A B P /\ nCol A B Q)) by (conclude_def OS );destruct Tf as [E[F[G]]];spliter.
assert (OS Q P A B) by (conclude_def OS ).
assert (OS P Q B A) by (conclude_def OS ).
assert (OS Q P B A) by (conclude_def OS ).
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma os_perm_2134 : forall A B C D,
  OS A B C D -> OS B A C D.
Proof.
intros; forward_using lemma_samesidesymmetric.
Qed.

Lemma os_perm_1243 : forall A B C D,
  OS A B C D -> OS A B D C.
Proof.
intros; forward_using lemma_samesidesymmetric.
Qed.

Lemma os_perm_2143 : forall A B C D,
  OS A B C D -> OS B A D C.
Proof.
intros; forward_using lemma_samesidesymmetric.
Qed.

End Euclid.

#[global]
Hint Resolve os_perm_2134 os_perm_1243 os_perm_2143 : perm.
