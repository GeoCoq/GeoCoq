Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_inequalitysymmetric.

Section Euclid.

Context {Ax : euclidean_neutral}.

(** Permutation lemmas for [Meet], used by the [Perm] tactic: with
    [Hint Resolve], their compositions give the eight permutations which
    preserve [Meet]. *)

Lemma meet_perm_2134 : forall A B C D,
  Meet A B C D -> Meet B A C D.
Proof.
intros A B C D H; unfold Meet in *; destruct H as [X H]; spliter.
exists X; repeat split; Perm.
Qed.

Lemma meet_perm_1243 : forall A B C D,
  Meet A B C D -> Meet A B D C.
Proof.
intros A B C D H; unfold Meet in *; destruct H as [X H]; spliter.
exists X; repeat split; Perm.
Qed.

Lemma meet_perm_3412 : forall A B C D,
  Meet A B C D -> Meet C D A B.
Proof.
intros A B C D H; unfold Meet in *; destruct H as [X H]; spliter.
exists X; repeat split; Perm.
Qed.

End Euclid.

#[global]
Hint Resolve meet_perm_2134 meet_perm_1243 meet_perm_3412 : perm.
