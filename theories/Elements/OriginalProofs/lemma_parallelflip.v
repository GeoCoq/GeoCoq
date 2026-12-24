Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_inequalitysymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_meetpermute.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_parallelflip : 
   forall A B C D, 
   Par A B C D ->
   Par B A C D /\ Par A B D C /\ Par B A D C.
Proof.
intros A B C D H.
let Tf:=fresh in
assert (Tf:exists M a b c d, (neq A B /\ neq C D /\ Col A B a /\ Col A B b /\ neq a b /\ Col C D c /\ Col C D d /\ neq c d /\ ~ Meet A B C D /\ BetS a M d /\ BetS c M b)) by (conclude_def Par );destruct Tf as [M[a[b[c[d]]]]];spliter.
assert (~ Meet A B D C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists P, (neq A B /\ neq D C /\ Col A B P /\ Col D C P)) by (conclude_def Meet );destruct Tf as [P];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ Meet B A C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists P, (neq B A /\ neq C D /\ Col B A P /\ Col C D P)) by (conclude_def Meet );destruct Tf as [P];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ Meet B A D C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists P, (neq B A /\ neq D C /\ Col B A P /\ Col D C P)) by (conclude_def Meet );destruct Tf as [P];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (Par B A C D) by (conclude_def Par ).
assert (Par A B D C) by (conclude_def Par ).
assert (Par B A D C) by (conclude_def Par ).
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma par_perm_2134 : forall A B C D,
  Par A B C D -> Par B A C D.
Proof.
intros; forward_using lemma_parallelflip.
Qed.

Lemma par_perm_1243 : forall A B C D,
  Par A B C D -> Par A B D C.
Proof.
intros; forward_using lemma_parallelflip.
Qed.

Lemma par_perm_2143 : forall A B C D,
  Par A B C D -> Par B A D C.
Proof.
intros; forward_using lemma_parallelflip.
Qed.

End Euclid.

#[global]
Hint Resolve par_perm_2134 par_perm_1243 par_perm_2143 : perm.
