Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_inequalitysymmetric.

Section Euclid.

Context {Ax1 : euclidean_neutral}.

Lemma lemma_tarskiparallelflip : 
   forall A B C D, 
   TP A B C D ->
   TP B A C D /\ TP A B D C /\ TP B A D C.
Proof.
intros A B C D H.
assert ((neq A B /\ neq C D /\ ~ Meet A B C D /\ OS C D A B)) by (conclude_def TP );split_hyps.
assert (~ Meet A B D C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists T, (neq A B /\ neq D C /\ Col A B T /\ Col D C T)) by (conclude_def Meet );destruct Tf as [T];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (TP A B D C) by (conclude_def TP ).
assert (~ Meet B A C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists T, (neq B A /\ neq C D /\ Col B A T /\ Col C D T)) by (conclude_def Meet );destruct Tf as [T];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (TP B A C D) by (conclude_def TP ).
assert (~ Meet B A D C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists T, (neq B A /\ neq D C /\ Col B A T /\ Col D C T)) by (conclude_def Meet );destruct Tf as [T];spliter.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (TP B A D C) by (conclude_def TP ).
let Tf:=fresh in
assert (Tf:exists Q P R, (Col A B P /\ Col A B R /\ BetS C P Q /\ BetS D R Q /\ nCol A B C /\ nCol A B D)) by (conclude_def OS );destruct Tf as [P[Q[R]]];spliter.
close.
Qed.

(** Permutation lemmas, used by the [Perm] tactic. *)

Lemma tp_perm_2134 : forall A B C D,
  TP A B C D -> TP B A C D.
Proof.
intros; forward_using lemma_tarskiparallelflip.
Qed.

Lemma tp_perm_1243 : forall A B C D,
  TP A B C D -> TP A B D C.
Proof.
intros; forward_using lemma_tarskiparallelflip.
Qed.

Lemma tp_perm_2143 : forall A B C D,
  TP A B C D -> TP B A D C.
Proof.
intros; forward_using lemma_tarskiparallelflip.
Qed.

End Euclid.

#[global]
Hint Resolve tp_perm_2134 tp_perm_1243 tp_perm_2143 : perm.
