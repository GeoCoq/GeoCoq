Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_collinearparallel : 
   forall A B C c d, 
   Par A B c d -> Col c d C -> neq C d ->
   Par A B C d.
Proof.
intros A B C c d H H0 H1.
let Tf:=fresh in
assert (Tf:exists R a b p q, (neq A B /\ neq c d /\ Col A B a /\ Col A B b /\ neq a b /\ Col c d p /\ Col c d q /\ neq p q /\ ~ Meet A B c d /\ BetS a R q /\ BetS p R b)) by (conclude_def Par );destruct Tf as [R[a[b[p[q]]]]];spliter.
assert (Col C d p) by ColR.
assert (Col C d q) by ColR.
assert (~ Meet A B C d).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists E, (neq A B /\ neq C d /\ Col A B E /\ Col C d E)) by (conclude_def Meet );destruct Tf as [E];spliter.
 assert (Col c d E) by ColR.
 assert (Meet A B c d) by (conclude_def Meet ).
 contradict.
 }
assert (Par A B C d) by (conclude_def Par ).
close.
Qed.

End Euclid.


