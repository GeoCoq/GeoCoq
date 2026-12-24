Require Export GeoCoq.Elements.OriginalProofs.lemma_ray1.
Require Export GeoCoq.Elements.OriginalProofs.lemma_interior5.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_8_3 : 
   forall A B C D, 
   Per A B C -> Out B C D ->
   Per A B D.
Proof.
intros A B C D H H0.
let Tf:=fresh in
assert (Tf:exists E, (BetS A B E /\ Cong A B E B /\ Cong A C E C /\ neq B C)) by (conclude_def Per );destruct Tf as [E];spliter.
assert (Cong B C B C) by (conclude cn_congruencereflexive).
assert (Cong C D C D) by (conclude cn_congruencereflexive).
assert ((BetS B D C \/ eq C D \/ BetS B C D)) by (conclude lemma_ray1).
assert (Per A B D).
by cases on (BetS B D C \/ eq C D \/ BetS B C D).
{
 assert (Cong B D B D) by (conclude cn_congruencereflexive).
 assert (Cong D C D C) by (conclude cn_congruencereflexive).
 assert (Cong A D E D) by (perm_apply lemma_interior5).
 assert_diffs.
 assert (Per A B D) by (conclude_def Per ).
 close.
 }
{
 assert (Per A B D) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Cong A D E D) by (conclude axiom_5_line).
 assert_diffs.
 assert (Per A B D) by (conclude_def Per ).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


