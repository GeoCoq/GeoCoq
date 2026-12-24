Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_paralleldef2A : 
   forall A B C D, 
   TP A B C D ->
   Par A B C D.
Proof.
intros A B C D H.
assert ((neq A B /\ neq C D /\ ~ Meet A B C D /\ OS C D A B)) by (conclude_def TP );split_hyps.
let Tf:=fresh in
assert (Tf:exists a b e, (Col A B a /\ Col A B b /\ BetS C a e /\ BetS D b e /\ nCol A B C /\ nCol A B D)) by (conclude_def OS );destruct Tf as [a[b[e]]];spliter.
assert (Col D b e) by (conclude_def Col ).
assert (~ eq a b).
 {
 intro.
 assert (Col D a e) by (conclude cn_equalitysub).
 assert (Col C D b) by ColR.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ Col C e D).
 {
 intro.
 assert (Col C D a) by ColR.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS C M b /\ BetS D M a)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
assert (Col C D C) by (conclude_def Col ).
assert (Col C D D) by (conclude_def Col ).
assert (Par A B C D) by (conclude_def Par ).
close.
Qed.

End Euclid.


