Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paralleldef2B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_diagonalsmeet : 
   forall A B C D, 
   PG A B C D ->
   exists X, BetS A X C /\ BetS B X D.
Proof.
intros A B C D H.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
let Tf:=fresh in
assert (Tf:exists a b c d m, (neq A B /\ neq C D /\ Col A B a /\ Col A B b /\ neq a b /\ Col C D c /\ Col C D d /\ neq c d /\ ~ Meet A B C D /\ BetS a m d /\ BetS c m b)) by (conclude_def Par );destruct Tf as [a[b[c[d[m]]]]];spliter.
assert (TP C D A B) by (conclude lemma_paralleldef2B).
assert (OS A B C D) by (conclude_def TP ).
assert (Col D C D) by (conclude_def Col ).
assert (~ eq A D).
 {
 intro.
 assert (Col D C A) by (conclude cn_equalitysub).
 assert (Col A B A) by (conclude_def Col ).
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS A D E /\ Cong D E A D)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (~ Col D C A).
 {
 intro.
 assert (Col A B A) by (conclude_def Col ).
 assert (Meet A B C D) by (conclude_def Meet ).
 assert (~ Meet A B C D) by (conclude_def Par ).
 contradict.
 }
assert (TS A D C E) by (conclude_def TS ).
assert (TS B D C E) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists F, (BetS B F E /\ Col D C F /\ nCol D C B)) by (conclude_def TS );destruct Tf as [F];spliter.
assert (Col E D A) by (conclude_def Col ).
assert (~ Meet A D B C) by (conclude_def Par ).
assert (~ eq B C).
 {
 intro.
 assert (Col D B C) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists S, (BetS B C S /\ Cong C S B C)) by (conclude lemma_extension);destruct Tf as [S];spliter.
assert (Col S C B) by (conclude_def Col ).
assert (~ Meet E A S B).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists R, (neq E A /\ neq S B /\ Col E A R /\ Col S B R)) by (conclude_def Meet );destruct Tf as [R];spliter.
 assert (Col B C S) by (conclude_def Col ).
 assert (Col B C R).
 by cases on (eq B R \/ neq B R).
 {
  assert (Col B C R) by (conclude_def Col ).
  close.
  }
 {
  assert (Col B C R) by (perm_apply lemma_collinear4).
  close.
  }
(** cases *)
 assert (Col A D E) by (conclude_def Col ).
 assert (Col A D R) by (conclude lemma_collinear4).
 assert (Meet A D B C) by (conclude_def Meet ).
 contradict.
 }
assert_diffs.
assert (BetS D F C) by (conclude lemma_collinearbetween).
assert (~ Col E A C).
 {
 intro.
 assert (Col B C S) by (conclude_def Col ).
 assert (Meet E A S B) by (conclude_def Meet ).
 contradict.
 }
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS C H A /\ BetS E F H)) by (conclude postulate_Pasch_outer);destruct Tf as [H];spliter.
assert (Col E F H) by (conclude_def Col ).
assert (Col E F B) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists R, (BetS A E R /\ Cong E R A E)) by (conclude lemma_extension);destruct Tf as [R];spliter.
assert (Col A E R) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists T, (BetS C B T /\ Cong B T C B)) by (conclude lemma_extension);destruct Tf as [T];spliter.
assert (~ Meet A R T C).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists p, (neq A R /\ neq T C /\ Col A R p /\ Col T C p)) by (conclude_def Meet );destruct Tf as [p];spliter.
 assert (Col A E R) by (conclude_def Col ).
 assert (Col C B T) by (conclude_def Col ).
 assert (Col A D E) by (conclude_def Col ).
 assert (Col A R A) by (conclude_def Col ).
 assert (Col A E R) by (conclude_def Col ).
 assert (Col A R D) by (perm_apply lemma_collinear4).
 assert (Col A D p) by (conclude lemma_collinear5).
 assert (Col C B p) by (conclude lemma_collinear4).
 assert (Meet A D B C) by (conclude_def Meet ).
 contradict.
 }
assert (Col T B C) by (conclude_def Col ).
assert (Col E B H) by (perm_apply lemma_collinear4).
assert_diffs.
assert (BetS E H B) by (conclude lemma_collinearbetween).
assert (~ Col B E A).
 {
 intro.
 assert (Col A D E) by (conclude_def Col ).
 assert (Col A D B) by (conclude lemma_collinear4).
 assert (Col B C B) by (conclude_def Col ).
 assert (Meet A D B C) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS B M D /\ BetS A M H)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
assert (BetS A M C) by (conclude lemma_3_6b).
close.
Qed.

End Euclid.


