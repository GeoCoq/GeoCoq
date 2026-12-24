Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paralleldef2B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_crisscross : 
   forall A B C D, 
   Par A C B D -> ~ CR A B C D ->
   CR A D B C.
Proof.
intros A B C D H H0.
assert (TP B D A C) by (conclude lemma_paralleldef2B).
assert (OS A C B D) by (conclude_def TP ).
assert (nCol A C B) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS A B E /\ Cong B E A B)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Col B D B) by (conclude_def Col ).
assert (nCol A B D) by (forward_using lemma_parallelNC).
assert (TS A B D E) by (conclude_def TS ).
assert (TS C B D E) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists F, (BetS C F E /\ Col B D F /\ nCol B D C)) by (conclude_def TS );destruct Tf as [F];spliter.
assert (nCol A B D) by (forward_using lemma_parallelNC).
assert (nCol A C D) by (forward_using lemma_parallelNC).
assert (nCol A C B) by (forward_using lemma_parallelNC).
assert ((eq B D \/ eq B F \/ eq D F \/ BetS D B F \/ BetS B D F \/ BetS B F D)) by (conclude_def Col ).
assert (CR A D B C).
by cases on (eq B D \/ eq B F \/ eq D F \/ BetS D B F \/ BetS B D F \/ BetS B F D).
{
 assert (~ ~ CR A D B C).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ CR A D B C).
  {
  intro.
  assert (Col C F E) by (conclude_def Col ).
  assert (Col A B E) by (conclude_def Col ).
  assert (Col E F C) by Perm.
  assert (Col E B C) by (conclude cn_equalitysub).
  assert (Col A C B) by ColR.
  assert (nCol A C B) by (forward_using lemma_parallelNC).
  contradict.
  }
 close.
 }
{
 assert (nCol A C B) by (forward_using lemma_parallelNC).
 assert (nCol A C F) by (conclude cn_equalitysub).
 assert (nCol C E A) by nColR.
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M F /\ BetS C M B)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
 assert (BetS A M D) by (conclude cn_equalitysub).
 assert (CR A D B C) by (conclude_def CR ).
 close.
 }
{
 assert (~ ~ CR A D B C).
  {
  intro.
  assert (nCol C E D) by nColR.
  let Tf:=fresh in
  assert (Tf:exists M, (BetS D M C /\ BetS E B M)) by (conclude postulate_Pasch_outer);destruct Tf as [M];spliter.
  assert (Col A B M) by ColR.
  assert (~ Meet C A B D) by (conclude_def Par ).
  assert (Col C A A) by (conclude_def Col ).
  assert (Col B B D) by ColR.
  assert (BetS A M B) by (conclude lemma_collinearbetween).
  assert (CR A B C D) by (conclude_def CR ).
  contradict.
  }
 close.
 }
{
 assert (nCol A C B) by (forward_using lemma_parallelNC).
 assert (nCol B E C) by nColR.
 let Tf:=fresh in
 assert (Tf:exists J, (BetS B J E /\ BetS C D J)) by (conclude postulate_Pasch_outer);destruct Tf as [J];spliter.
 assert (BetS A J E) by (conclude lemma_3_5b).
 assert (nCol A C B) by (forward_using lemma_parallelNC).
 assert (nCol A J C) by nColR.
 assert (BetS A B J) by (conclude axiom_innertransitivity).
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M D /\ BetS C M B)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
 assert (CR A D B C) by (conclude_def CR ).
 close.
 }
{
 assert (nCol A B D) by (forward_using lemma_parallelNC).
 assert (nCol A E D) by nColR.
 let Tf:=fresh in
 assert (Tf:exists Q, (BetS D Q A /\ BetS E F Q)) by (conclude postulate_Pasch_outer);destruct Tf as [Q];spliter.
 assert (Col F Q C) by ColR.
 assert (neq F D) by (forward_using lemma_betweennotequal).
 assert_diffs.
 assert (Par A C F D) by (conclude lemma_collinearparallel).
 assert (~ Meet A C F D) by (conclude_def Par ).
 assert (Col A C C) by (conclude_def Col ).
 assert (Col F F D) by ColR.
 assert_diffs.
 assert_diffs.
 assert (BetS C Q F) by (conclude lemma_collinearbetween).
 assert (nCol A C B) by (forward_using lemma_parallelNC).
 assert (nCol A E C) by nColR.
 assert (BetS C Q E) by (conclude lemma_3_6b).
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M Q /\ BetS C M B)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
 assert (BetS A M D) by (conclude lemma_3_6b).
 assert (CR A D B C) by (conclude_def CR ).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


