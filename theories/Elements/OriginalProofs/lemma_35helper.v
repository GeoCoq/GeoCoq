Require Export GeoCoq.Elements.OriginalProofs.proposition_34.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax1 : euclidean_euclidean ERC}.

Lemma lemma_35helper : 
   forall A B C D E F, 
   PG A B C D -> PG E B C F -> BetS A D F -> Col A E F ->
   BetS A E F.
Proof.
intros A B C D E F H H0 H1 H2.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert ((Par E B C F /\ Par E F B C)) by (conclude_def PG );split_hyps.
assert (Cong A D B C) by (forward_using proposition_34).
assert (Cong E F B C) by (forward_using proposition_34).
assert (Cong A D E F) by (conclude lemma_congruencetransitive).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists m, (BetS E m C /\ BetS B m F)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
assert (nCol A D B) by (forward_using lemma_parallelNC).
assert (nCol A F B) by nColR.
let Tf:=fresh in
assert (Tf:exists Q, (BetS B Q F /\ BetS A M Q)) by (conclude postulate_Pasch_outer);destruct Tf as [Q];spliter.
assert (Col F A A) by (conclude_def Col ).
assert (Col C C B) by ColR.
assert (neq F A) by (forward_using lemma_betweennotequal).
assert (neq B C) by (conclude_def Par ).
assert_diffs.
assert (~ Meet F A C B).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists p, (neq F A /\ neq C B /\ Col F A p /\ Col C B p)) by (conclude_def Meet );destruct Tf as [p];spliter.
 assert (Col A D p) by ColR.
 assert (Meet A D B C) by (conclude_def Meet ).
 assert (~ Meet A D B C) by (conclude_def Par ).
 contradict.
 }
assert (~ Meet A D B C) by (conclude_def Par ).
assert (Col A C Q) by ColR.
assert_diffs.
assert_diffs.
assert (BetS A Q C) by (conclude lemma_collinearbetween).
assert (~ eq A E).
 {
 intro.
 assert (Cong A F A F) by (conclude cn_congruencereflexive).
 assert (Cong A F E F) by (conclude cn_equalitysub).
 assert (Cong A F A D) by (conclude lemma_congruencetransitive).
 assert (Cong A D A D) by (conclude cn_congruencereflexive).
 assert (Lt A D A F) by (conclude_def Lt ).
 assert (Lt A F A F) by (conclude lemma_lessthancongruence2).
 assert (~ Lt A F A F) by (conclude lemma_trichotomy2).
 contradict.
 }
assert (~ BetS A F E).
 {
 intro.
 assert (nCol A D C) by (forward_using lemma_parallelNC).
 assert (nCol A E C) by nColR.
 let Tf:=fresh in
 assert (Tf:exists r, (BetS C r F /\ BetS E r Q)) by (conclude postulate_Pasch_inner);destruct Tf as [r];spliter.
 assert (nCol E B F) by (forward_using lemma_parallelNC).
 rename_H H;let Tf:=fresh in
 assert (Tf:exists H, (BetS E H B /\ BetS F r H)) by (conclude postulate_Pasch_outer);destruct Tf as [H];spliter.
 assert (Col E H B) by (conclude_def Col ).
 assert (Col F r H) by (conclude_def Col ).
 assert (Col C r F) by (conclude_def Col ).
 assert (Col F C H) by ColR.
 assert (Meet E B F C) by (conclude_def Meet ).
 assert (~ Meet E B F C) by (conclude_def Par ).
 contradict.
 }
assert ((eq A F \/ eq A E \/ eq F E \/ BetS F A E \/ BetS A F E \/ BetS A E F)) by (conclude_def Col ).
assert (BetS A E F).
by cases on (eq A F \/ eq A E \/ eq F E \/ BetS F A E \/ BetS A F E \/ BetS A E F).
{
 assert (~ ~ BetS A E F).
  {
  intro.
  assert (BetS A D A) by (conclude cn_equalitysub).
  assert (~ BetS A D A) by (conclude axiom_betweennessidentity).
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS A E F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS A E F).
  {
  intro.
  assert (Col B E F) by (conclude_def Col ).
  assert (Col F C F) by (conclude_def Col ).
  assert (Meet E B F C) by (conclude_def Meet ).
  assert (~ Meet E B F C) by (conclude_def Par ).
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS A E F).
  {
  intro.
  assert (BetS D A E) by (conclude lemma_3_6a).
  assert (Cong D A D A) by (conclude cn_congruencereflexive).
  assert (Lt D A D E) by (conclude_def Lt ).
  assert (Cong D A A D) by (conclude cn_equalityreverse).
  assert (Lt A D D E) by (conclude lemma_lessthancongruence2).
  assert (Cong D E E D) by (conclude cn_equalityreverse).
  assert (Lt A D E D) by (conclude lemma_lessthancongruence).
  assert (Cong A D A D) by (conclude cn_congruencereflexive).
  assert (Lt A D A F) by (conclude_def Lt ).
  assert (Cong A D D A) by (conclude cn_equalityreverse).
  assert (Lt D A A F) by (conclude lemma_lessthancongruence2).
  assert (Cong A F F A) by (conclude cn_equalityreverse).
  assert (Lt D A F A) by (conclude lemma_lessthancongruence).
  assert (Cong F A F A) by (conclude cn_congruencereflexive).
  assert (Lt F A F E) by (conclude_def Lt ).
  assert (Lt D A F E) by (conclude lemma_lessthantransitive).
  assert (Lt F E F E) by (conclude lemma_lessthancongruence2).
  assert (~ Lt F E F E) by (conclude lemma_trichotomy2).
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS A E F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


