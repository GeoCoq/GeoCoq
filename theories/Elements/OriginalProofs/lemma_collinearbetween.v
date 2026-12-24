Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Export GeoCoq.Elements.OriginalProofs.lemma_meetpermute.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_collinearbetween : 
   forall A B C D E F H, 
   Col A E B -> Col C F D -> neq A B -> neq C D -> neq A E -> neq F D -> ~ Meet A B C D -> BetS A H D -> Col E F H ->
   BetS E H F.
Proof.
intros A B C D E F H H0 H1 H2 H3 H4 H5 H6 H7 H8.
assert (~ eq H E).
 {
 intro.
 assert (Col H A B) by (perm_apply cn_equalitysub).
 assert (Col A B D) by ColR.
 assert (Col C D D) by (conclude_def Col ).
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ eq H F).
 {
 intro.
 assert (Col A H D) by (conclude_def Col ).
 assert (Col A F D) by (conclude cn_equalitysub).
 assert (Col F D A) by (perm_apply cn_equalitysub).
 assert (Col C D A) by ColR.
 assert (Col A B A) by (conclude_def Col ).
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ BetS E F H).
 {
 intro.
 assert (~ Col D A E).
  {
  intro.
  assert (Col A B D) by ColR.
  assert (Col C D D) by (conclude_def Col ).
  assert (Meet A B C D) by (conclude_def Meet ).
  contradict.
  }
 let Tf:=fresh in
 assert (Tf:exists Q, (BetS E Q A /\ BetS D F Q)) by (conclude postulate_Pasch_outer);destruct Tf as [Q];spliter.
 assert (Col A B Q) by ColR.
 assert (Col F D Q) by ColR.
 assert (Col C D Q) by ColR.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ BetS F E H).
 {
 intro.
 assert (~ Col A D F).
  {
  intro.
  assert (Col C D A) by ColR.
  assert (Col A B A) by (conclude_def Col ).
  assert (Meet A B C D) by (conclude_def Meet ).
  contradict.
  }
 let Tf:=fresh in
 assert (Tf:exists R, (BetS F R D /\ BetS A E R)) by (conclude postulate_Pasch_outer);destruct Tf as [R];spliter.
 assert (Col C D R) by ColR.
 assert (Col E A R) by ColR.
 assert (Col A B R) by ColR.
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert (~ eq E F).
 {
 intro.
 assert (Col A B E) by Perm.
 assert (Col A B F) by (conclude cn_equalitysub).
 assert (Meet A B C D) by (conclude_def Meet ).
 contradict.
 }
assert ((eq E F \/ eq E H \/ eq F H \/ BetS F E H \/ BetS E F H \/ BetS E H F)) by (conclude_def Col ).
assert (BetS E H F).
by cases on (eq E F \/ eq E H \/ eq F H \/ BetS F E H \/ BetS E F H \/ BetS E H F).
{
 assert (~ ~ BetS E H F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS E H F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS E H F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS E H F).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ BetS E H F).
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


