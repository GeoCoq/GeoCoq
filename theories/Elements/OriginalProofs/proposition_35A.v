Require Export GeoCoq.Elements.OriginalProofs.lemma_35helper.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29C.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ETreflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGrotate.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_trapezoiddiagonals.
Require Export GeoCoq.Elements.OriginalProofs.lemma_EFreflexive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_35A :
   forall A B C D E F,
   PG A B C D -> PG E B C F -> BetS A D F -> Col A E F ->
   EF A B C D E B C F.
Proof.
intros A B C D E F H H0 H1 H2.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert (Cong A D B C) by (forward_using proposition_34).
assert (Cong B C E F) by (forward_using proposition_34).
assert (Cong A D E F) by (conclude lemma_congruencetransitive).
assert (Cong E F F E) by (conclude cn_equalityreverse).
assert (Cong A D F E) by (conclude lemma_congruencetransitive).
assert (Cong A D A D) by (conclude cn_congruencereflexive).
assert (Lt A D A F) by (conclude_def Lt ).
assert (Lt F E A F) by (conclude lemma_lessthancongruence2).
assert (Cong A F F A) by (conclude cn_equalityreverse).
assert (Lt F E F A) by (conclude lemma_lessthancongruence).
let Tf:=fresh in
assert (Tf:exists e, (BetS F e A /\ Cong F e F E)) by (conclude_def Lt );destruct Tf as [e];spliter.
assert_diffs.
assert (Out F A e) by (conclude lemma_ray4).
assert (BetS A E F) by (conclude lemma_35helper).
assert (Out F A E) by (conclude lemma_ray4).
assert (eq e E) by (conclude lemma_layoffunique).
assert (BetS F E A) by (conclude cn_equalitysub).
assert (TP A D B C) by (conclude lemma_paralleldef2B).
assert (OS B C A D) by (conclude_def TP ).
assert (CongA F D C D A B) by (conclude proposition_29C).
assert (nCol A D C) by (forward_using lemma_parallelNC).
assert (~ eq A D).
 {
 intro.
 contradict.
 }
assert (nCol A B C) by (forward_using lemma_parallelNC).
assert (~ eq A B).
 {
 intro.
 contradict.
 }
assert (Out A B B) by (conclude lemma_ray4).
assert (~ ~ (BetS A D E \/ BetS A E D \/ eq D E)).
 {
 intro.
 assert (eq D E) by (eapply ( axiom_connectivity) with A F;auto).
 contradict.
 }
assert (Out A D E).
by cases on (BetS A D E \/ BetS A E D \/ eq D E).
{
 assert (Out A D E) by (conclude lemma_ray4).
 close.
 }
{
 assert (Out A D E) by (conclude lemma_ray4).
 close.
 }
{
 assert (Out A D D) by (conclude lemma_ray4).
 assert (Out A D E) by (conclude cn_equalitysub).
 close.
 }
assert (nCol A D B) by (forward_using lemma_parallelNC).
assert (nCol D A B) by (forward_using lemma_parallelNC).
assert (CongA D A B D A B) by (conclude lemma_equalanglesreflexive).
assert (CongA D A B E A B) by (conclude lemma_equalangleshelper).
assert (CongA F D C E A B) by (conclude lemma_equalanglestransitive).
assert (Cong A B D C) by (forward_using proposition_34).
assert (Cong D E E D) by (conclude cn_equalityreverse).
assert (Cong A E D F).
by cases on (BetS A D E \/ BetS A E D \/ eq D E).
{
 assert (BetS D E F) by (conclude lemma_3_6a).
 assert (Cong A E F D) by (conclude cn_sumofparts).
 assert (Cong A E D F) by (perm_apply cn_sumofparts).
 close.
 }
{
 assert (BetS E D F) by (conclude lemma_3_6a).
 assert (Cong D A E F) by (perm_apply lemma_congruencetransitive).
 assert (Cong A E D F) by (perm_apply lemma_differenceofparts).
 close.
 }
{
 assert (Cong A E E F) by (conclude cn_equalitysub).
 assert (Cong A E D F) by (conclude cn_equalitysub).
 close.
 }
assert (Cong D F A E) by (perm_apply lemma_congruencetransitive).
assert (Cong D C A B) by (forward_using proposition_34).
assert ((Cong F C E B /\ CongA D F C A E B /\ CongA D C F A B E)) by (conclude proposition_04);split_hyps.
assert (CongA A B E D C F) by (perm_apply lemma_equalanglestransitive).
assert (nCol D C F) by (conclude lemma_equalanglesNC).
assert (nCol F D C) by (perm_apply lemma_equalanglesNC).
assert (Triangle F D C) by (conclude_def Triangle ).
assert (Cong_3 F D C E A B) by (conclude_def Cong_3 ).
assert (ET F D C E A B) by (conclude axiom_congruentequal).
assert (EF A B C D E B C F).
by cases on (BetS A D E \/ BetS A E D \/ eq D E).
{
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
 assert (nCol A D B) by (forward_using lemma_parallelNC).
 assert (nCol A E B) by nColR.
 rename_H H;
  let Tf:=fresh in
 assert (Tf:exists H, (BetS B H E /\ BetS A M H)) by (conclude postulate_Pasch_outer);destruct Tf as [H];spliter.
 assert (~ eq B C).
  {
  intro.
  contradict.
  }
 assert (~ Meet A D B C) by (conclude_def Par ).
 assert (~ Meet E A C B).
  {
  intro.
  let Tf:=fresh in
  assert (Tf:exists q, (neq E A /\ neq C B /\ Col E A q /\ Col C B q)) by (conclude_def Meet );destruct Tf as [q];spliter.
  assert (Col A D E) by (conclude_def Col ).
  assert (Col A D q) by ColR.
  assert (Meet A D B C) by (conclude_def Meet ).
  contradict.
  }
 assert (Col A C H) by ColR.
 assert (Col E A A) by (conclude_def Col ).
 assert (Col C C B) by ColR.
 assert_diffs.
 assert (BetS A H C) by (conclude lemma_collinearbetween).
 assert (nCol A D C) by (forward_using lemma_parallelNC).
 assert (nCol C A E) by nColR.
 let Tf:=fresh in
 assert (Tf:exists G, (BetS C G D /\ BetS E G H)) by (conclude postulate_Pasch_inner);destruct Tf as [G];spliter.
 assert (BetS E G B) by (conclude lemma_3_6b).
 assert (BetS E G B) by (conclude lemma_3_6b).
 assert (~ Col D E G).
  {
  intro.
  assert (Col A D B) by ColR.
  assert (Meet A D B C) by (conclude_def Meet ).
  contradict.
  }
 assert (Triangle D E G) by (conclude_def Triangle ).
 assert (ET D E G D E G) by (conclude lemma_ETreflexive).
 assert (ET D E G E D G) by (forward_using axiom_ETpermutation).
 assert (ET F D C A E B) by (forward_using axiom_ETpermutation).
 assert (ET A E B F D C) by (conclude axiom_ETsymmetric).
 assert (BetS D E F) by (conclude lemma_3_6a).
 assert (EF A D G B F E G C) by (conclude axiom_cutoff1).
 assert (nCol G C B) by nColR.
 assert (Triangle G C B) by (conclude_def Triangle ).
 assert (ET G C B G C B) by (conclude lemma_ETreflexive).
 assert (ET G C B G B C) by (forward_using axiom_ETpermutation).
 let Tf:=fresh in
 assert (Tf:exists q, (BetS A q C /\ BetS D q B)) by (conclude lemma_diagonalsmeet);destruct Tf as [q];spliter.
 let Tf:=fresh in
 assert (Tf:exists m, (BetS F m B /\ BetS E m C)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
 assert (EF A D C B F E B C) by (conclude axiom_paste2).
 assert (EF A D C B E B C F) by (forward_using axiom_EFpermutation).
 assert (EF E B C F A D C B) by (conclude axiom_EFsymmetric).
 assert (EF E B C F A B C D) by (forward_using axiom_EFpermutation).
 assert (EF A B C D E B C F) by (conclude axiom_EFsymmetric).
 close.
 }
{
 assert (ET E A B F D C) by (conclude axiom_ETsymmetric).
 assert (ET E A B D F C) by (forward_using axiom_ETpermutation).
 rename_H H;
 let Tf:=fresh in
 assert (Tf:exists H, (BetS B H D /\ BetS C H E)) by (conclude lemma_trapezoiddiagonals);destruct Tf as [H];spliter.
 assert (~ Col B E D).
  {
  intro.
  assert (Col A D B) by ColR.
  assert (Col B C B) by (conclude_def Col ).
  assert (Meet A D B C) by (conclude_def Meet ).
  assert (~ Meet A D B C) by (conclude_def Par ).
  contradict.
  }
 assert (EF B E D C B E D C) by (conclude lemma_EFreflexive).
 assert (EF B E D C C D E B) by (forward_using axiom_EFpermutation).
 assert (EF C D E B B E D C) by (conclude axiom_EFsymmetric).
 assert (BetS E D F) by (conclude lemma_3_6a).
 let Tf:=fresh in
 assert (Tf:exists p, (BetS C p A /\ BetS D p B)) by (conclude lemma_diagonalsmeet);destruct Tf as [p];spliter.
 let Tf:=fresh in
 assert (Tf:exists m, (BetS B m F /\ BetS E m C)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
 assert (EF C D A B B E F C) by (conclude axiom_paste2).
 assert (EF C D A B E B C F) by (forward_using axiom_EFpermutation).
 assert (EF E B C F C D A B) by (conclude axiom_EFsymmetric).
 assert (EF E B C F A B C D) by (forward_using axiom_EFpermutation).
 assert (EF A B C D E B C F) by (conclude axiom_EFsymmetric).
 close.
 }
{
 assert (ET F D C B E A) by (forward_using axiom_ETpermutation).
 assert (ET B E A F D C) by (conclude axiom_ETsymmetric).
 assert (ET B E A C D F) by (forward_using axiom_ETpermutation).
 assert (nCol D B C) by (forward_using lemma_parallelNC).
 assert (nCol B E C) by (perm_apply cn_equalitysub).
 assert (Triangle B E C) by (conclude_def Triangle ).
 assert (ET B E C B E C) by (conclude lemma_ETreflexive).
 assert (ET B E C C E B) by (forward_using axiom_ETpermutation).
 assert (ET B E C C D B) by (conclude cn_equalitysub).
 assert (PG A B C E) by (conclude cn_equalitysub).
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M C /\ BetS B M E)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
 assert (Col B E M) by ColR.
 assert (Par A E B C) by (conclude_def PG ).
 assert (nCol A E B) by (forward_using lemma_parallelNC).
 assert (nCol B E A) by (forward_using lemma_parallelNC).
 assert (TS A B E C) by (conclude_def TS ).
 assert (PG D B C F) by (conclude cn_equalitysub).
 let Tf:=fresh in
 assert (Tf:exists m, (BetS D m C /\ BetS B m F)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
 assert (Col D m C) by (conclude_def Col ).
 assert (TS F C D B) by (conclude_def TS ).
 let Tf:=fresh in
 assert (Tf:exists J, (BetS A J C /\ BetS B J D)) by (conclude lemma_diagonalsmeet);destruct Tf as [J];spliter.
 assert (BetS B J E) by (conclude cn_equalitysub).
 let Tf:=fresh in
 assert (Tf:exists j, (BetS E j C /\ BetS B j F)) by (conclude lemma_diagonalsmeet);destruct Tf as [j];spliter.
 assert (BetS D j C) by (conclude cn_equalitysub).
 assert (EF B A E C C F D B) by (conclude axiom_paste3).
 assert (EF B A E C D B C F) by (forward_using axiom_EFpermutation).
 assert (EF B A E C E B C F) by (conclude cn_equalitysub).
 assert (EF E B C F B A E C) by (conclude axiom_EFsymmetric).
 assert (EF E B C F A B C E) by (forward_using axiom_EFpermutation).
 assert (EF E B C F A B C D) by (conclude cn_equalitysub).
 assert (EF A B C D E B C F) by (conclude axiom_EFsymmetric).
 close.
 }
close.
Qed.

End Euclid.