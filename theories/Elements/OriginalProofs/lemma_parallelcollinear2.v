Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_parallelcollinear2 : 
   forall A B C c d, 
   TP A B c d -> BetS c C d ->
   TP A B C d.
Proof.
intros A B C c d H H0.
assert ((neq A B /\ neq c d /\ ~ Meet A B c d /\ OS c d A B)) by (conclude_def TP );split_hyps.
let Tf:=fresh in
assert (Tf:exists p q r, (Col A B p /\ Col A B r /\ BetS c p q /\ BetS d r q /\ nCol A B c /\ nCol A B d)) by (conclude_def OS );destruct Tf as [p[q[r]]];spliter.
assert (neq C d) by (forward_using lemma_betweennotequal).
assert (Col q p c) by (conclude_def Col ).
assert (~ eq p r).
 {
 intro.
 assert (Col q r d) by (conclude_def Col ).
 assert (Col q p c) by (conclude_def Col ).
 assert (Col q p d) by (conclude cn_equalitysub).
 assert_diffs.
 assert (Col p c d) by (conclude lemma_collinear4).
 assert (Meet A B c d) by (conclude_def Meet ).
 contradict.
 }
assert (nCol p r c) by (conclude lemma_NChelper).
assert (nCol p r d) by (conclude lemma_NChelper).
assert (Col q r d) by (conclude_def Col ).
assert (Col r d d) by (conclude_def Col ).
assert (neq q d) by (forward_using lemma_betweennotequal).
assert_diffs.
assert (nCol q p d) by (perm_apply lemma_NChelper).
assert (Col q p c) by (conclude_def Col ).
assert (~ eq c p).
 {
 intro.
 assert (Col p r c) by (conclude_def Col ).
 contradict.
 }
assert (Col q p p) by (conclude_def Col ).
assert (nCol c p d) by (conclude lemma_NChelper).
assert (Col c p c) by (conclude_def Col ).
assert (neq q c) by (forward_using lemma_betweennotequal).
assert (nCol q c d) by (conclude lemma_NChelper).
let Tf:=fresh in
assert (Tf:exists E, (BetS q E C /\ BetS d E p)) by (conclude postulate_Pasch_inner);destruct Tf as [E];spliter.
let Tf:=fresh in
assert (Tf:exists F, (BetS q F E /\ BetS p F r)) by (conclude postulate_Pasch_inner);destruct Tf as [F];spliter.
assert (Col p r F) by (conclude_def Col ).
assert (neq B A) by (Perm).
assert (Col B p r) by (perm_apply lemma_collinear4).
assert (~ Col A B C).
 {
 intro.
 assert (Col c C d) by (conclude_def Col ).
 assert (Meet A B c d) by (conclude_def Meet ).
 contradict.
 }
assert (BetS q F C) by (conclude lemma_3_6b).
assert (~ ~ OS C d A B).
 {
 intro.
 assert (~ neq B p).
  {
  intro.
  assert (Col p r A) by (conclude lemma_collinear4).
  assert (~ neq A p).
   {
   intro.
   assert (Col p r B) by (conclude lemma_collinear4).
   assert (Col A B F) by (conclude lemma_collinear5).
   assert (OS C d A B) by (conclude_def OS ).
   contradict.
   }
  assert (Col A r F) by (conclude cn_equalitysub).
  assert (~ eq r A).
   {
   intro.
   assert (eq r p) by (conclude cn_equalitysub).
   contradict.
   }
  assert (Col A B F) by (perm_apply lemma_collinear4).
  assert (OS C d A B) by (conclude_def OS ).
  contradict.
  }
 assert (neq A p) by (conclude cn_equalitysub).
 assert (Col B A A) by (conclude_def Col ).
 assert (Col B A p) by Perm.
 assert (Col B A r) by (Perm).
 assert (Col p B r) by (conclude lemma_collinear4).
 assert (Col p r A) by (perm_apply lemma_collinear5).
 assert (Col A B F) by (conclude lemma_collinear5).
 assert (OS C d A B) by (conclude_def OS ).
 contradict.
 }
assert (~ Meet A B C d).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists R, (neq A B /\ neq C d /\ Col A B R /\ Col C d R)) by (conclude_def Meet );destruct Tf as [R];spliter.
 assert (Col c C d) by (conclude_def Col ).
 assert (Col d c R) by (conclude lemma_collinear4).
 assert (Meet A B c d) by (conclude_def Meet ).
 contradict.
 }
assert_diffs.
assert_diffs.
assert (TP A B C d) by (conclude_def TP ).
close.
Qed.

End Euclid.


