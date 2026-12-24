Require Export GeoCoq.Elements.OriginalProofs.proposition_37.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_39A :
   forall A B C D M,
   Triangle A B C -> ET A B C D B C -> BetS A M C -> Out B D M ->
   Par A D B C.
Proof.
intros A B C D M H H0 H1 H2.
assert (nCol A B C) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists m, (BetS A m B /\ Cong m A m B)) by (conclude proposition_10);destruct Tf as [m];spliter.
assert (nCol A m C) by nColR.
rename_H H;let Tf:=fresh in
assert_diffs.
assert (Tf:exists H, (BetS C m H /\ Cong m H m C)) by (conclude lemma_extension);destruct Tf as [H];spliter.
assert (~ Col B A H).
 {
 intro.
 assert (Col A B C) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS B M E /\ BetS H A E)) by (conclude postulate_Euclid5);destruct Tf as [E];spliter.
assert (Col C m H) by (conclude_def Col ).
assert (Col m C m) by (conclude_def Col ).
assert (nCol m H A) by nColR.
assert (CongA A m H C m B) by (conclude proposition_15a).
assert (nCol m B C) by nColR.
assert (CongA H m A A m H) by (conclude lemma_ABCequalsCBA).
assert (CongA H m A C m B) by (conclude lemma_equalanglestransitive).
assert (CongA m H A m C B) by (apply (proposition_04 m H A m C B);auto).
assert (Out C B B) by (conclude lemma_ray4).
assert (Out C m H) by (conclude lemma_ray4).
assert (CongA m H A H C B) by (conclude lemma_equalangleshelper).
assert_diffs.
assert (Out H A A) by (conclude lemma_ray4).
assert (Out H m C) by (conclude lemma_ray4).
assert (CongA H C B C H A) by (conclude lemma_equalangleshelper).
assert (nCol B C H) by (conclude lemma_equalanglesNC).
assert (CongA B C H H C B) by (conclude lemma_ABCequalsCBA).
assert (CongA A H C H C B) by (conclude lemma_equalanglestransitive).
assert (Col C m H) by (conclude_def Col ).
assert (Col H m H) by (conclude_def Col ).
assert (nCol H C A) by nColR.
assert (TS A H C B) by (conclude_def TS ).
assert (Col H A E) by (conclude_def Col ).
assert (Col A H A) by (conclude_def Col ).
assert (Par C B A H) by (perm_apply proposition_27B).
assert (Par A E C B) by (perm_apply lemma_collinearparallel2).
assert (Par A E B C) by (Perm).
assert (ET A B C E B C) by (conclude proposition_37).
assert (ET D B C A B C) by (conclude axiom_ETsymmetric).
assert (ET D B C E B C) by (conclude axiom_ETtransitive).
assert (Out B M D) by (conclude lemma_ray5).
assert (Out B M E) by (conclude lemma_ray4).
assert (Out B D E) by (conclude lemma_ray3).
assert ((BetS B E D \/ eq D E \/ BetS B D E)) by (conclude lemma_ray1).
assert (Par A D B C).
by cases on (BetS B E D \/ eq D E \/ BetS B D E).
{
 assert (~ ~ Par A D B C).
  {
  intro.
  assert (~ ET D B C E B C) by (conclude axiom_deZolt1).
  contradict.
  }
 close.
 }
{
 assert (Par A D B C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (~ ~ Par A D B C).
  {
  intro.
  assert (~ ET E B C D B C) by (conclude axiom_deZolt1).
  assert (ET E B C D B C) by (conclude axiom_ETsymmetric).
  contradict.
  }
 close.
 }
close.
Qed.

End Euclid.