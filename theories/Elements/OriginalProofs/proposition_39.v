Require Export GeoCoq.Elements.OriginalProofs.lemma_samesideflip.
Require Export GeoCoq.Elements.OriginalProofs.proposition_39A.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_39 :
   forall A B C D,
   Triangle A B C -> Triangle D B C -> OS A D B C -> ET A B C D B C -> neq A D ->
   Par A D B C.
Proof.
intros A B C D H H0 H1 H2 H3.
assert (nCol A B C) by (conclude_def Triangle ).
assert (nCol D B C) by (conclude_def Triangle ).
assert_diffs.
assert (Out B C C) by (conclude lemma_ray4).
assert (Out B A A) by (conclude lemma_ray4).
assert (Out B D D) by (conclude lemma_ray4).
assert (Out C B B) by (conclude lemma_ray4).
assert (Out C A A) by (conclude lemma_ray4).
assert (Out C D D) by (conclude lemma_ray4).
assert (~ ~ Par A D B C).
 {
 intro.
 assert (~ LtA C B D C B A).
  {
  intro.
  let Tf:=fresh in
  assert (Tf:exists M, (BetS A M C /\ Out B D M)) by (conclude lemma_crossbar2);destruct Tf as [M];spliter.
  assert (Par A D B C) by (conclude proposition_39A).
  contradict.
  }
 assert (~ LtA C B A C B D).
  {
  intro.
  let Tf:=fresh in
  assert (Tf:exists M, (BetS D M C /\ Out B A M)) by (conclude lemma_crossbar2);destruct Tf as [M];spliter.
  assert (ET D B C A B C) by (conclude axiom_ETsymmetric).
  assert (Par A D B C) by (perm_apply proposition_39A).
  contradict.
  }
 assert (~ ~ CongA C B D C B A).
  {
  intro.
  assert (LtA C B D C B A) by (conclude lemma_angletrichotomy2).
  contradict.
  }
 assert (Triangle A C B) by (conclude_def Triangle ).
 assert (Triangle D C B) by (conclude_def Triangle ).
 assert (ET A B C D C B) by (forward_using axiom_ETpermutation).
 assert (ET D C B A B C) by (conclude axiom_ETsymmetric).
 assert (ET D C B A C B) by (forward_using axiom_ETpermutation).
 assert (ET A C B D C B) by (conclude axiom_ETsymmetric).
 assert (~ LtA B C D B C A).
  {
  intro.
  let Tf:=fresh in
  assert (Tf:exists M, (BetS A M B /\ Out C D M)) by (conclude lemma_crossbar2);destruct Tf as [M];spliter.
  assert (Par A D B C) by (perm_apply proposition_39A).
  contradict.
  }
 assert (~ LtA B C A B C D).
  {
  intro.
  let Tf:=fresh in
  assert (Tf:exists M, (BetS D M B /\ Out C A M)) by (conclude lemma_crossbar2);destruct Tf as [M];spliter.
  assert (ET D C B A C B) by (conclude axiom_ETsymmetric).
  assert (Par A D B C) by (perm_apply proposition_39A).
  contradict.
  }
 assert (~ ~ CongA B C D B C A).
  {
  intro.
  assert (LtA B C D B C A) by (conclude lemma_angletrichotomy2).
  contradict.
  }
 assert (Cong B C B C) by (conclude cn_congruencereflexive).
 assert ((Cong A B D B /\ Cong A C D C /\ CongA B A C B D C)) by (conclude proposition_26A);split_hyps.
 assert (eq A D) by (conclude proposition_07).
 contradict.
 }
close.
Qed.

End Euclid.