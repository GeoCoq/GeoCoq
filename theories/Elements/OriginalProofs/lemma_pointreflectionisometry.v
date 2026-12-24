Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthancongruence2.
Require Export GeoCoq.Elements.OriginalProofs.proposition_03.
Require Export GeoCoq.Elements.OriginalProofs.proposition_15.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_pointreflectionisometry : 
   forall A B C P Q, 
   Midpoint A B C -> Midpoint P B Q -> neq A P ->
   Cong A P C Q.
Proof.
intros A B C P Q H H0 H1.
assert ((BetS A B C /\ Cong A B B C)) by (conclude_def Midpoint );split_hyps.
assert ((BetS P B Q /\ Cong P B B Q)) by (conclude_def Midpoint );split_hyps.
assert (Cong A P C Q).
by cases on (Col A B P \/ nCol A B P).
{
 assert ((eq A B \/ eq A P \/ eq B P \/ BetS B A P \/ BetS A B P \/ BetS A P B)) by (conclude_def Col ).
 assert (Cong A P C Q).
 by cases on (eq A B \/ eq A P \/ eq B P \/ BetS B A P \/ BetS A B P \/ BetS A P B).
 {
  assert (~ ~ Cong A P C Q).
   {
   intro Hn.
   assert (BetS A B C) by (conclude_def Midpoint ).
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ Cong A P C Q).
   {
   intro Hn.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ Cong A P C Q).
   {
   intro Hn.
   assert (neq B P) by (forward_using lemma_betweennotequal).
   assert_diffs.
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (Lt C B B P) by (conclude_def Lt ).
  assert (Lt C B B Q) by (conclude lemma_lessthancongruence).
  assert (Cong C B B C) by (conclude cn_equalityreverse).
  assert (Lt B C B Q) by (conclude lemma_lessthancongruence2).
  assert (Cong B Q B Q) by (conclude cn_congruencereflexive).
  rename_H H;let Tf:=fresh in
  assert (Tf:exists H, (BetS B H Q /\ Cong B H B C)) by (conclude proposition_03);destruct Tf as [H];spliter.
  assert_diffs.
  assert (Out B Q H) by (conclude lemma_ray4).
  assert (BetS P B C) by (conclude lemma_3_7a).
  assert (Out B C Q) by (conclude_def Out ).
  assert (Out B Q C) by (conclude lemma_ray5).
  assert (eq C H) by (conclude lemma_layoffunique).
  assert (BetS B C Q) by (conclude cn_equalitysub).
  assert (Cong A P C Q) by (conclude lemma_differenceofparts).
  close.
  }
 {
  assert (~ ~ Cong A P C Q).
   {
   intro Hn.
   assert (~ BetS B P C).
    {
    intro.
    assert (BetS C B Q) by (conclude lemma_3_7a).
    assert (Cong A P C Q) by (conclude cn_sumofparts).
    contradict.
    }
   assert (~ BetS B C P).
    {
    intro.
    assert (BetS A B P) by (conclude lemma_3_7b).
    assert (BetS Q B C) by (conclude axiom_innertransitivity).
    assert (Cong A P C Q) by (conclude cn_sumofparts).
    contradict.
    }
   assert (eq P C) by (conclude lemma_outerconnectivity).
   assert (Cong A B B P) by (conclude cn_equalitysub).
   assert (Cong A B B Q) by (conclude lemma_congruencetransitive).
   assert (BetS P B A) by (conclude cn_equalitysub).
   assert (eq Q A) by (conclude lemma_extensionunique).
   assert (Cong A C C A) by (conclude cn_equalityreverse).
   assert (Cong A P C A) by (conclude cn_equalitysub).
   assert (Cong A P C Q) by (conclude cn_equalitysub).
   contradict.
   }
  close.
  }
 {
  assert (Lt Q B B A) by (conclude_def Lt ).
  assert (Lt Q B B C) by (conclude lemma_lessthancongruence).
  assert (Cong Q B B Q) by (conclude cn_equalityreverse).
  assert (Lt B Q B C) by (conclude lemma_lessthancongruence2).
  assert (Cong B C B C) by (conclude cn_congruencereflexive).
  rename_H H;let Tf:=fresh in
  assert (Tf:exists H, (BetS B H C /\ Cong B H B Q)) by (conclude proposition_03);destruct Tf as [H];spliter.
  assert (BetS P B C) by (conclude lemma_3_6a).
  assert (Out B C Q) by (conclude_def Out ).
  assert_diffs.
  assert (Out B C H) by (conclude lemma_ray4).
  assert (eq Q H) by (conclude lemma_layoffunique).
  assert (BetS B Q C) by (conclude cn_equalitysub).
  assert (Cong P A Q C) by (conclude lemma_differenceofparts).
  close.
  }
(* cases *)
 close.
 }
{
 assert (CongA A B P Q B C) by (conclude proposition_15a).
 assert (nCol Q B C) by (conclude lemma_equalanglesNC).
 assert (CongA Q B C C B Q) by (conclude lemma_ABCequalsCBA).
 assert (CongA A B P C B Q) by (conclude lemma_equalanglestransitive).
 assert (Cong A P C Q) by (conclude proposition_04).
 close.
 }
(* cases *)
close.
Qed.

End Euclid.
