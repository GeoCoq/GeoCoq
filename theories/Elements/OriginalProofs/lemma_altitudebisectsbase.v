Require Export GeoCoq.Elements.OriginalProofs.lemma_8_2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_8_3.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_altitudebisectsbase : 
   forall A B M P, 
   BetS A M B -> Cong A P B P -> Per A M P ->
   Midpoint A M B.
Proof.
intros A B M P H H0 H1.
let Tf:=fresh in
assert (Tf:exists C, (BetS A M C /\ Cong A M C M /\ Cong A P C P /\ neq M P)) by (conclude_def Per );destruct Tf as [C];spliter.
assert (Per C M P) by (conclude_def Per ).
let Tf:=fresh in
assert (Tf:exists Q, (BetS P M Q /\ Cong P M Q M /\ Cong P A Q A /\ neq M A)) by (conclude_def Per );destruct Tf as [Q];spliter.
assert (Out M C B) by (conclude_def Out ).
assert (Per P M B) by (conclude lemma_8_3).
let Tf:=fresh in
assert (Tf:exists E, (BetS P M E /\ Cong P M E M /\ Cong P B E B /\ neq M B)) by (conclude_def Per );destruct Tf as [E];spliter.
assert (Cong E M M Q) by (conclude lemma_congruencetransitive).
assert (eq Q E) by (conclude lemma_extensionunique).
assert (Cong P B Q B) by (conclude cn_equalitysub).
assert (Cong A P Q B) by (conclude lemma_congruencetransitive).
assert (Cong A Q Q B) by (conclude lemma_congruencetransitive).
assert (Cong P Q P Q) by (conclude cn_congruencereflexive).
assert (nCol A M P) by (conclude lemma_rightangleNC).
assert (~ Col A P M).
 {
 intro.
 contradict.
 }
assert (~ eq A P).
 {
 intro.
 contradict.
 }
assert (Out P A A) by (conclude lemma_ray4).
assert (~ eq P B).
 {
 intro.
 assert (Cong A P B B) by (conclude cn_equalitysub).
 assert (~ neq A P).
  {
  intro.
  assert_diffs.
  contradict.
  }
 contradict.
 }
assert (Out P B B) by (conclude lemma_ray4).
assert (Out P M Q) by (conclude lemma_ray4).
assert (CongA A P M B P M) by (conclude_def CongA ).
assert (Cong P M P M) by (conclude cn_congruencereflexive).
assert ((Cong A M B M /\ CongA P A M P B M /\ CongA P M A P M B)) by (conclude proposition_04);split_hyps.
assert (Midpoint A M B) by (conclude_def Midpoint ).
close.
Qed.

End Euclid.
