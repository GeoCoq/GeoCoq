Require Export GeoCoq.Elements.OriginalProofs.lemma_congruenceflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_partnotequalwhole.


Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma proposition_01 : 
   forall A B, 
   neq A B ->
   exists X, equilateral A B X /\ Triangle A B X.
Proof.
intros A B H.
let Tf:=fresh in
assert (Tf:exists J, CI J A A B) by (conclude postulate_Euclid3);destruct Tf as [J];spliter.
let Tf:=fresh in
assert (Tf:exists K, CI K B B A) by (conclude postulate_Euclid3);destruct Tf as [K];spliter.
let Tf:=fresh in
assert (Tf:exists D, (BetS B A D /\ Cong A D A B)) by (conclude lemma_localextension);destruct Tf as [D];spliter.
assert (Cong B A B A) by (conclude cn_congruencereflexive).
assert (OutCirc D K) by (conclude_def OutCirc) .
assert (InCirc B K) by (conclude_def InCirc ).
assert (Cong A B A B) by (conclude cn_congruencereflexive).
assert (OnCirc B J) by (conclude_def OnCirc ).
assert (OnCirc D J) by (conclude_def OnCirc ).
assert (InCirc A J) by (conclude_def InCirc ).
let Tf:=fresh in
assert (Tf:exists C, (OnCirc C K /\ OnCirc C J)) by (conclude postulate_circle_circle);destruct Tf as [C];spliter.
assert (Cong A B A C) by (perm_apply axiom_circle_center_radius).
assert (Cong B C A B) by (perm_apply axiom_circle_center_radius).
assert (Cong A B B C) by (perm_apply lemma_congruencetransitive).
assert (Cong A C C A) by (conclude cn_equalityreverse).
assert (Cong B C C A) by (conclude lemma_congruencetransitive).
assert (equilateral A B C) by (conclude_def equilateral ).
assert (neq B C) by (conclude axiom_nocollapse).
assert (~ BetS A C B).
 {
 intro.
 assert (~ Cong A C A B) by (conclude lemma_partnotequalwhole).
 assert (Cong C A A C) by (conclude cn_equalityreverse).
 assert (Cong C A A B) by (conclude lemma_congruencetransitive).
 assert (Cong A C C A) by (conclude cn_equalityreverse).
 assert (Cong A C A B) by (conclude lemma_congruencetransitive).
 contradict.
 }
assert (~ BetS A B C).
 {
 intro.
 assert (~ Cong A B A C) by (conclude lemma_partnotequalwhole).
 assert (Cong A B C A) by (conclude lemma_congruencetransitive).
 assert (Cong C A A C) by (conclude cn_equalityreverse).
 assert (Cong A B A C) by (conclude lemma_congruencetransitive).
 contradict.
 }
assert (~ BetS B A C).
 {
 intro.
 assert (~ Cong B A B C) by (conclude lemma_partnotequalwhole).
 assert (Cong B A A B) by (conclude cn_equalityreverse).
 assert (Cong B A B C) by (conclude lemma_congruencetransitive).
 contradict.
 }
assert (~ Col A B C).
 {
 intro.
 assert (neq A C) by (perm_apply axiom_nocollapse).
 assert ((eq A B \/ eq A C \/ eq B C \/ BetS B A C \/ BetS A B C \/ BetS A C B)) by (conclude_def Col ).
 contradict.
 }
assert (Triangle A B C) by (conclude_def Triangle ).
close.
Unshelve.
all: (exact A).
Qed.

End Euclid.


