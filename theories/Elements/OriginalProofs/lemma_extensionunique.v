Require Export GeoCoq.Elements.OriginalProofs.lemma_betweennotequal.
Require Export GeoCoq.Elements.OriginalProofs.lemma_congruencesymmetric.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_extensionunique : 
   forall A B E F, 
   BetS A B E -> BetS A B F -> Cong B E B F ->
   eq E F.
Proof.
intros A B E F H H0 H1.
assert (Cong B E B E) by (conclude cn_congruencereflexive).
assert (Cong A E A E) by (conclude cn_congruencereflexive).
assert (Cong A B A B) by (conclude cn_congruencereflexive).
assert (Cong E E E F) by (conclude axiom_5_line).
assert (~ neq E F).
 {
 intro.
 assert (neq E E) by (conclude axiom_nocollapse).
 contradict.
 }
close.
Qed.

End Euclid.


