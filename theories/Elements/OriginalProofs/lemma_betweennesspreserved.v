Require Export GeoCoq.Elements.OriginalProofs.lemma_betweennotequal.
Require Export GeoCoq.Elements.OriginalProofs.lemma_localextension.
Require Export GeoCoq.Elements.OriginalProofs.lemma_congruencesymmetric.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_betweennesspreserved : 
   forall A B C a b c, 
   Cong A B a b -> Cong A C a c -> Cong B C b c -> BetS A B C ->
   BetS a b c.
Proof.
intros A B C a b c H H0 H1 H2.
assert (neq A B) by (forward_using lemma_betweennotequal).
assert (neq a b) by (conclude axiom_nocollapse).
assert (neq B C) by (forward_using lemma_betweennotequal).
assert (neq b c) by (conclude axiom_nocollapse).
let Tf:=fresh in
assert (Tf:exists d, (BetS a b d /\ Cong b d b c)) by (conclude lemma_localextension);destruct Tf as [d];spliter.
assert (Cong b d B C) by (conclude cn_congruencetransitive).
assert (Cong C C c d) by (conclude axiom_5_line).
assert (~ neq c d).
 {
 intro.
 assert (neq C C) by (conclude axiom_nocollapse).
 contradict.
 }
assert (BetS a b c) by (conclude cn_equalitysub).
close.
Qed.

End Euclid.


