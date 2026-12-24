Require Export GeoCoq.Elements.OriginalProofs.lemma_notperp.
Require Export GeoCoq.Elements.OriginalProofs.lemma_pointreflectionisometry.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma proposition_11B : 
   forall A B C P, 
   BetS A C B -> nCol A B P ->
   exists X, Per A C X /\ TS X A B P.
Proof.
intros A B C P H H0.
let Tf:=fresh in
assert (Tf:exists M, (nCol A B M /\ OS M P A B /\ ~ Per A C M)) by (conclude lemma_notperp);destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists Q, Perp_at M Q A B Q) by (conclude proposition_12);destruct Tf as [Q];spliter.
let Tf:=fresh in
assert (Tf:exists E, (Col M Q Q /\ Col A B Q /\ Col A B E /\ Per E Q M)) by (conclude_def Perp_at );destruct Tf as [E];spliter.
assert (~ eq M Q).
 {
 intro.
 assert (Col A B M) by (conclude cn_equalitysub).
 contradict.
 }
assert (~ eq C Q).
 {
 intro.
 assert (Per E C M) by (conclude cn_equalitysub).
 assert (Col E C A) by ColR.
 assert_diffs.
 assert (Per A C M) by (conclude lemma_collinearright).
 contradict.
 }
assert (Col E Q C) by ColR.
assert (Per C Q M) by (conclude lemma_collinearright).
let Tf:=fresh in
assert (Tf:exists G, (BetS Q G C /\ Cong G Q G C)) by (conclude proposition_10);destruct Tf as [G];spliter.
assert (~ eq M G).
 {
 intro.
 assert (BetS Q M C) by (conclude cn_equalitysub).
 assert (Col A B M) by ColR.
 contradict.
 }
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS M G H /\ Cong G H M G)) by (conclude lemma_extension);destruct Tf as [H];spliter.
assert (Midpoint M G H) by (conclude_def Midpoint ).
assert (Midpoint Q G C) by (conclude_def Midpoint ).
assert (Col Q G C) by (conclude_def Col ).
assert_diffs.
assert (Per G Q M) by (conclude lemma_collinearright).
let Tf:=fresh in
assert (Tf:exists J, (BetS M Q J /\ Cong Q J M Q)) by (conclude lemma_extension);destruct Tf as [J];spliter.
assert (Cong M G J G) by (conclude lemma_rightreverse).
assert (Per J Q G) by (conclude_def Per ).
assert (~ eq J G).
 {
 intro.
 assert (nCol J Q G) by (conclude lemma_rightangleNC).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists K, (BetS J G K /\ Cong G K J G)) by (conclude lemma_extension);destruct Tf as [K];spliter.
assert (Midpoint J G K) by (conclude_def Midpoint ).
assert (Cong M Q H C) by (conclude lemma_pointreflectionisometry).
assert_diffs.
assert (Cong Q J C K) by (conclude lemma_pointreflectionisometry).
assert (Cong M J H K) by (conclude lemma_pointreflectionisometry).
assert (BetS H C K) by (conclude lemma_betweennesspreserved).
assert (Cong H G J G) by (conclude lemma_congruencetransitive).
assert (Cong H G K G) by (perm_apply lemma_congruencetransitive).
assert (Cong H C Q J) by (conclude lemma_congruencetransitive).
assert (Cong H C K C) by (perm_apply lemma_congruencetransitive).
assert (neq C G) by (forward_using lemma_betweennotequal).
assert_diffs.
assert_diffs.
assert (Per H C G) by (conclude_def Per ).
assert (Col G C A) by ColR.
assert (Per A C H) by (conclude lemma_collinearright).
assert (Col A B G) by ColR.
assert (TS M A B H) by (conclude_def TS ).
assert (TS H A B P) by (perm_apply lemma_planeseparation).
close.
Qed.

End Euclid.
