Require Export GeoCoq.Elements.OriginalProofs.proposition_10.
Require Export GeoCoq.Elements.OriginalProofs.lemma_rightreverse.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearright.
Require Export GeoCoq.Elements.OriginalProofs.lemma_pointreflectionisometry.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_linereflectionisometry : 
   forall A B C D E F, 
   Per B A C -> Per A B D -> BetS C A E -> BetS D B F -> Cong A C A E -> Cong B D B F ->
   Cong C D E F.
Proof.
intros A B C D E F H H0 H1 H2 H3 H4.
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS B A H /\ Cong B A H A /\ Cong B C H C /\ neq A C)) by (conclude_def Per );destruct Tf as [H];spliter.
let Tf:=fresh in
assert (Tf:exists G, (BetS A B G /\ Cong A B G B /\ Cong A D G D /\ neq B D)) by (conclude_def Per );destruct Tf as [G];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists M, (BetS A M B /\ Cong M A M B)) by (conclude proposition_10);destruct Tf as [M];spliter.
assert (Out B A M) by (conclude lemma_ray4).
assert (Per D B M) by (conclude lemma_8_3).
assert (nCol D B M) by (conclude lemma_rightangleNC).
assert (~ eq D M).
 {
 intro.
 assert (Col D B M) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists R, (BetS D M R /\ Cong M R M D)) by (conclude lemma_extension);destruct Tf as [R];spliter.
assert (Col D B F) by (conclude_def Col ).
assert (Per F B A) by (conclude lemma_collinearright).
assert (Per F B M) by (conclude lemma_8_3).
assert (nCol F B M) by (conclude lemma_rightangleNC).
assert (~ eq F M).
 {
 intro.
 assert (Col F B M) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists Q, (BetS F M Q /\ Cong M Q M F)) by (conclude lemma_extension);destruct Tf as [Q];spliter.
assert (Midpoint D M R) by (conclude_def Midpoint ).
assert (Cong F M M Q) by (Perm).
assert (Midpoint F M Q) by (conclude_def Midpoint ).
assert (Midpoint B M A) by (conclude_def Midpoint ).
assert (Cong F B Q A) by (conclude lemma_pointreflectionisometry).
assert (Cong B F F B) by (conclude cn_equalityreverse).
assert (Cong B D F B) by (conclude lemma_congruencetransitive).
assert (Out A B M) by (conclude lemma_ray4).
assert (Per C A M) by (conclude lemma_8_3).
assert (Cong D M F M) by (conclude lemma_rightreverse).
assert (Cong Q M D M) by (conclude lemma_congruencetransitive).
assert (Cong Q M M R) by (conclude lemma_congruencetransitive).
assert (Cong C M E M) by (conclude lemma_rightreverse).
assert (Midpoint D M R) by (conclude_def Midpoint ).
assert (Midpoint F M Q) by (conclude_def Midpoint ).
assert (Midpoint B M A) by (conclude_def Midpoint ).
assert (Cong F B Q A) by (conclude lemma_pointreflectionisometry).
assert (nCol D B A) by (conclude lemma_rightangleNC).
assert (Cong D B R A) by (conclude lemma_pointreflectionisometry).
assert (Cong Q A D B) by (conclude lemma_congruencetransitive).
assert (Cong Q A R A) by (conclude lemma_congruencetransitive).
assert (Cong D F R Q) by (conclude lemma_pointreflectionisometry).
assert (BetS Q A R) by (conclude lemma_betweennesspreserved).
assert (Midpoint Q A R) by (conclude_def Midpoint ).
assert (Midpoint E A C) by (conclude_def Midpoint ).
assert (Cong C D E F).
by cases on (neq E Q \/ eq E Q).
{
 assert (Cong E Q C R) by (conclude lemma_pointreflectionisometry).
 assert (Cong E F C D) by (conclude axiom_5_line).
 close.
 }
{
 assert (Midpoint F M E) by (conclude cn_equalitysub).
 assert (Cong F B E A) by (conclude lemma_pointreflectionisometry).
 assert (Cong B D A R) by (conclude lemma_pointreflectionisometry).
 assert (Cong F D E R) by (conclude lemma_pointreflectionisometry).
 assert (BetS E A R) by (conclude lemma_betweennesspreserved).
 assert (Cong A C A C) by (conclude cn_congruencereflexive).
 assert (Cong A R B F) by (conclude lemma_congruencetransitive).
 assert (Cong A R A E) by (conclude lemma_congruencetransitive).
 assert (Cong A R A C) by (conclude lemma_congruencetransitive).
 assert (eq R C) by (conclude lemma_extensionunique).
 assert (Col D B F) by (conclude_def Col ).
 assert (Per F B M) by (conclude lemma_collinearright).
 assert (Cong F M D M) by (conclude lemma_rightreverse).
 assert (Cong F M M R) by (conclude lemma_congruencetransitive).
 assert (Cong F M M C) by (conclude cn_equalitysub).
 assert (Cong F M M E) by (conclude cn_equalitysub).
 assert (Cong D M M E) by (conclude lemma_congruencetransitive).
 assert (BetS C M D) by (conclude cn_equalitysub).
 assert (BetS F M E) by (conclude cn_equalitysub).
 assert (Cong C D F E) by (conclude cn_sumofparts).
 close.
 }
(* cases *)
close.
Qed.

End Euclid.


