Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_pointreflectionisometry.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_27.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma proposition_31 : 
   forall A B C D, 
   BetS B D C -> nCol B C A ->
   exists X Y Z, BetS X A Y /\ CongA Y A D A D B /\ CongA Y A D B D A /\ CongA D A Y B D A /\ CongA X A D A D C /\ CongA X A D C D A /\ CongA D A X C D A /\ Par X Y B C /\ Cong X A D C /\ Cong A Y B D /\ Cong A Z Z D /\ Cong X Z Z C /\ Cong B Z Z Y /\ BetS X Z C /\ BetS B Z Y /\ BetS A Z D.
Proof.
intros A B C D H H0.
assert (Col B D C) by (conclude_def Col ).
assert (~ eq A D).
 {
 intro.
 assert (Col B A C) by (conclude cn_equalitysub).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS A M D /\ Cong M A M D)) by (conclude proposition_10);destruct Tf as [M];spliter.
assert (Col C B B) by (conclude_def Col ).
assert_diffs.
assert (nCol B D A) by (conclude lemma_NChelper).
assert (Col B D C) by (conclude_def Col ).
assert (Col B D D) by (conclude_def Col ).
assert (nCol C D A) by (conclude lemma_NChelper).
assert (Col A M D) by (conclude_def Col ).
assert (Col A D A) by (conclude_def Col ).
assert (nCol A M C) by (conclude lemma_NChelper).
assert (~ eq C M).
 {
 intro.
 assert (Col A C M) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS C M E /\ Cong M E M C)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Midpoint C M E) by (conclude_def Midpoint ).
assert (nCol A M B) by (conclude lemma_NChelper).
assert (~ eq B M).
 {
 intro.
 assert (Col A B M) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (BetS B M F /\ Cong M F M B)) by (conclude lemma_extension);destruct Tf as [F];spliter.
assert (Midpoint B M F) by (conclude_def Midpoint ).
assert (Midpoint D M A) by (conclude_def Midpoint ).
assert (Cong B D F A) by (conclude lemma_pointreflectionisometry).
assert (Cong D C A E) by (conclude lemma_pointreflectionisometry).
assert (Cong B C F E) by (conclude lemma_pointreflectionisometry).
assert (BetS F A E) by (conclude lemma_betweennesspreserved).
assert_diffs.
assert (Out A F F) by (conclude lemma_ray4).
assert (Out D B B) by (conclude lemma_ray4).
assert (Out D A A) by (conclude lemma_ray4).
assert (Out A D D) by (conclude lemma_ray4).
assert (Col B M F) by (conclude_def Col ).
assert (Col B M M) by (conclude_def Col ).
assert (nCol F M A) by (conclude lemma_NChelper).
assert (Col A M A) by (conclude_def Col ).
assert (Col A M D) by (conclude_def Col ).
assert (nCol A D F) by (conclude lemma_NChelper).
assert (Midpoint A M D) by (conclude_def Midpoint ).
assert (Cong B A F D) by (conclude lemma_pointreflectionisometry).
assert (Cong A D D A) by (conclude cn_equalityreverse).
assert (CongA F A D B D A) by (conclude_def CongA ).
assert (nCol B D A) by (conclude lemma_NChelper).
assert (CongA B D A A D B) by (conclude lemma_ABCequalsCBA).
assert (CongA F A D A D B) by (conclude lemma_equalanglestransitive).
assert (CongA F A D D A F) by (conclude lemma_ABCequalsCBA).
assert (CongA A D B D A F) by (conclude lemma_equalanglestransitive).
assert (CongA A D B B D A) by (conclude lemma_ABCequalsCBA).
assert (CongA D A F B D A) by (conclude lemma_equalanglestransitive).
assert (TS B A D F) by (conclude_def TS ).
assert (Par F E C B) by (conclude proposition_27).
assert (Out A E E) by (conclude lemma_ray4).
assert (Out D C C) by (conclude lemma_ray4).
assert (Midpoint E M C) by (conclude_def Midpoint ).
assert (~ eq E D).
 {
 intro.
 assert (BetS C M D) by (conclude cn_equalitysub).
 assert (Col C M D) by (conclude_def Col ).
 assert (Col A M D) by (conclude_def Col ).
 assert (Col D C A) by (conclude lemma_collinear4).
 assert (Col C A B) by (conclude lemma_collinear4).
 contradict.
 }
assert (neq E D) by auto.
assert (Cong E D C A) by (conclude lemma_pointreflectionisometry).
assert (Cong A E D C) by (conclude lemma_pointreflectionisometry).
assert (Col E A F) by (conclude_def Col ).
assert (Col F A A) by (conclude_def Col ).
assert (nCol E A D) by (conclude lemma_NChelper).
assert (CongA E A D C D A) by (conclude_def CongA ).
assert (CongA C D A A D C) by (conclude lemma_ABCequalsCBA).
assert (CongA E A D A D C) by (conclude lemma_equalanglestransitive).
assert (CongA D A E E A D) by (conclude lemma_ABCequalsCBA).
assert (CongA D A E C D A) by (conclude lemma_equalanglestransitive).
perm_def.
Qed.

End Euclid.
