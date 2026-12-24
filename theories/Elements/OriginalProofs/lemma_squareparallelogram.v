Require Export GeoCoq.Elements.OriginalProofs.proposition_46.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesideflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_righttogether.
Require Export GeoCoq.Elements.OriginalProofs.lemma_diagonalsbisect.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_squareparallelogram : 
   forall A B C D, 
   SQ A B C D ->
   PG A B C D.
Proof.
intros A B C D H.
assert ((Cong A B C D /\ Cong A B B C /\ Cong A B D A /\ Per D A B /\ Per A B C /\ Per B C D /\ Per C D A)) by (conclude_def SQ );split_hyps.
assert (nCol D A B) by (conclude lemma_rightangleNC).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists R, (BetS D A R /\ Cong A R D A)) by (conclude lemma_extension);destruct Tf as [R];spliter.
assert (nCol R A B) by nColR.
let Tf:=fresh in
assert (Tf:exists c E, (SQ A B c E /\ TS E A B R /\ PG A B c E)) by (conclude proposition_46);destruct Tf as [c[E]];spliter.
assert ((Cong A B c E /\ Cong A B B c /\ Cong A B E A /\ Per E A B /\ Per A B c /\ Per B c E /\ Per c E A)) by (conclude_def SQ );split_hyps.
assert (Col R A D) by (conclude_def Col ).
assert_diffs.
assert (Per R A B) by (conclude lemma_collinearright).
assert (BetS E A R) by (conclude lemma_righttogether).
assert (Out A D E) by (conclude_def Out ).
assert (Cong A B E A) by (conclude_def SQ ).
assert (Cong E A D A) by (conclude lemma_congruencetransitive).
assert (Out A D D) by (conclude lemma_ray4).
assert (eq E D) by (conclude lemma_layoffunique).
assert (PG A B c D) by (conclude cn_equalitysub).
assert (Cong A B C D) by (conclude_def SQ ).
assert (SQ A B c D) by (conclude cn_equalitysub).
assert (Cong A B c D) by (conclude_def SQ ).
assert (Cong c D C D) by (conclude lemma_congruencetransitive).
assert (Cong A B B C) by (conclude_def SQ ).
assert (Cong A B B c) by (conclude_def SQ ).
assert (Cong B c B C) by (conclude lemma_congruencetransitive).
assert (Per B C D) by (conclude_def SQ ).
assert (Per B c D) by (conclude_def SQ ).
assert (CongA B c D B C D) by (conclude lemma_Euclid4).
assert ((Cong B D B D /\ CongA c B D C B D /\ CongA c D B C D B)) by (conclude proposition_04);split_hyps.
let Tf:=fresh in
assert (Tf:exists m, (Midpoint A m c /\ Midpoint B m D)) by (conclude lemma_diagonalsbisect);destruct Tf as [m];spliter.
assert ((BetS A m c /\ Cong A m m c)) by (conclude_def Midpoint );split_hyps.
assert ((BetS B m D /\ Cong B m m D)) by (conclude_def Midpoint );split_hyps.
assert (Cong D m D m) by (conclude cn_congruencereflexive).
assert (nCol C D A) by (conclude lemma_rightangleNC).
assert (Per c D A) by (conclude cn_equalitysub).
assert (nCol A c D) by (perm_apply lemma_rightangleNC).
assert (Col A c c) by (conclude_def Col ).
assert (Col A m c) by (conclude_def Col ).
assert (~ Col C D m).
 {
 intro.
 assert (Col B C D) by ColR.
 assert (nCol B C D) by (conclude lemma_rightangleNC).
 contradict.
 }
assert (Out D B m) by (conclude lemma_ray4).
assert (Out D C C) by (conclude lemma_ray4).
assert (CongA C D m c D B) by (perm_apply lemma_equalangleshelper).
assert_diffs.
assert (Out D c c) by (conclude lemma_ray4).
assert (CongA c D m C D m) by (perm_apply lemma_equalangleshelper).
assert (Cong c m C m) by (conclude proposition_04).
assert (Cong A m A m) by (conclude cn_congruencereflexive).
assert (Cong D A D A) by (conclude cn_congruencereflexive).
assert (Per c D A) by (conclude cn_equalitysub).
assert (CongA A D C A D c) by (conclude lemma_Euclid4).
assert (Cong A C A c) by (conclude proposition_04).
assert (BetS A m C) by (conclude lemma_betweennesspreserved).
assert_diffs.
assert (Out A m c) by (conclude lemma_ray4).
assert (Out A m C) by (conclude lemma_ray4).
assert (eq c C) by (conclude lemma_layoffunique).
assert (PG A B C D) by (conclude cn_equalitysub).
close.
Qed.

End Euclid.


