Require Export GeoCoq.Elements.OriginalProofs.proposition_42_bis.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesideflip.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_42B_bis :
   forall B C D E J K R a b c e,
   Triangle a b c -> Midpoint b e c -> nCol J D K -> Midpoint B E C -> Cong E C e c -> nCol R E C ->
   exists X Z, PG X E C Z /\ EF a b e c X E C Z /\ CongA C E X J D K /\ OS R X E C.
Proof.
intros B C D E J K R a b c e H H0 H1 H2 H3 H4.
assert ((BetS B E C /\ Cong B E E C)) by (conclude_def Midpoint );split_hyps.
assert ((BetS b e c /\ Cong b e e c)) by (conclude_def Midpoint );split_hyps.
assert (neq B C) by (forward_using lemma_betweennotequal).
assert (nCol a b c) by (conclude_def Triangle ).
assert (Col B E C) by (conclude_def Col ).
assert (Col E C C) by (conclude_def Col ).
assert_diffs.
assert_diffs.
assert (nCol B C R) by (conclude lemma_NChelper).
rename_H H;let Tf:=fresh in
assert_diffs.
assert (Tf:exists P H, (Out B C H /\ CongA P B H a b c /\ OS P R B C)) by (conclude proposition_23C);destruct Tf as [P[H]];spliter.
assert (Cong B E e c) by (conclude lemma_congruencetransitive).
assert (Cong E C e c) by (conclude lemma_congruencetransitive).
assert (Cong B E e c) by (conclude lemma_congruencetransitive).
assert (Cong B E b e) by (conclude lemma_congruencetransitive).
assert (Cong B C b c) by (conclude cn_sumofparts).
assert (Out B H C) by (conclude lemma_ray5).
assert (nCol B C P) by (conclude_def OS ).
assert (nCol a b c) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists A, (Out B P A /\ Cong B A b a)) by (conclude lemma_layoff);destruct Tf as [A];spliter.
assert (CongA a b c A B C) by (conclude lemma_equalangleshelper).
assert (nCol A B C) by (conclude lemma_equalanglesNC).
assert (Triangle A B C) by (conclude_def Triangle ).
assert (Cong A C a c) by (conclude proposition_04).
assert (Cong E A e a) by (conclude lemma_interior5).
assert (Col B E C) by (conclude_def Col ).
assert (Col B C B) by (conclude_def Col ).
assert (nCol B E A) by (conclude lemma_NChelper).
assert (Col b e c) by (conclude_def Col ).
assert (Col b c b) by (conclude_def Col ).
assert (nCol b e a) by (conclude lemma_NChelper).
assert (Triangle A E B) by (conclude_def Triangle ).
assert (Cong_3 A E B a e b) by (conclude_def Cong_3 ).
assert (ET A E B a e b) by (conclude axiom_congruentequal).
assert (Col C B C) by (conclude_def Col ).
assert (nCol C E A) by (conclude lemma_NChelper).
assert (Triangle A E C) by (conclude_def Triangle ).
assert (Cong_3 A E C a e c) by (conclude_def Cong_3 ).
assert (ET A E C a e c) by (conclude axiom_congruentequal).
assert (Col A E E) by (conclude_def Col ).
assert (TS B A E C) by (conclude_def TS ).
assert (Col a e e) by (conclude_def Col ).
assert (TS b a e c) by (conclude_def TS ).
assert (EF A B E C a b e c) by (conclude axiom_paste3).
assert (EF a b e c A B E C) by (conclude axiom_EFsymmetric).
let Tf:=fresh in
assert (Tf:exists F G, (PG F E C G /\ EF A B E C F E C G /\ CongA C E F J D K /\ Col F G A)) by (conclude proposition_42_bis);destruct Tf as [F[G]];spliter.
assert (EF a b e c F E C G) by (conclude axiom_EFtransitive).
assert (Col B B C) by ColR.
assert (OS R A B C) by (conclude lemma_sameside2).
assert (OS R A C E) by (conclude lemma_samesidecollinear).
assert (Par F G E C) by (conclude_def PG ).
assert (OS R F E C).
by cases on (eq A F \/ neq A F).
{
 assert (OS R A E C) by (Perm).
 assert (OS R F E C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Par E C A F) by (conclude lemma_collinearparallel).
 assert (TP E C F A) by (conclude lemma_paralleldef2B).
 assert (OS F A E C) by (conclude_def TP ).
 assert (OS F R E C) by (conclude lemma_samesidetransitive).
 close.
 }
close.
Qed.

End Euclid.