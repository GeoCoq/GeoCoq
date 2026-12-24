Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.proposition_31short.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_32 : 
   forall A B C D, 
   Triangle A B C -> BetS B C D ->
   SumA C A B A B C A C D.
Proof.
intros A B C D H H0.
assert (nCol A B C) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists F, (BetS B A F /\ Cong A F B A)) by (conclude lemma_extension);destruct Tf as [F];spliter.
assert (Col B A F) by (conclude_def Col ).
assert (Col A B B) by (conclude_def Col ).
assert_diffs.
assert (nCol F B C) by (conclude lemma_NChelper).
rename_H H;let Tf:=fresh in
assert (Tf:exists E H S, (BetS E C H /\ CongA E C A C A B /\ Par E H F B /\ BetS E S B /\ BetS C S A)) by (conclude proposition_31short);destruct Tf as [E[H[S]]];spliter.
let Tf:=fresh in
assert (Tf:exists G, (BetS C B G /\ Cong B G C B)) by (conclude lemma_extension);destruct Tf as [G];spliter.
assert (neq C A) by (forward_using lemma_NCdistinct).
let Tf:=fresh in
assert (Tf:exists J, (BetS C A J /\ Cong A J C A)) by (conclude lemma_extension);destruct Tf as [J];spliter.
let Tf:=fresh in
assert (Tf:exists K, (BetS A C K /\ Cong C K A C)) by (conclude lemma_extension);destruct Tf as [K];spliter.
let Tf:=fresh in
assert (Tf:exists M, (BetS A B M /\ Cong B M A B)) by (conclude lemma_extension);destruct Tf as [M];spliter.
assert (Par E H A B) by (conclude lemma_collinearparallel).
assert (Col C S A) by (conclude_def Col ).
assert (neq C S) by (forward_using lemma_betweennotequal).
assert_diffs.
assert (Col A C C) by (conclude_def Col ).
assert (nCol S C B) by (conclude lemma_NChelper).
assert (Col E S B) by (conclude_def Col ).
assert (Col B S B) by (conclude_def Col ).
assert (neq B E) by (forward_using lemma_betweennotequal).
assert (nCol B E C) by (conclude lemma_NChelper).
assert (Col B E E) by (conclude_def Col ).
assert (neq S E) by (forward_using lemma_betweennotequal).
assert (nCol S E C) by (conclude lemma_NChelper).
assert (Col S C C) by (conclude_def Col ).
assert (Col C S A) by (conclude_def Col ).
assert (neq C A) by (forward_using lemma_betweennotequal).
assert (nCol C A E) by (conclude lemma_NChelper).
assert (Col A B M) by (conclude_def Col ).
assert (neq M A) by (forward_using lemma_betweennotequal).
assert (neq B E) by (forward_using lemma_betweennotequal).
assert (Col C E H) by (conclude_def Col ).
assert (Col C E E) by (conclude_def Col ).
assert (neq H E) by (forward_using lemma_betweennotequal).
assert (nCol H E A) by (conclude lemma_NChelper).
let Tf:=fresh in
assert (Tf:exists Q, (BetS A Q H /\ BetS E S Q)) by (conclude postulate_Pasch_outer);destruct Tf as [Q];spliter.
assert (Col E S Q) by (conclude_def Col ).
assert (Col E B Q) by (conclude lemma_collinear4).
let Tf:=fresh in
assert (Tf:exists L, (BetS H E L /\ Cong E L C E)) by (conclude lemma_extension);destruct Tf as [L];spliter.
assert (Col L E H) by (conclude_def Col ).
assert (Col A B M) by (conclude_def Col ).
assert (neq A M) by (forward_using lemma_betweennotequal).
assert (neq A B) by (forward_using lemma_betweennotequal).
assert (~ Meet A M L H).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists c, (neq A M /\ neq L H /\ Col A M c /\ Col L H c)) by (conclude_def Meet );destruct Tf as [c];spliter.
 assert (Col H E L) by (conclude_def Col ).
 assert (neq L H) by (forward_using lemma_betweennotequal).
 assert (Col H c E) by (conclude lemma_collinear4).
 assert (Col A B M) by (conclude_def Col ).
 assert (neq M A) by (forward_using lemma_betweennotequal).
 assert (Col A B c) by (conclude lemma_collinear4).
 assert (Col B A F) by (conclude_def Col ).
 assert (Col B c F) by (conclude lemma_collinear4).
 assert (Meet E H F B) by (conclude_def Meet ).
 assert (~ Meet E H F B) by (conclude_def Par ).
 contradict.
 }
assert_diffs.
assert (BetS B Q E) by (conclude lemma_collinearbetween).
assert (Col A Q H) by (conclude_def Col ).
assert (Col A H H) by (conclude_def Col ).
assert (neq Q H) by (forward_using lemma_betweennotequal).
assert (nCol Q H E) by (conclude lemma_NChelper).
assert (Col Q E E) by (conclude_def Col ).
assert (nCol B E H) by (conclude lemma_NChelper).
let Tf:=fresh in
assert (Tf:exists T, (BetS B T C /\ BetS H T Q)) by (conclude postulate_Pasch_inner);destruct Tf as [T];spliter.
assert (BetS A T H) by (conclude lemma_3_5b).
assert (Col B T C) by (conclude_def Col ).
assert (TS A C B H) by (conclude_def TS ).
assert (Par H E M A) by (perm_apply lemma_collinearparallel).
assert ((CongA H C B C B A /\ CongA D C E C B A /\ RT E C B C B A)) by (conclude proposition_29);split_hyps.
assert (CongA C B A A B C) by (conclude lemma_ABCequalsCBA).
assert (BetS T C D) by (conclude lemma_3_6a).
assert (neq T D) by (forward_using lemma_betweennotequal).
assert (Col B C D) by (conclude_def Col ).
assert_diffs.
assert (nCol T D A) by (conclude lemma_NChelper).
assert (Col A T A) by (conclude_def Col ).
assert (Col A T H) by (conclude_def Col ).
assert (neq A H) by (forward_using lemma_betweennotequal).
assert (nCol A H D) by (conclude lemma_NChelper).
let Tf:=fresh in
assert (Tf:exists R, (BetS D R A /\ BetS H C R)) by (conclude postulate_Pasch_outer);destruct Tf as [R];spliter.
assert (Out C E R) by (conclude_def Out ).
assert (Out C A A) by (conclude lemma_ray4).
assert (neq C D) by (forward_using lemma_betweennotequal).
assert (CongA B A C A C R) by (conclude lemma_equalangleshelper).
assert (CongA C A B B A C) by (conclude lemma_ABCequalsCBA).
assert (CongA C A B A C R) by (conclude lemma_equalanglestransitive).
assert (Out C D D) by (conclude lemma_ray4).
assert (CongA A B C D C E) by (perm_apply lemma_equalanglestransitive).
assert (CongA A B C D C R) by (conclude lemma_equalangleshelper).
assert (Col D R A) by (conclude_def Col ).
assert (Col A D D) by (conclude_def Col ).
assert (neq R D) by (forward_using lemma_betweennotequal).
assert_diffs.
assert (nCol R D H) by (conclude lemma_NChelper).
assert (Col H C R) by (conclude_def Col ).
assert (Col R H R) by (conclude_def Col ).
assert (neq R C) by (forward_using lemma_betweennotequal).
assert (nCol R C D) by (conclude lemma_NChelper).
assert (CongA D C R R C D) by (conclude lemma_ABCequalsCBA).
assert (CongA A B C R C D) by (conclude lemma_equalanglestransitive).
assert (SumA C A B A B C A C D) by (conclude_def SumA ).
close.
Qed.

End Euclid.


