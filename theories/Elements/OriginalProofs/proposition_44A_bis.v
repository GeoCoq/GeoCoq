Require Export GeoCoq.Elements.OriginalProofs.lemma_PGrotate.
Require Export GeoCoq.Elements.OriginalProofs.proposition_33B.
Require Export GeoCoq.Elements.OriginalProofs.proposition_30.
Require Export GeoCoq.Elements.OriginalProofs.lemma_diagonalsbisect.
Require Export GeoCoq.Elements.OriginalProofs.lemma_triangletoparallelogram.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelbetween.
Require Export GeoCoq.Elements.OriginalProofs.proposition_43_bis.
Require Export GeoCoq.Elements.OriginalProofs.proposition_43B.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_44A_bis :
   forall A B D E F G J N,
   PG B E F G -> CongA E B G J D N -> BetS A B E ->
   exists X Y, PG A B X Y /\ CongA A B X J D N /\ EF B E F G Y X B A /\ BetS G B X.
Proof.
intros A B D E F G J N H H0 H1.
assert (Par G F B E) by (conclude_def PG ).
assert (nCol G B E) by (forward_using lemma_parallelNC).
assert (neq G B) by (forward_using lemma_NCdistinct).
let Tf:=fresh in
assert (Tf:exists q, (BetS G B q /\ Cong B q G B)) by (conclude lemma_extension);destruct Tf as [q];spliter.
assert (Col A B E) by (conclude_def Col ).
assert (Col E B B) by (conclude_def Col ).
assert (neq A B) by (forward_using lemma_betweennotequal).
assert (nCol A B G) by nColR.
assert (Col G B q) by (conclude_def Col ).
assert (neq G q) by (forward_using lemma_betweennotequal).
assert (Col G B G) by (conclude_def Col ).
assert (nCol q G A) by nColR.
rename_H H;let Tf:=fresh in
assert (Tf:exists H h T, (BetS H A h /\ CongA h A B A B G /\ CongA h A B G B A /\ CongA B A h G B A /\ CongA H A B A B q /\ CongA H A B q B A /\ CongA B A H q B A /\ Par H h G q /\ Cong H A B q /\ Cong A h G B /\ Cong A T T B /\ Cong H T T q /\ Cong G T T h /\ BetS H T q /\ BetS G T h /\ BetS A T B)) by (conclude proposition_31);destruct Tf as [H[h[T]]];spliter.
assert (Col G B q) by (conclude_def Col ).
assert (neq B G) by (forward_using lemma_NCdistinct).
assert (Par H h B G) by (conclude lemma_collinearparallel).
assert (Col H A h) by (conclude_def Col ).
assert (neq H A) by (forward_using lemma_betweennotequal).
assert (Par G B A H) by (conclude lemma_collinearparallel).
assert (Cong H A G B) by (conclude lemma_congruencetransitive).
assert (Col A B B) by (conclude_def Col ).
assert (Col A T B) by (conclude_def Col ).
assert (nCol B H A) by (forward_using lemma_parallelNC).
assert (nCol H A B) by (forward_using lemma_parallelNC).
assert (OS H G A B) by (conclude_def OS ).
assert ((Par H G A B /\ Cong H G A B)) by (conclude proposition_33B);split_hyps.
assert ((Par G B E F /\ Par G F B E)) by (conclude_def PG );split_hyps.
assert (Col A B E) by (conclude_def Col ).
assert (Par G F A B) by (conclude lemma_collinearparallel).
assert (Col G H F) by (conclude lemma_Playfair).
assert (PG H A B G) by (conclude_def PG ).
let Tf:=fresh in
assert (Tf:exists j, (BetS H j B /\ BetS A j G)) by (conclude lemma_diagonalsmeet);destruct Tf as [j];spliter.
let Tf:=fresh in
assert (Tf:exists k, (BetS G k E /\ BetS B k F)) by (conclude lemma_diagonalsmeet);destruct Tf as [k];spliter.
assert (Col F E E) by (conclude_def Col ).
assert (Col G B B) by (conclude_def Col ).
assert (Col H A A) by (conclude_def Col ).
assert (nCol F E B) by (forward_using lemma_parallelNC).
assert (neq F E) by (forward_using lemma_NCdistinct).
assert (neq G B) by (forward_using lemma_NCdistinct).
assert (nCol H A G) by (forward_using lemma_parallelNC).
assert (neq H A) by (forward_using lemma_NCdistinct).
assert (Par H A F E) by (perm_apply proposition_30).
assert (Cong G B F E) by (forward_using proposition_34).
assert (Cong H A F E) by (conclude lemma_congruencetransitive).
assert (Par G F B E) by (conclude_def PG ).
assert (Par H G A B) by (conclude_def PG ).
assert (TP B E G F) by (conclude lemma_paralleldef2B).
assert (TP A B H G) by (conclude lemma_paralleldef2B).
assert (OS G F B E) by (conclude_def TP ).
assert (OS H G A B) by (conclude_def TP ).
assert (Col A B E) by (conclude_def Col ).
assert (neq A E) by (forward_using lemma_betweennotequal).
assert (OS H G A E) by (conclude lemma_samesidecollinear).
assert (OS G F E A) by (conclude lemma_samesidecollinear).
assert (OS H F A E) by (conclude lemma_samesidetransitive).
assert (Par H F A E) by (conclude proposition_33B).
assert (PG H A E F) by (conclude_def PG ).
assert (nCol H F E) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists t, (Midpoint H t E /\ Midpoint A t F)) by (conclude lemma_diagonalsbisect);destruct Tf as [t];spliter.
assert ((BetS H t E /\ Cong H t t E)) by (conclude_def Midpoint );split_hyps.
assert ((BetS A t F /\ Cong A t t F)) by (conclude_def Midpoint );split_hyps.
let Tf:=fresh in
assert (Tf:exists K, (BetS H B K /\ BetS F E K)) by (conclude postulate_Euclid5);destruct Tf as [K];spliter.
assert (Col F E K) by (conclude_def Col ).
assert (neq F K) by (forward_using lemma_betweennotequal).
assert (Par H A K F) by (conclude lemma_collinearparallel).
assert (Col A H H) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists L, (PG H L K F /\ Col A H L)) by (conclude lemma_triangletoparallelogram);destruct Tf as [L];spliter.
assert (Par H L K F) by (conclude_def PG ).
assert (nCol L K F) by (forward_using lemma_parallelNC).
assert (neq L K) by (forward_using lemma_NCdistinct).
assert (Par G B E F) by (conclude_def PG ).
assert (Col F E E) by (conclude_def Col ).
assert (Col F E K) by (conclude_def Col ).
assert (neq E K) by (forward_using lemma_betweennotequal).
assert (Par G B E K) by (conclude lemma_collinearparallel2).
assert (Col G B B) by (conclude_def Col ).
let Tf:=fresh in
assert (Tf:exists M, (PG B M K E /\ Col G B M)) by (conclude lemma_triangletoparallelogram);destruct Tf as [M];spliter.
assert (Par A H G B) by (conclude_def PG ).
assert (Par B E M K) by (conclude_def PG ).
assert (Par G F B E) by (conclude_def PG ).
assert (nCol E M K) by (forward_using lemma_parallelNC).
assert (nCol B E K) by (forward_using lemma_parallelNC).
assert (nCol G F B) by (forward_using lemma_parallelNC).
assert (Col M K K) by (conclude_def Col ).
assert (Col B E E) by (conclude_def Col ).
assert (Col G F F) by (conclude_def Col ).
assert (neq M K) by (forward_using lemma_NCdistinct).
assert (neq B E) by (forward_using lemma_NCdistinct).
assert (neq G F) by (forward_using lemma_NCdistinct).
assert (Par M K G F) by (conclude proposition_30).
assert (Par H F L K) by (conclude_def PG ).
assert (Par K L G F) by (conclude lemma_collinearparallel).
assert (Col K M L) by (conclude lemma_Playfair).
assert (Par B E M K) by (conclude_def PG ).
assert (Par B E L K) by (conclude lemma_collinearparallel).
assert (Col A B E) by (conclude_def Col ).
assert (Par L K A B) by (conclude lemma_collinearparallel).
assert (BetS L A H) by (conclude lemma_parallelbetween).
assert (nCol B M K) by (forward_using lemma_parallelNC).
assert (neq M B) by (forward_using lemma_NCdistinct).
assert (Par H A M B) by (conclude lemma_collinearparallel).
assert (Par H L K F) by (conclude_def PG ).
assert (nCol H L K) by (forward_using lemma_parallelNC).
assert (neq L H) by (forward_using lemma_NCdistinct).
assert (Par M B L H) by (conclude lemma_collinearparallel).
assert (BetS L M K) by (conclude lemma_parallelbetween).
assert (Par G B E F) by (conclude_def PG ).
assert (Col F E K) by (conclude_def Col ).
assert (neq F K) by (forward_using lemma_betweennotequal).
assert (Par G B K F) by (conclude lemma_collinearparallel).
assert (BetS F G H) by (conclude lemma_parallelbetween).
assert (EF B E F G L M B A) by (conclude proposition_43_bis).
assert (PG A B M L) by (conclude proposition_43B).
assert (neq H F) by (forward_using lemma_betweennotequal).
assert (neq L K) by (forward_using lemma_betweennotequal).
assert (neq H G) by (forward_using lemma_betweennotequal).
assert (neq M K) by (forward_using lemma_betweennotequal).
assert (Par H F L K) by (conclude_def PG ).
assert (~ Meet H F L K)
 by (match goal with Hp : Par H F L K |- _ => unfold Par in Hp;decompose [ex and] Hp;auto end).
assert (BetS G B M) by (conclude lemma_collinearbetween).
assert (CongA A B M G B E) by (conclude proposition_15).
assert (CongA G B E E B G) by (conclude lemma_ABCequalsCBA).
assert (CongA A B M E B G) by (conclude lemma_equalanglestransitive).
assert (CongA A B M J D N) by (conclude lemma_equalanglestransitive).
close.
Qed.

End Euclid.