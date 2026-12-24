Require Export GeoCoq.Elements.OriginalProofs.proposition_44_bis.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paste4_bis.
Require Export GeoCoq.Elements.OriginalProofs.lemma_RTcongruence.
Require Export GeoCoq.Elements.OriginalProofs.lemma_RTsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_14.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_45_bis :
   forall A B C D E J K N O R S,
   nCol J E N -> nCol A B D -> nCol C B D -> BetS A O C -> BetS B O D -> neq R K -> nCol K R S ->
   exists X Z U, PG X K Z U /\ CongA X K Z J E N /\ EF X K Z U A B C D /\ Out K R Z /\ OS X S K Z.
Proof.
intros A B C D E J K N O R S H H0 H1 H2 H3 H4 H5.
assert (neq B D) by (forward_using lemma_NCdistinct).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists m, (BetS B m D /\ Cong m B m D)) by (conclude proposition_10);destruct Tf as [m];spliter.
assert (Midpoint B m D) by (conclude_def Midpoint ).
assert (neq B m) by (forward_using lemma_betweennotequal).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists P, (BetS R K P /\ Cong K P B m)) by (conclude lemma_extension);destruct Tf as [P];spliter.
assert (Triangle A B D) by (conclude_def Triangle ).
assert (neq P K) by (forward_using lemma_betweennotequal).
assert_diffs.
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS P K H /\ Cong K H P K)) by (conclude lemma_extension);destruct Tf as [H];spliter.
assert (Midpoint P K H) by (conclude_def Midpoint ).
assert (Cong K H B m) by (conclude lemma_congruencetransitive).
assert (Cong K H m D) by (conclude lemma_congruencetransitive).
assert (neq P K) by (forward_using lemma_betweennotequal).
assert (neq H K) by (forward_using lemma_betweennotequal).
assert (nCol H K S) by nColR.
let Tf:=fresh in
assert (Tf:exists F G, (PG F K H G /\ EF A B m D F K H G /\ CongA H K F J E N /\ OS S F K H)) by (conclude proposition_42B_bis);destruct Tf as [F[G]];spliter.
assert (Triangle D B C) by (conclude_def Triangle ).
assert (Par F K H G) by (conclude_def PG ).
assert (nCol H G K) by (forward_using lemma_parallelNC).
let Tf:=fresh in
assert (Tf:exists M L e, (PG G H M L /\ CongA G H M J E N /\ EF D B e C G H M L /\ Midpoint B e C /\ TS M G H K)) by (conclude proposition_44_bis);destruct Tf as [M[L[e]]];spliter.
assert (BetS B e C) by (conclude_def Midpoint ).
assert (Par F K H G) by (conclude_def PG ).
assert (neq H K) by (forward_using lemma_NCdistinct).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists s, (BetS H K s /\ Cong K s H K)) by (conclude lemma_extension);destruct Tf as [s];spliter.
assert (Par F G K H) by (conclude_def PG ).
assert (TP K H F G) by (conclude lemma_paralleldef2B).
assert (OS F G K H) by (conclude_def TP ).
assert (RT F K H K H G) by (conclude proposition_29C).
assert (CongA G H M H K F) by (perm_apply lemma_equalanglestransitive).
assert (nCol F K H) by (perm_apply lemma_equalanglesNC).
assert (CongA F K H H K F) by (conclude lemma_ABCequalsCBA).
assert (CongA F K H G H M) by (conclude lemma_equalanglestransitive).
assert (RT G H M K H G) by (conclude lemma_RTcongruence).
assert (RT K H G G H M) by (conclude lemma_RTsymmetric).
assert (neq H G) by (forward_using lemma_NCdistinct).
assert (Out H G G) by (conclude lemma_ray4).
assert (BetS K H M) by (conclude proposition_14).
assert (neq F K) by (forward_using lemma_NCdistinct).
assert (nCol G H M) by (conclude lemma_equalanglesNC).
assert (neq G H) by (forward_using lemma_NCdistinct).
assert (Par G H M L) by (conclude_def PG ).
assert (nCol H M L) by (forward_using lemma_parallelNC).
assert (neq L M) by (forward_using lemma_NCdistinct).
assert (Col F K K) by (conclude_def Col ).
assert (Col G H H) by (conclude_def Col ).
assert (Col L M M) by (conclude_def Col ).
assert_diffs.
assert (Par F K L M) by (conclude proposition_30).
assert (Par F G K H) by (conclude_def PG ).
assert (Par G L H M) by (conclude_def PG ).
assert (Col K H M) by (conclude_def Col ).
assert (neq M K) by (forward_using lemma_betweennotequal).
assert (Par F G M K) by (conclude lemma_collinearparallel).
assert (Par G L K M) by (conclude lemma_collinearparallel).
assert (Col G F L) by (perm_apply lemma_Playfair).
assert (nCol F L M) by (forward_using lemma_parallelNC).
assert (neq L F) by (forward_using lemma_NCdistinct).
assert_diffs.
assert (Par M K L F) by (conclude lemma_collinearparallel).
assert (PG F K M L) by (conclude_def PG ).
assert (nCol F K H) by (forward_using lemma_parallelNC).
assert (CongA F K H H K F) by (conclude lemma_ABCequalsCBA).
assert (CongA F K H J E N) by (conclude lemma_equalanglestransitive).
assert (neq K H) by (forward_using lemma_betweennotequal).
assert (Out K H M) by (conclude lemma_ray4).
assert (Out K M H) by (conclude lemma_ray5).
assert (neq K F) by (forward_using lemma_NCdistinct).
assert (Out K F F) by (conclude lemma_ray4).
assert (nCol F K M) by (forward_using lemma_parallelNC).
assert (CongA F K M F K M) by (conclude lemma_equalanglesreflexive).
assert (CongA F K M F K H) by (conclude lemma_equalangleshelper).
assert (CongA F K M J E N) by (conclude lemma_equalanglestransitive).
assert (Col B O D) by (conclude_def Col ).
assert (TS A B D C) by (conclude_def TS ).
assert (TP G H L M) by (conclude lemma_paralleldef2B).
assert (OS L M G H) by (conclude_def TP ).
assert (TP G H F K) by (conclude lemma_paralleldef2B).
assert (OS F K G H) by (conclude_def TP ).
assert (Col G H H) by (conclude_def Col ).
assert (TS K G H M) by (conclude_def TS ).
assert (TS F G H M) by (conclude lemma_planeseparation).
assert (TS L G H F) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists t, (BetS L t F /\ Col G H t /\ nCol G H L)) by (conclude_def TS );destruct Tf as [t];spliter.
assert (neq F L) by (forward_using lemma_NCdistinct).
assert (~ neq t G).
 {
 intro.
 assert (Col G L H) by ColR.
 contradict.
 }
assert (BetS L G F) by (conclude cn_equalitysub).
let Tf:=fresh in
assert (Tf:exists j, (BetS F j M /\ BetS K j L)) by (conclude lemma_diagonalsmeet);destruct Tf as [j];spliter.
assert (EF A B C D F K M L) by (apply (lemma_paste4_bis A B C D F G H j K L M O e m); Perm).
assert (EF F K M L A B C D) by (conclude axiom_EFsymmetric).
assert (BetS P K M) by (conclude lemma_3_7b).
assert (Out K R M) by (conclude_def Out ).
assert (Col K H M) by (conclude_def Col ).
assert (OS F S K M) by (conclude lemma_samesidecollinear).
close.
Qed.

End Euclid.