Require Export GeoCoq.Elements.OriginalProofs.proposition_35_bis.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paste4_rectangles.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelfacts.
Require Export GeoCoq.Elements.OriginalProofs.lemma_rectangleonbase.
Require Export GeoCoq.Elements.OriginalProofs.proposition_30.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma lemma_paste4_bis :
   forall A B C D F G H J K L M P e m,
   EF A B m D F K H G -> EF D B e C G H M L ->
   BetS A P C -> BetS B P D -> BetS K H M -> BetS F G L ->
   BetS B m D -> BetS B e C -> BetS F J M -> BetS K J L ->
   nCol A B D -> nCol C B D -> PG F K H G -> PG G H M L ->
   EF A B C D F K M L.
Proof.
intros A B C D F G H J K L M P e m.
intros H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13.
assert ((Par F K H G /\ Par F G K H)) by (conclude_def PG );split_hyps.
assert ((Par G H M L /\ Par G L H M)) by (conclude_def PG );split_hyps.
assert (nCol F G K) by (forward_using lemma_parallelNC).
assert (nCol F K H) by (forward_using lemma_parallelNC).
assert (nCol G H M) by (forward_using lemma_parallelNC).
assert (nCol G L H) by (forward_using lemma_parallelNC).
assert (neq K F) by (forward_using lemma_NCdistinct).
assert (neq H K) by (forward_using lemma_NCdistinct).
assert (neq H G) by (forward_using lemma_NCdistinct).
assert (neq H M) by (forward_using lemma_NCdistinct).
assert (neq F L) by (forward_using lemma_betweennotequal).
assert (neq K M) by (forward_using lemma_betweennotequal).
assert (neq G L) by (forward_using lemma_betweennotequal).
assert (nCol L H M) by (forward_using lemma_parallelNC).
assert (neq L M) by (forward_using lemma_NCdistinct).
assert_diffs.
assert (Col F G L) by (conclude_def Col ).
assert (Col F G F) by (conclude_def Col ).
assert (Col F L F) by (conclude_def Col ).
assert (Col F L L) by (conclude_def Col ).
assert (Col K H M) by (conclude_def Col ).
assert (Col K H K) by (conclude_def Col ).
assert (Col K H H) by (conclude_def Col ).
assert (Par K H F L) by (conclude lemma_collinearparallel2).
assert (Par F L K M) by (conclude lemma_collinearparallel2).
assert (Par F L H M) by (conclude lemma_collinearparallel2).
assert (Col K F F) by (conclude_def Col ).
assert (Col H G G) by (conclude_def Col ).
assert (Col M L L) by (conclude_def Col ).
assert_diffs.
assert (Par K F M L) by (apply (proposition_30 K F M L H G F G L); Perm).
assert (PG F K M L) by (conclude_def PG ).
let Tf:=fresh in
assert (Tf:exists F' G', (RE F' G' H K /\ Col F L F' /\ Col F L G')) by (conclude lemma_rectangleonbase);destruct Tf as [F'[G']];spliter.
let Tf:=fresh in
assert (Tf:exists G2 L', (RE G2 L' M H /\ Col F L G2 /\ Col F L L')) by (conclude lemma_rectangleonbase);destruct Tf as [G2[L']];spliter.
assert ((Per K F' G' /\ Per F' G' H /\ Per G' H K /\ Per H K F' /\ CR F' H G' K)) by (conclude_def RE );split_hyps.
assert ((Per H G2 L' /\ Per G2 L' M /\ Per L' M H /\ Per M H G2 /\ CR G2 M L' H)) by (conclude_def RE );split_hyps.
assert (Per K H G2) by (conclude lemma_collinearright).
assert (eq G2 G') by (apply (lemma_perpunique K H F L G2 G'); Perm).
assert (RE G' L' M H) by (conclude cn_equalitysub).
assert (PG F' G' H K) by (conclude lemma_rectangleparallelogram).
assert (PG G' L' M H) by (conclude lemma_rectangleparallelogram).
assert ((Par F' G' H K /\ Par F' K G' H)) by (conclude_def PG );split_hyps.
assert ((Par G' L' M H /\ Par G' H L' M)) by (conclude_def PG );split_hyps.
assert (nCol F' K G') by (forward_using lemma_parallelNC).
assert (neq K F') by (forward_using lemma_NCdistinct).
assert (nCol G' H L') by (forward_using lemma_parallelNC).
assert (neq H G') by (forward_using lemma_NCdistinct).
assert (nCol G' L' M) by (forward_using lemma_parallelNC).
assert (neq M L') by (forward_using lemma_NCdistinct).
assert (TP G' H F' K) by (conclude lemma_paralleldef2B).
assert (OS F' K G' H) by (conclude_def TP ).
assert (TP G' H L' M) by (conclude lemma_paralleldef2B).
assert (OS L' M G' H) by (conclude_def TP ).
assert (nCol G' H K) by (forward_using lemma_parallelNC).
assert (Col G' H H) by (conclude_def Col ).
assert (TS K G' H M) by (conclude_def TS ).
assert (TS F' G' H M) by (conclude lemma_planeseparation).
assert (TS L' G' H F') by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists X, (BetS F' X L' /\ Col G' H X /\ nCol G' H F')) by (conclude_def TS );destruct Tf as [X];spliter.
assert (neq F' L') by (forward_using lemma_betweennotequal).
assert (Col F' X L') by (conclude_def Col ).
assert (Col F' L' G') by ColR.
assert (Col H G' G') by (conclude_def Col ).
assert_diffs.
assert (Par K H F' L') by (apply (lemma_collinearparallel2 K H F L F' L'); Perm).
assert (nCol F' L' H) by (forward_using lemma_parallelNC).
assert_diffs.
assert (eq X G') by (apply (lemma_intersectionunique F' L' H G' X G'); Perm).
assert (BetS F' G' L') by (conclude cn_equalitysub).
assert (Par K M F' L') by (apply (lemma_collinearparallel2 K M F L F' L'); Perm).
assert (Col K F' F') by (conclude_def Col ).
assert (Col M L' L') by (conclude_def Col ).
assert_diffs.
assert (Par K F' M L') by (apply (proposition_30 K F' M L' H G' F' G' L'); Perm).
assert (PG F' L' M K) by (conclude_def PG ).
let Tf:=fresh in
assert (Tf:exists J', (BetS F' J' M /\ BetS L' J' K)) by (conclude lemma_diagonalsmeet);destruct Tf as [J'];spliter.
assert (Col F G F') by ColR.
assert (Col F G G') by ColR.
assert (PG F' K H G') by (conclude_def PG ).
assert (EF F K H G F' K H G') by (apply (proposition_35_bis F K H G F' G'); Perm).
assert (EF A B m D F' K H G') by (conclude axiom_EFtransitive).
assert (Col G L G') by ColR.
assert (Col G L L') by ColR.
assert (PG G' H M L') by (conclude_def PG ).
assert (EF G H M L G' H M L') by (apply (proposition_35_bis G H M L G' L'); Perm).
assert (EF D B e C G' H M L') by (conclude axiom_EFtransitive).
assert (EF A B C D F' K M L') by (apply (lemma_paste4_rectangles A B C D F' G' H J' K L' M P e m); Perm).
assert (PG F' K M L') by (conclude_def PG ).
assert (EF F K M L F' K M L') by (apply (proposition_35_bis F K M L F' L'); Perm).
assert (EF F' K M L' F K M L) by (conclude axiom_EFsymmetric).
assert (EF A B C D F K M L) by (conclude axiom_EFtransitive).
close.
Qed.

End Euclid.