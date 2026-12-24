Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_30A : 
   forall A B C D E F G H K, 
   Par A B E F -> Par C D E F -> BetS G H K -> BetS A G B -> BetS E H F -> BetS C K D -> TS A G H F -> TS F H K C ->
   Par A B C D.
Proof.
intros A B C D E F G H K H0 H1 H2 H3 H4 H5 H6 H7.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists P, (BetS H G P /\ Cong G P G H)) by (conclude lemma_extension);destruct Tf as [P];spliter.
assert (BetS P G K) by (conclude lemma_3_7b).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M F /\ Col G H M /\ nCol G H A)) by (conclude_def TS );destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists N, (BetS F N C /\ Col H K N /\ nCol H K F)) by (conclude_def TS );destruct Tf as [N];spliter.
assert (~ Meet C D E F) by (conclude_def Par ).
assert (nCol G H A) by (conclude_def TS ).
assert (CongA A G H G H F) by (conclude (proposition_29 A B E F P G H)).
assert (Out G A A) by (conclude lemma_ray4).
assert (Out G H K) by (conclude lemma_ray4).
assert (CongA A G H A G H) by (conclude lemma_equalanglesreflexive).
assert (CongA A G K A G H) by (perm_apply lemma_equalangleshelper).
assert (CongA A G K G H F) by (conclude lemma_equalanglestransitive).
assert (Col E H F) by (conclude_def Col ).
assert (Col F H H) by (conclude_def Col ).
assert (Col E H F) by (conclude_def Col ).
assert (Col E H H) by (conclude_def Col ).
assert (nCol H K F) by (perm_apply lemma_NChelper).
assert (Col H K H) by (conclude_def Col ).
assert (Col C K D) by (conclude_def Col ).
assert (Col E H F) by (conclude_def Col ).
assert (BetS K N H) by (conclude lemma_collinearbetween).
assert_diffs.
assert (nCol H N F) by (conclude lemma_NChelper).
assert (Col F N C) by (conclude_def Col ).
assert (Col F N N) by (conclude_def Col ).
assert (nCol C N H) by (conclude lemma_NChelper).
assert (Col H N K) by (conclude_def Col ).
assert (Col H N H) by (conclude_def Col ).
assert (nCol H K C) by (conclude lemma_NChelper).
assert (nCol H K E) by (perm_apply lemma_NChelper).
assert (OS E C H K) by (conclude_def OS ).
assert (Col H K K) by (conclude_def Col ).
assert (TS C H K D) by (conclude_def TS ).
assert (TS E H K D) by (conclude lemma_planeseparation).
assert (CongA G H F H K D) by (conclude proposition_29).
assert (Col C K D) by (conclude_def Col ).
assert (Col C K K) by (conclude_def Col ).
assert (nCol D K H) by (conclude lemma_NChelper).
assert (CongA H K D H K D) by (conclude lemma_equalanglesreflexive).
assert (Out K D D) by (conclude lemma_ray4).
assert (Out K H G) by (conclude lemma_ray4).
assert (CongA H K D G K D) by (conclude lemma_equalangleshelper).
assert (CongA G H F G K D) by (conclude lemma_equalanglestransitive).
assert (CongA A G K G K D) by (conclude lemma_equalanglestransitive).
assert (Col G H K) by (conclude_def Col ).
assert (Col H K M) by (perm_apply lemma_collinear4).
assert (Col K M G) by (conclude lemma_collinear4).
assert (Col K N G) by (conclude lemma_collinear4).
assert (nCol A G K) by (conclude lemma_equalanglesNC).
assert (Col H K K) by (conclude_def Col ).
assert (nCol G K C) by (conclude lemma_NChelper).
assert (OS A C G K) by (conclude_def OS ).
assert (Col G K K) by (conclude_def Col ).
assert (TS C G K D) by (conclude_def TS ).
assert (TS A G K D) by (conclude lemma_planeseparation).
assert (Par A B C D) by (conclude proposition_27).
close.
Qed.

End Euclid.


