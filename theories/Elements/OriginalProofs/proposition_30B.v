Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29.
Require Export GeoCoq.Elements.OriginalProofs.proposition_28A.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_30B : 
   forall A B C D E F G H K, 
   Par A B E F -> Par C D E F -> BetS G K H -> BetS A G B -> BetS E H F -> BetS C K D -> TS A G H F -> TS C K H F ->
   Par A B C D.
Proof.
intros A B C D E F G H K H0 H1 H2 H3 H4 H5 H6 H7.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists P, (BetS H G P /\ Cong G P G H)) by (conclude lemma_extension);destruct Tf as [P];spliter.
assert (CongA A G H G H F)
 by (apply (proposition_29 A B E F P G H);auto).
assert (BetS P K H) by (conclude lemma_3_5b).
assert (CongA C K H K H F) by (conclude (proposition_29 C D E F P  )).
assert (Out H K G) by (conclude lemma_ray4).
assert (Out H G K) by (conclude lemma_ray5).
assert (Out H F F) by (conclude lemma_ray4).
assert (CongA A G H K H F) by (conclude lemma_equalangleshelper).
assert (CongA C K H A G H) by (conclude lemma_equalanglestransitive).
assert (Out G H K) by (conclude lemma_ray4).
assert (Out G A A) by (conclude lemma_ray4).
assert (CongA H K C K G A) by (perm_apply lemma_equalangleshelper).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M F /\ Col G H M /\ nCol G H A)) by (conclude_def TS );destruct Tf as [M];spliter.
let Tf:=fresh in
assert (Tf:exists m, (BetS C m F /\ Col K H m /\ nCol K H C)) by (conclude_def TS );destruct Tf as [m];spliter.
assert (Col G K H) by (conclude_def Col ).
assert (Col K G M) by ColR.
assert (Col K G m) by ColR.
assert (Col G H G) by (conclude_def Col ).
assert (nCol K G A) by nColR.
assert (Col K H K) by (conclude_def Col ).
assert (nCol K G C) by nColR.
assert (OS A C K G) by (conclude_def OS ).
assert (Par D C B A) by (conclude proposition_28A).
close.
Qed.

End Euclid.


