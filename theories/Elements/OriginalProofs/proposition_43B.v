Require Export GeoCoq.Axioms.euclidean_area_axioms.
Require Export GeoCoq.Elements.euclid_to_area.
Require Export GeoCoq.Elements.OriginalProofs.lemma_paralleldef2B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesideflip.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29C.
Require Export GeoCoq.Elements.OriginalProofs.lemma_supplements2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidecollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidetransitive.
Require Export GeoCoq.Elements.OriginalProofs.proposition_28D.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_43B :
   forall A B C D E F G H K,
   PG A B C D -> BetS A H D -> BetS A E B -> BetS D F C -> BetS B G C -> PG E A H K -> PG G K F C ->
   PG E K G B.
Proof.
intros A B C D E F G H K H0 H1 H2 H3 H4 H5 H6.
assert (Par A D B C) by (conclude_def PG ).
assert (Par A B C D) by (conclude_def PG ).
assert (Par E A H K) by (conclude_def PG ).
assert (Par E K A H) by (conclude_def PG ).
assert (Par G K F C) by (conclude_def PG ).
assert (Par G C K F) by (conclude_def PG ).
assert (TP A B C D) by (conclude lemma_paralleldef2B).
assert (TP E A H K) by (conclude lemma_paralleldef2B).
assert (TP G C K F) by (conclude lemma_paralleldef2B).
assert (TP B C A D) by (conclude lemma_paralleldef2B).
assert (OS A D B C) by (conclude_def TP ).
assert (OS C D A B) by (conclude_def TP ).
assert (OS H K E A) by (conclude_def TP ).
assert (OS K F G C) by (conclude_def TP ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists e, (BetS B A e /\ Cong A e B A)) by (conclude lemma_extension);destruct Tf as [e];spliter.
assert (RT D A B A B C) by (conclude proposition_29C).
assert (BetS E A e) by (conclude lemma_3_6a).
assert (RT H A E A E K) by (conclude proposition_29C).
assert (Out A E B) by (conclude lemma_ray4).
assert (Out A H D) by (conclude lemma_ray4).
assert (nCol E A H) by (forward_using lemma_parallelNC).
assert (CongA E A H E A H) by (conclude lemma_equalanglesreflexive).
assert (CongA H A E D A B) by (perm_apply lemma_equalangleshelper).
assert (CongA A E K A B C)  by (apply (lemma_supplements2 H A E A B C D A B A E K);eauto).
assert (Col A E B) by (conclude_def Col ).
assert (OS C D B E) by (conclude lemma_samesidecollinear).
assert (Out A H D) by (conclude lemma_ray4).
assert (Out A D H) by (conclude lemma_ray5).
assert (OS C H B E) by (conclude lemma_sameside2).
assert (OS H K E B) by (conclude lemma_samesidecollinear).
assert (OS K C B E) by (perm_apply lemma_samesidetransitive).
assert (Out B G C) by (conclude lemma_ray4).
assert (Out B C G) by (conclude lemma_ray5).
assert (Col B B E) by ColR.
assert (OS K G B E) by (conclude lemma_sameside2).
assert (Out B E A) by (conclude lemma_ray4).
assert (Out B A E) by (conclude lemma_ray5).
assert (CongA A E K E B G) by (conclude lemma_equalangleshelper).
assert (Par E K B G) by (conclude proposition_28D).
let Tf:=fresh in
assert (Tf:exists c, (BetS B C c /\ Cong C c B C)) by (conclude lemma_extension);destruct Tf as [c];spliter.
assert (RT D C B C B A) by (conclude proposition_29C).
assert (BetS c C G) by (conclude axiom_innertransitivity).
assert (RT F C G C G K) by (conclude proposition_29C).
assert (nCol D B C) by (forward_using lemma_parallelNC).
assert (CongA D C B D C B) by (conclude lemma_equalanglesreflexive).
assert (Out C F D) by (conclude lemma_ray4).
assert (Out C D F) by (conclude lemma_ray5).
assert (Out C G B) by (conclude lemma_ray4).
assert (Out C B G) by (conclude lemma_ray5).
assert (CongA D C B F C G) by (conclude lemma_equalangleshelper).
assert (CongA C B A C G K) by (conclude (lemma_supplements2 D C B C G K F C G C B A)).
assert (Out B A A) by (conclude lemma_ray4).
assert (Out B G C) by (conclude lemma_ray4).
assert (Out B C G) by (conclude lemma_ray5).
assert (CongA C G K G B A) by (conclude lemma_equalangleshelper).
assert (Col B G C) by (conclude_def Col ).
assert (Out C F D) by (conclude lemma_ray4).
assert (Out C D F) by (conclude lemma_ray5).
assert (Col B C C) by (conclude_def Col ).
assert (OS A F B C) by (conclude lemma_sameside2).
assert (TP G C K F) by (conclude lemma_paralleldef2B).
assert (OS K F G C) by (conclude_def TP ).
assert (OS K F C B) by (conclude lemma_samesidecollinear).
assert (OS K A B C) by (perm_apply lemma_samesidetransitive).
assert (OS K A B G) by (conclude lemma_samesidecollinear).
assert (Par G K B A) by (conclude proposition_28D).
assert (Par E B G K) by (perm_apply lemma_collinearparallel).
assert (PG E K G B) by (conclude_def PG ).
close.
Qed.

End Euclid.