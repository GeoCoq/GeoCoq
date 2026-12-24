Require Export GeoCoq.Elements.OriginalProofs.proposition_34.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equaltorightisright.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29C.
Require Export GeoCoq.Elements.OriginalProofs.lemma_supplementofright.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_PGrectangle : 
   forall A B C D, 
   PG A C D B -> Per B A C ->
   RE A C D B.
Proof.
intros A B C D H H0.
assert ((Cong A B C D /\ Cong A C B D /\ CongA C A B B D C /\ CongA A B D D C A /\ Cong_3 C A B B D C)) by (conclude proposition_34);split_hyps.
assert (Par A C D B) by (conclude_def PG ).
assert (nCol A C B) by (forward_using lemma_parallelNC).
assert (CongA B A C C A B) by (perm_apply lemma_ABCequalsCBA).
assert (CongA B D C B A C) by (perm_apply lemma_equalanglestransitive).
assert (Per C D B) by (perm_apply lemma_equaltorightisright).
assert (Par A B C D) by (conclude_def PG ).
assert (TP A B C D) by (conclude lemma_paralleldef2B).
assert (OS C D A B) by (conclude_def TP ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS B A E /\ Cong A E A B)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (RT C A B A B D) by (conclude proposition_29C).
let Tf:=fresh in
assert (Tf:exists p q r s t, (Supp p q r s t /\ CongA C A B p q r /\ CongA A B D s q t)) by (conclude_def RT );destruct Tf as [p[q[r[s[t]]]]];spliter.
assert (Per p q r) by (conclude lemma_equaltorightisright).
assert (Per s q t) by (conclude lemma_supplementofright).
assert (Per D B A) by (perm_apply lemma_equaltorightisright).
assert (Per A C D) by (perm_apply lemma_equaltorightisright).
let Tf:=fresh in
assert (Tf:exists M, (BetS A M D /\ BetS C M B)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
assert (CR A D C B) by (conclude_def CR ).
assert (RE A C D B) by (conclude_def RE ).
close.
Qed.

End Euclid.


