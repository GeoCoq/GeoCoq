Require Export GeoCoq.Elements.OriginalProofs.lemma_rightangleNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.lemma_supplements.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglestransitive.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_8_2 : 
   forall A B C, 
   Per A B C ->
   Per C B A.
Proof.
intros A B C H.
let Tf:=fresh in
assert (Tf:exists D, (BetS A B D /\ Cong A B D B /\ Cong A C D C /\ neq B C)) by (conclude_def Per );destruct Tf as [D];spliter.
let Tf:=fresh in
assert (Tf:exists E, (BetS C B E /\ Cong B E B C)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert_diffs.
assert (Out B C C) by (conclude lemma_ray4).
assert (nCol A B C) by (conclude lemma_rightangleNC).
assert (Supp A B C C D) by (conclude_def Supp ).
assert (Out B A A) by (conclude lemma_ray4).
assert (Supp C B A A E) by (conclude_def Supp ).
assert (CongA A B C C B A) by (conclude lemma_ABCequalsCBA).
assert (CongA C B D A B E) by (conclude lemma_supplements).
assert (~ Col E B A).
 {
 intro.
 assert (Col C B E) by (conclude_def Col ).
 assert (Col B A C) by (conclude lemma_collinear4).
 contradict.
 }
assert (~ Col A B E).
 {
 intro.
 contradict.
 }
assert (CongA A B E E B A) by (conclude lemma_ABCequalsCBA).
assert (CongA C B D E B A) by (conclude lemma_equalanglestransitive).
assert ((Cong C D E A /\ CongA B C D B E A /\ CongA B D C B A E)) by (conclude proposition_04);split_hyps.
assert (Cong A C E A) by (conclude lemma_congruencetransitive).
assert (Per C B A) by (conclude_def Per ).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_8_2 : perm.
