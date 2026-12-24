Require Export GeoCoq.Elements.OriginalProofs.lemma_angledistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_layoff.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalangleshelper.
Require Export GeoCoq.Elements.OriginalProofs.proposition_04.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_equalanglestransitive : 
   forall A B C D E F P Q R, 
   CongA A B C D E F -> CongA D E F P Q R ->
   CongA A B C P Q R.
Proof.
intros A B C D E F P Q R H H0.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists U, (Out E D U /\ Cong E U B A)) by (conclude lemma_layoff);destruct Tf as [U];spliter.
let Tf:=fresh in
assert (Tf:exists V, (Out E F V /\ Cong E V B C)) by (conclude lemma_layoff);destruct Tf as [V];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists u, (Out Q P u /\ Cong Q u E U)) by (conclude lemma_layoff);destruct Tf as [u];spliter.
let Tf:=fresh in
assert (Tf:exists v, (Out Q R v /\ Cong Q v E V)) by (conclude lemma_layoff);destruct Tf as [v];spliter.
assert (nCol A B C) by (conclude_def CongA ).
assert (CongA A B C U E V) by (conclude lemma_equalangleshelper).
assert ((Cong A C U V /\ CongA B A C E U V /\ CongA B C A E V U)) by (conclude proposition_04);split_hyps.
assert (CongA D E F u Q v) by (conclude lemma_equalangleshelper).
assert (CongA u Q v U E V) by (conclude lemma_equalangleshelper).
assert ((Cong U V u v /\ CongA E U V Q u v /\ CongA E V U Q v u)) by (conclude proposition_04);split_hyps.
assert (Cong A C u v) by (conclude lemma_congruencetransitive).
assert (Cong B A Q u) by (conclude lemma_congruencetransitive).
assert (Cong B C Q v) by (conclude lemma_congruencetransitive).
assert (Out B A A) by (conclude lemma_ray4).
assert (Out B C C) by (conclude lemma_ray4).
assert (CongA A B C P Q R) by (conclude_def CongA ).
close.
Qed.

End Euclid.


