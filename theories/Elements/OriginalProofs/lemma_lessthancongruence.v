Require Export GeoCoq.Elements.OriginalProofs.lemma_extension.
Require Export GeoCoq.Elements.OriginalProofs.lemma_betweennesspreserved. 
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_lessthancongruence : 
   forall A B C D E F, 
   Lt A B C D -> Cong C D E F ->
   Lt A B E F.
Proof.
intros A B C D E F H H0.
let Tf:=fresh in
assert (Tf:exists G, (BetS C G D /\ Cong C G A B)) by (conclude_def Lt );destruct Tf as [G];spliter.
assert (~ eq F E).
 {
 intro.
 assert_diffs.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists P, (BetS F E P /\ Cong E P F E)) by (conclude lemma_extension);destruct Tf as [P];spliter.
rename_H H;let Tf:=fresh in
assert_diffs.
assert (Tf:exists H, (BetS P E H /\ Cong E H A B)) by (conclude lemma_extension);destruct Tf as [H];spliter.
assert (~ eq D C).
 {
 intro.
 assert (BetS C G C) by (conclude cn_equalitysub).
 assert (~ BetS C G C) by (conclude axiom_betweennessidentity).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists Q, (BetS D C Q /\ Cong C Q E P)) by (conclude lemma_extension);destruct Tf as [Q];spliter.
assert (Cong Q C C Q) by (conclude cn_equalityreverse).
assert (Cong Q C E P) by (conclude lemma_congruencetransitive).
assert (Cong E P P E) by (conclude cn_equalityreverse).
assert (Cong Q C P E) by (conclude lemma_congruencetransitive).
assert (Cong Q D P F) by (conclude cn_sumofparts).
assert (Cong C G E H) by (conclude lemma_congruencetransitive).
assert (BetS Q C G) by (conclude axiom_innertransitivity).
assert (Cong D G F H) by (conclude axiom_5_line).
assert (BetS E H F) by (conclude lemma_betweennesspreserved).
assert (Lt A B E F) by (conclude_def Lt ).
close.
Qed.

End Euclid.


