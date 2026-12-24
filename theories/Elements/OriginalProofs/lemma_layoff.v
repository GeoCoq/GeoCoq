Require Export GeoCoq.Elements.OriginalProofs.lemma_extension.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_layoff : 
   forall A B C D, 
   neq A B -> neq C D ->
   exists X, Out A B X /\ Cong A X C D.
Proof.
intros A B C D H H0.
assert (~ eq B A).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS B A E /\ Cong A E C D)) by (conclude lemma_extension);destruct Tf as [E];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists P, (BetS E A P /\ Cong A P C D)) by (conclude lemma_extension);destruct Tf as [P];spliter.
assert (Out A B P) by (conclude_def Out ).
close.
Qed.

End Euclid.


