Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthancongruence2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthancongruence.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_together : 
   forall A B C D F G P Q a b c, 
   TG A a B b C c -> Cong D F A a -> Cong F G B b -> BetS D F G -> Cong P Q C c ->
   Lt P Q D G /\ neq A a /\ neq B b /\ neq C c.
Proof.
intros A B C D F G P Q a b c H H0 H1 H2 H3.
let Tf:=fresh in
assert (Tf:exists R, (BetS A a R /\ Cong a R B b /\ Lt C c A R)) by (conclude_def TG );destruct Tf as [R];spliter.
assert (Cong A a A a) by (conclude cn_congruencereflexive).
assert (Cong F G a R) by (conclude lemma_congruencetransitive).
assert (Cong D G A R) by (conclude cn_sumofparts).
assert (Lt P Q A R) by (conclude lemma_lessthancongruence2).
assert (Lt P Q D G) by (conclude lemma_lessthancongruence).
let Tf:=fresh in
assert (Tf:exists S, (BetS A S R /\ Cong A S C c)) by (conclude_def Lt );destruct Tf as [S];spliter.
assert_diffs.
close.
Qed.

End Euclid.


