Require Export GeoCoq.Elements.OriginalProofs.lemma_extension.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.
Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.
Lemma lemma_interior5 : 
   forall A B C D a b c d, 
   BetS A B C -> BetS a b c -> Cong A B a b -> Cong B C b c -> Cong A D a d -> Cong C D c d ->
   Cong B D b d.
Proof.
intros A B C D a b c d H H0 H1 H2 H3 H4.
assert (~ eq C A).
 {
 intro.
 assert_diffs.
 contradict.
 }
let Tf:=fresh in
assert_diffs.
assert (Tf:exists M, (BetS C A M /\ Cong A M B C)) by (conclude lemma_extension);destruct Tf as [M];spliter.
assert (Cong A M M A) by (conclude cn_equalityreverse).
assert (Cong M A B C) by (conclude lemma_congruencetransitive).
assert (~ eq c a).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists m, (BetS c a m /\ Cong a m b c)) by (conclude lemma_extension);destruct Tf as [m];spliter.
assert (Cong m a a m) by (conclude cn_equalityreverse).
assert (Cong m a b c) by (conclude lemma_congruencetransitive).
assert (Cong B C m a) by (conclude lemma_congruencetransitive).
assert (Cong M A m a) by (conclude lemma_congruencetransitive).
assert (Cong A C a c) by (conclude cn_sumofparts).
assert (BetS B A M) by (conclude lemma_3_6a).
assert (BetS b a m) by (conclude lemma_3_6a).
assert (Cong D M d m) by (conclude axiom_5_line).
assert (Cong D B d b) by (conclude axiom_5_line).
close.
Qed.

End Euclid.

