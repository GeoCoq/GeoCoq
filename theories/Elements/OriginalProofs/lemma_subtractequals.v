Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthantransitive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_trichotomy2.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_subtractequals : 
   forall A B C D E, 
   BetS A B C -> BetS A D E -> Cong B C D E -> BetS A C E ->
   BetS A B D.
Proof.
intros A B C D E H H0 H1 H2.
assert (~ BetS A D B).
 {
 intro.
 assert (BetS A D C) by (conclude lemma_3_6b).
 assert (BetS A D C) by (conclude lemma_3_6b).
 assert (BetS B C E) by (conclude lemma_3_6a).
 assert (Cong B C B C) by (conclude cn_congruencereflexive).
 assert (Lt B C B E) by (conclude_def Lt ).
 assert (Cong B E E B) by (conclude cn_equalityreverse).
 assert (Lt B C E B) by (conclude lemma_lessthancongruence).
 assert (BetS D C E) by (conclude lemma_3_6a).
 assert (BetS D B C) by (conclude lemma_3_6a).
 assert (BetS D B E) by (conclude lemma_3_6b).
 assert (Cong E B E B) by (conclude cn_congruencereflexive).
 assert (Lt E B E D) by (conclude_def Lt ).
 assert (Cong E D D E) by (conclude cn_equalityreverse).
 assert (Lt E B D E) by (conclude lemma_lessthancongruence).
 assert (Lt B C D E) by (conclude lemma_lessthantransitive).
 assert (Lt B C B C) by (conclude lemma_lessthancongruence).
 assert (~ Lt B C B C) by (conclude lemma_trichotomy2).
 contradict.
 }
assert (~ ~ BetS A B D).
 {
 intro.
 assert (BetS A B E) by (conclude lemma_3_6b).
 assert (eq B D) by (conclude axiom_connectivity).
 assert (Cong A B A B) by (conclude cn_congruencereflexive).
 assert (Cong A B A D) by (conclude cn_equalitysub).
 assert (Cong A C A E) by (conclude cn_sumofparts).
 assert (BetS A B E) by (conclude cn_equalitysub).
 assert_diffs.
 assert (Out A B E) by (conclude lemma_ray4).
 assert (Out A B C) by (conclude lemma_ray4).
 assert (eq C E) by (conclude lemma_layoffunique).
 contradict.
 }
close.
Qed.

End Euclid.


