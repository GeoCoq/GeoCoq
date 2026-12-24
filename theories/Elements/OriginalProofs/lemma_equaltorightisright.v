Require Export GeoCoq.Elements.OriginalProofs.lemma_8_3.
Require Export GeoCoq.Elements.OriginalProofs.lemma_8_2.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_equaltorightisright : 
   forall A B C a b c, 
   Per A B C -> CongA a b c A B C ->
   Per a b c.
Proof.
intros A B C a b c H H0.
let Tf:=fresh in
assert (Tf:exists E F e f, (Out B A E /\ Out B C F /\ Out b a e /\ Out b c f /\ Cong B E b e /\ Cong B F b f /\ Cong E F e f /\ nCol A B C)) by (conclude_def CongA );destruct Tf as [E[F[e[f]]]];spliter.
assert (Per A B F) by (conclude lemma_8_3).
assert (Per F B E) by (conclude lemma_8_3).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists W, (BetS E B W /\ Cong E B W B /\ Cong E F W F /\ neq B F)) by (conclude_def Per );destruct Tf as [W];spliter.
let Tf:=fresh in
assert (Tf:exists w, (BetS e b w /\ Cong b w e b)) by (conclude lemma_extension);destruct Tf as [w];spliter.
assert (Cong b w E B) by (conclude lemma_congruencetransitive).
assert (Cong b w B W) by (conclude lemma_congruencetransitive).
assert (Cong e w E W) by (conclude cn_sumofparts).
assert (Cong f w F W) by (conclude (axiom_5_line e b w f E B W F)).
assert (Cong e b B W) by (conclude lemma_congruencetransitive).
assert (Cong e b w b) by (perm_apply lemma_congruencetransitive).
assert (Cong e f W F) by (conclude lemma_congruencetransitive).
assert (Cong e f w f) by (conclude lemma_congruencetransitive).
assert (Per e b f) by (conclude_def Per ).
assert (Out b f c) by (conclude lemma_ray5).
assert (Per e b c) by (conclude lemma_8_3).
assert (Out b e a) by (conclude lemma_ray5).
assert (Per c b a) by (conclude lemma_8_3).
close.
Qed.

End Euclid.


