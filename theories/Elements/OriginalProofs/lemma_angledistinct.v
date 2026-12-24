Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglessymmetric.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_angledistinct : 
   forall A B C a b c, 
   CongA A B C a b c ->
   neq A B /\ neq B C /\ neq A C /\ neq a b /\ neq b c /\ neq a c.
Proof.
intros A B C a b c H.
assert (nCol A B C) by (conclude_def CongA ).
assert (~ eq A B).
 {
 intro.
 contradict.
 }
assert (~ eq B C).
 {
 intro.
 contradict.
 }
assert (~ eq A C).
 {
 intro.
 contradict.
 }
assert (nCol a b c) by (conclude_def CongA ).
assert (~ eq a b).
 {
 intro.
 contradict.
 }
assert (~ eq b c).
 {
 intro.
 contradict.
 }
assert (~ eq a c).
 {
 intro.
 contradict.
 }
close.
Qed.

End Euclid.


