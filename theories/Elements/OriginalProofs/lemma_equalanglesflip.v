Require Export GeoCoq.Elements.OriginalProofs.lemma_ABCequalsCBA.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglestransitive.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_equalanglesflip : 
   forall A B C D E F, 
   CongA A B C D E F ->
   CongA C B A F E D.
Proof.
intros A B C D E F H.
assert (nCol D E F) by (conclude lemma_equalanglesNC).
assert (nCol A B C) by (conclude lemma_equalanglesNC).
assert (~ Col C B A).
 {
 intro.
 contradict.
 }
assert (CongA C B A A B C) by (conclude lemma_ABCequalsCBA).
assert (CongA C B A D E F) by (conclude lemma_equalanglestransitive).
assert (CongA D E F F E D) by (conclude lemma_ABCequalsCBA).
assert (CongA C B A F E D) by (conclude lemma_equalanglestransitive).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_equalanglesflip : perm.
