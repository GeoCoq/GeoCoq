Require Export GeoCoq.Elements.OriginalProofs.proposition_37_bis.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_41_bis :
   forall A B C D E,
   PG A B C D -> Col A D E ->
   ET A B C E B C.
Proof.
intros A B C D E H H0.
assert (Par A B C D) by (conclude_def PG ).
assert (nCol A B C) by (forward_using lemma_parallelNC).
assert (Triangle A B C) by (conclude_def Triangle ).
assert (ET A B C E B C).
by cases on (eq A E \/ neq A E).
{
 assert (ET A B C A B C) by (conclude lemma_ETreflexive).
 assert (ET A B C E B C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Par A D B C) by (conclude_def PG ).
 assert (Par B C E A) by (conclude lemma_collinearparallel).
 assert (ET A B C E B C) by (conclude proposition_37_bis).
 close.
 }
close.
Qed.

End Euclid.