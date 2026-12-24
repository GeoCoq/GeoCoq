Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_samenotopposite : 
   forall A B C D, 
   OS A B C D ->
   ~ TS A C D B.
Proof.
intros A B C D H.
assert (~ TS A C D B).
 {
 intro.
 assert (TS B C D B) by (conclude lemma_planeseparation).
 let Tf:=fresh in
 assert (Tf:exists M, BetS B M B) by (conclude_def TS );destruct Tf as [M];spliter.
 assert (~ BetS B M B) by (conclude axiom_betweennessidentity).
 contradict.
 }
close.
Qed.

End Euclid.


