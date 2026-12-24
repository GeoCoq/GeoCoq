Require Export GeoCoq.Elements.OriginalProofs.lemma_lessthancongruence.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_03 : 
   forall A B C D E F, 
   Lt C D A B -> Cong E F A B ->
   exists X, BetS E X F /\ Cong E X C D.
Proof.
intros A B C D E F H H0.
assert (Lt C D E F) by (conclude lemma_lessthancongruence).
let Tf:=fresh in
assert (Tf:exists G, (BetS E G F /\ Cong E G C D)) by (conclude_def Lt );destruct Tf as [G];spliter.
close.
Qed.

End Euclid.


