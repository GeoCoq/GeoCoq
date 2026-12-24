Require Export GeoCoq.Elements.OriginalProofs.lemma_8_2.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_rectanglereverse : 
   forall A B C D, 
   RE A B C D ->
   RE D C B A.
Proof.
intros A B C D H.
assert ((Per D A B /\ Per A B C /\ Per B C D /\ Per C D A /\ CR A C B D)) by (conclude_def RE );split_hyps.
let Tf:=fresh in
assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (CR D B C A) by (conclude_def CR ).
assert (RE D C B A) by (conclude_def RE ).
close.
Qed.

End Euclid.


