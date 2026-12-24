Require Export GeoCoq.Elements.OriginalProofs.euclidean_tactics.

Section Euclid.

Context {Ax : euclidean_neutral}.

Lemma lemma_rectanglerotate : 
   forall A B C D, 
   RE A B C D ->
   RE B C D A.
Proof.
intros A B C D H.
assert ((Per D A B /\ Per A B C /\ Per B C D /\ Per C D A /\ CR A C B D)) by (conclude_def RE );split_hyps.
let Tf:=fresh in
assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (CR B D C A) by (conclude_def CR ).
assert (RE B C D A) by (conclude_def RE ).
close.
Qed.

End Euclid.


