Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_crossimpliesopposite : 
   forall A B C D, 
   CR A B C D -> nCol A C D ->
   TS A C D B /\ TS A D C B /\ TS B C D A /\ TS B D C A.
Proof.
intros A B C D H H0.
let Tf:=fresh in
assert (Tf:exists M, (BetS A M B /\ BetS C M D)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (Col C M D) by (conclude_def Col ).
assert (TS A C D B) by (conclude_def TS ).
assert (TS A D C B) by (conclude_def TS ).
close.
Qed.

End Euclid.


