Require Export GeoCoq.Elements.OriginalProofs.lemma_samenotopposite.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crisscross.
Require Export GeoCoq.Elements.OriginalProofs.proposition_33.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_33B : 
   forall A B C D, 
   Par A B C D -> Cong A B C D -> OS A C B D ->
   Par A C B D /\ Cong A C B D.
Proof.
intros A B C D H H0 H1.
assert (~ CR A C B D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude_def CR );destruct Tf as [M];spliter.
 assert (Col B M D) by (conclude_def Col ).
 assert (nCol B D A) by (forward_using lemma_parallelNC).
 assert (TS A B D C) by (conclude_def TS ).
 assert (~ TS A B D C) by (conclude lemma_samenotopposite).
 contradict.
 }
assert (CR A D C B) by (conclude lemma_crisscross).
let Tf:=fresh in
assert (Tf:exists m, (BetS A m D /\ BetS C m B)) by (conclude_def CR );destruct Tf as [m];spliter.
assert ((Par A C B D /\ Cong A C B D)) by (conclude proposition_33);split_hyps.
close.
Qed.

End Euclid.


