Require Export GeoCoq.Elements.OriginalProofs.proposition_42B_bis.
Require Export GeoCoq.Elements.OriginalProofs.proposition_44A_bis.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_44_bis :
   forall A B D J N R a b c,
   Triangle a b c -> nCol J D N -> nCol A B R ->
   exists X Y Z, PG A B X Y /\ CongA A B X J D N /\ EF a b Z c A B X Y /\ Midpoint b Z c /\ TS X A B R.
Proof.
intros A B D J N R a b c H H0 H1.
assert (nCol a b c) by (conclude_def Triangle ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists m, (BetS b m c /\ Cong m b m c)) by (conclude proposition_10);destruct Tf as [m];spliter.
assert (Midpoint b m c) by (conclude_def Midpoint ).
let Tf:=fresh in
assert_diffs.
assert (Tf:exists E, (BetS A B E /\ Cong B E m c)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Col A B E) by (conclude_def Col ).
assert (Col B A B) by (conclude_def Col ).
assert (nCol B E R) by nColR.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists g e, (Out B E e /\ CongA g B e J D N /\ OS g R B E)) by (conclude proposition_23C);destruct Tf as [g[e]];spliter.
let Tf:=fresh in
assert (Tf:exists P, (BetS B A P /\ Cong A P B A)) by (conclude lemma_extension);destruct Tf as [P];spliter.
let Tf:=fresh in
assert (Tf:exists Q, (BetS E B Q /\ Cong B Q b m)) by (conclude lemma_extension);destruct Tf as [Q];spliter.
assert (Cong B Q m c) by (conclude lemma_congruencetransitive).
assert (Cong Q B B E) by (perm_apply lemma_congruencetransitive).
assert (Midpoint Q B E) by (conclude_def Midpoint ).
assert (Col A B E) by (conclude_def Col ).
assert (nCol R B E) by nColR.
let Tf:=fresh in
assert (Tf:exists G F, (PG G B E F /\ EF a b m c G B E F /\ CongA E B G J D N /\ OS R G B E)) by (conclude proposition_42B_bis);destruct Tf as [G[F]];spliter.
let Tf:=fresh in
assert (Tf:exists M L, (PG A B M L /\ CongA A B M J D N /\ EF B E F G L M B A /\ BetS G B M)) by (conclude proposition_44A_bis);destruct Tf as [M[L]];spliter.
assert (Col A B B) by (conclude_def Col ).
assert (Par G B E F) by (conclude_def PG ).
assert (nCol E B G) by (forward_using lemma_parallelNC).
assert (Col E B B) by (conclude_def Col ).
assert (nCol A B G) by nColR.
assert (TS G A B M) by (conclude_def TS ).
assert (EF a b m c B E F G) by (forward_using axiom_EFpermutation).
assert (EF a b m c L M B A) by (conclude axiom_EFtransitive).
assert (EF a b m c A B M L) by (forward_using axiom_EFpermutation).
assert (OS R G A B) by (perm_apply lemma_samesidecollinear).
assert (TS M A B R) by (perm_apply lemma_planeseparation).
close.
Qed.

End Euclid.