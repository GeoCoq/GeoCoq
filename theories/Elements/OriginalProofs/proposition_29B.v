Require Export GeoCoq.Elements.OriginalProofs.proposition_29.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma proposition_29B : 
   forall A D G H, 
   Par A G H D -> TS A G H D ->
   CongA A G H G H D.
Proof.
intros A D G H H0 H1.
let Tf:=fresh in
assert (Tf:exists a d g h m, (neq A G /\ neq H D /\ Col A G a /\ Col A G g /\ neq a g /\ Col H D h /\ Col H D d /\ neq h d /\ ~ Meet A G H D /\ BetS a m d /\ BetS h m g)) by (conclude_def Par );destruct Tf as [a[d[g[h[m]]]]];spliter.
assert (~ eq H G).
 {
 intro.
 assert (Col H D H) by (conclude_def Col ).
 assert (Col A G G) by (conclude_def Col ).
 assert (Col A G H) by (conclude cn_equalitysub).
 assert (Meet A G H D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists B, (BetS A G B /\ Cong G B A G)) by (conclude lemma_extension);destruct Tf as [B];spliter.
let Tf:=fresh in
assert (Tf:exists C, (BetS D H C /\ Cong H C D H)) by (conclude lemma_extension);destruct Tf as [C];spliter.
let Tf:=fresh in
assert (Tf:exists E, (BetS H G E /\ Cong G E H G)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (neq C D) by (forward_using lemma_betweennotequal).
assert (Col A G B) by (conclude_def Col ).
assert (Col A B a) by ColR.
assert (Col A B g) by ColR.
assert (Col D H C) by (conclude_def Col ).
assert (Col C D h) by ColR.
assert (Col C D d) by ColR.
assert (~ Meet A B C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists M, (neq A B /\ neq C D /\ Col A B M /\ Col C D M)) by (conclude_def Meet );destruct Tf as [M];spliter.
 assert (Col A G M) by ColR.
 assert (Col H D M) by ColR.
 assert (Meet A G H D) by (conclude_def Meet ).
 contradict.
 }
assert_diffs.
assert_diffs.
assert (Par A B C D) by (conclude_def Par ).
assert ((CongA A G H G H D /\ CongA E G B G H D /\ RT B G H G H D)) by (conclude proposition_29);split_hyps.
close.
Qed.

End Euclid.


