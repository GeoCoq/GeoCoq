Require Export GeoCoq.Elements.OriginalProofs.lemma_crisscross.
Require Export GeoCoq.Elements.OriginalProofs.lemma_Playfairhelper.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_Playfairhelper2 : 
   forall A B C D E, 
   Par A B C D -> Par A B C E -> CR A D B C ->
   Col C D E.
Proof.
intros A B C D E H H0 H1.
assert (~ ~ (CR A E B C \/ CR A C E B)).
 {
 intro.
 assert (Par A B E C) by (Perm).
 assert (CR A C E B) by (conclude lemma_crisscross).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS A M D /\ BetS B M C)) by (conclude_def CR );destruct Tf as [M];spliter.
assert (Col C D E).
by cases on (CR A E B C \/ CR A C E B).
{
 assert (Col C D E) by (conclude lemma_Playfairhelper).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists m, (BetS A m C /\ BetS E m B)) by (conclude_def CR );destruct Tf as [m];spliter.
 let Tf:=fresh in
 assert_diffs.
 assert (Tf:exists e, (BetS E C e /\ Cong C e E C)) by (conclude lemma_extension);destruct Tf as [e];spliter.
 assert (Col E C e) by (conclude_def Col ).
 assert_diffs.
 assert (Par A B C e) by (perm_apply lemma_collinearparallel).
 assert (nCol A C D) by (forward_using lemma_parallelNC).
 assert (nCol B C A) by (forward_using lemma_parallelNC).
 rename_H H;let Tf:=fresh in
 assert (Tf:exists H, (BetS B H m /\ BetS A H M)) by (conclude postulate_Pasch_inner);destruct Tf as [H];spliter.
 assert (Col E C e) by (conclude_def Col ).
 assert (nCol C E A) by (forward_using lemma_parallelNC).
 assert (Col C E E) by (conclude_def Col ).
 assert (nCol E e A) by (conclude lemma_NChelper).
 let Tf:=fresh in
 assert (Tf:exists F, (BetS A F e /\ BetS E m F)) by (conclude postulate_Pasch_outer);destruct Tf as [F];spliter.
 assert (Col E m F) by (conclude_def Col ).
 assert (Col E m B) by (conclude_def Col ).
 assert (Col E B F) by (perm_apply lemma_collinear4).
 assert (Col e E E) by (conclude_def Col ).
 assert (Col B B A) by ColR.
 assert (Par A B e E) by (conclude lemma_collinearparallel).
 assert (~ Meet e E B A) by (conclude_def Par ).
 assert (BetS E F B) by (conclude lemma_collinearbetween).
 assert (nCol E C B) by (forward_using lemma_parallelNC).
 assert (Col E C e) by (conclude_def Col ).
 assert (Col E C E) by (conclude_def Col ).
 assert (nCol E e B) by (conclude lemma_NChelper).
 let Tf:=fresh in
 assert (Tf:exists K, (BetS B K C /\ BetS e K F)) by (conclude postulate_Pasch_inner);destruct Tf as [K];spliter.
 assert (BetS e K A) by (conclude lemma_3_6b).
 assert (CR A e B C) by (conclude_def CR ).
 assert (Col C D e) by (conclude lemma_Playfairhelper).
 assert (Col C D E) by (conclude lemma_collinear4).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


