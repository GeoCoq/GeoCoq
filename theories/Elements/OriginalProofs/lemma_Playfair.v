Require Export GeoCoq.Elements.OriginalProofs.lemma_Playfairhelper2.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_Playfair : 
   forall A B C D E, 
   Par A B C D -> Par A B C E ->
   Col C D E.
Proof.
intros A B C D E H H0.
assert (~ ~ (CR A D B C \/ CR A C B D)).
 {
 intro.
 assert (Par A B D C) by (Perm).
 assert (CR A C D B) by (conclude lemma_crisscross).
 let Tf:=fresh in
 assert (Tf:exists p, (BetS A p C /\ BetS D p B)) by (conclude_def CR );destruct Tf as [p];spliter.
 assert (CR A C B D) by (conclude_def CR ).
 contradict.
 }
assert (Col C D E).
by cases on (CR A D B C \/ CR A C B D).
{
 assert (Col C D E) by (conclude lemma_Playfairhelper2).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists p, (BetS A p C /\ BetS B p D)) by (conclude_def CR );destruct Tf as [p];spliter.
 assert (CR B D A C) by (conclude_def CR ).
 assert (Col C D E) by (conclude lemma_Playfairhelper2).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


