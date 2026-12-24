Require Export GeoCoq.Elements.OriginalProofs.lemma_extension.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_ray4 : 
   forall A B E, 
   (BetS A E B \/ eq E B \/ BetS A B E) -> neq A B ->
   Out A B E.
Proof.
intros A B E H H0.
assert (~ eq B A).
 {
 intro.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists J, (BetS B A J /\ Cong A J A B)) by (conclude lemma_extension);destruct Tf as [J];spliter.
assert (Out A B E).
by cases on (BetS A E B \/ eq E B \/ BetS A B E).
{
 assert (BetS J A E) by (conclude axiom_innertransitivity).
 assert (Out A B E) by (conclude_def Out ).
 close.
 }
{
 assert (BetS J A E) by (conclude cn_equalitysub).
 assert (Out A B E) by (conclude_def Out ).
 close.
 }
{
 assert (BetS J A E) by (conclude lemma_3_7b).
 assert (Out A B E) by (conclude_def Out ).
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


