Require Export GeoCoq.Elements.OriginalProofs.proposition_02.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_extension : 
   forall A B P Q, 
   neq A B -> neq P Q ->
   exists X, BetS A B X /\ Cong B X P Q.
Proof.
intros A B P Q H H0.
assert (exists D, Cong B D P Q) as Hex. 
by cases on (eq B P \/ neq B P).
{
 assert (neq Q B) by (conclude cn_equalitysub).
 let Tf:=fresh in
 assert (Tf:exists D, Cong B D Q P) by (conclude proposition_02);destruct Tf as [D];spliter.
 assert (Cong B D P Q) by (Perm).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists D, Cong B D P Q) by (conclude proposition_02);destruct Tf as [D];spliter.
 exists D;auto.
 }
destruct Hex as [D];spliter.
(* cases *)

assert (neq B D) by (conclude axiom_nocollapse).
let Tf:=fresh in
assert (Tf:exists J, CI J B B D) by (conclude postulate_Euclid3);destruct Tf as [J];spliter.
assert (InCirc B J) by (conclude_def InCirc ).
let Tf:=fresh in
assert (Tf:exists C E, (Col A B C /\ BetS A B E /\ OnCirc C J /\ OnCirc E J /\ BetS C B E)) by (conclude postulate_line_circle);destruct Tf as [C[E]];spliter.
assert (Cong B E B D) by (conclude axiom_circle_center_radius).
assert (Cong B E P Q) by (conclude lemma_congruencetransitive).
close.
Unshelve.
exact A.
exact A.
Qed.

End Euclid.
