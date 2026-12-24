Require Export GeoCoq.Elements.OriginalProofs.lemma_NCdistinct.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_samesidecollinear : 
   forall A B C P Q, 
   OS P Q A B -> Col A B C -> neq A C ->
   OS P Q A C.
Proof.
intros A B C P Q H H0 H1.
let Tf:=fresh in
assert (Tf:exists p q r, (Col A B p /\ Col A B q /\ BetS P p r /\ BetS Q q r /\ nCol A B P /\ nCol A B Q)) by (conclude_def OS );destruct Tf as [p[q[r]]];spliter.
assert (nCol A C P) by nColR.
assert (nCol A C Q) by nColR.
assert (Col A C p) by ColR.
assert (Col A C q) by ColR.
assert (OS P Q A C) by (conclude_def OS ).
close.
Qed.

End Euclid.


