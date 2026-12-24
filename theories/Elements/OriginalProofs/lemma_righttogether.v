Require Export GeoCoq.Elements.OriginalProofs.lemma_Euclid4.
Require Export GeoCoq.Elements.OriginalProofs.proposition_14.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_righttogether : 
   forall A B C G, 
   Per G A B -> Per B A C -> TS G B A C ->
   RT G A B B A C /\ BetS G A C.
Proof.
intros A B C G H H0 H1.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists D, (BetS G A D /\ Cong A D G A)) by (conclude lemma_extension);destruct Tf as [D];spliter.
assert (Out A B B) by (conclude lemma_ray4).
assert (Supp G A B B D) by (conclude_def Supp ).
assert (nCol B A G) by (conclude_def TS ).
assert (CongA G A B G A B) by (conclude lemma_equalanglesreflexive).
assert (Col G A D) by (conclude_def Col ).
assert_diffs.
assert (Per D A B) by (conclude lemma_collinearright).
assert (CongA B A C B A D) by (conclude lemma_Euclid4).
assert (RT G A B B A C) by (conclude_def RT ).
assert (BetS G A C) by (conclude proposition_14).
close.
Qed.

End Euclid.


