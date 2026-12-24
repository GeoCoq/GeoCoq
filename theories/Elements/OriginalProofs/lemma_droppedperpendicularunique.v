Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearright.
Require Export GeoCoq.Elements.OriginalProofs.lemma_rightreverse.
Require Export GeoCoq.Elements.OriginalProofs.lemma_altitudebisectsbase.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_droppedperpendicularunique : 
   forall A J M P, 
   Per A M P -> Per A J P -> Col A M J ->
   eq M J.
Proof.
intros A J M P H H0 H1.
assert (~ neq M J).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists E, (BetS M J E /\ Cong J E M J)) by (conclude lemma_extension);destruct Tf as [E];spliter.
 let Tf:=fresh in
 assert_diffs.
 assert (Tf:exists F, (BetS J M F /\ Cong M F M E)) by (conclude lemma_extension);destruct Tf as [F];spliter.
 assert (BetS E J F) by (conclude lemma_3_7b).
 assert (BetS E M F) by (conclude lemma_3_7a).
 assert (Col A J F) by ColR.
 assert_diffs.
 assert (Per F J P) by (conclude lemma_collinearright).
 assert (Col A M F) by ColR.
 assert (Per F M P) by (conclude lemma_collinearright).
 assert (Per F M P) by (conclude lemma_collinearright).
 assert (Cong F P E P) by (conclude lemma_rightreverse).
 assert (Midpoint F J E) by (conclude lemma_altitudebisectsbase).
 assert (Midpoint F M E) by (conclude_def Midpoint ).
 assert (eq J M) by (conclude lemma_midpointunique).
 contradict.
 }
close.
Qed.

End Euclid.


