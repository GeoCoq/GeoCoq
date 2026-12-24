Require Export GeoCoq.Axioms.euclidean_area_axioms.
Require Export GeoCoq.Elements.euclid_to_area.
Require Export GeoCoq.Elements.OriginalProofs.lemma_squareparallelogram.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesideflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_erectedperpendicularunique.
Require Export GeoCoq.Elements.OriginalProofs.lemma_twoperpsparallel.
Require Export GeoCoq.Elements.OriginalProofs.proposition_29C.
Require Export GeoCoq.Elements.OriginalProofs.lemma_altitudeofrighttriangle.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_47A : 
   forall A B C D E, 
   Triangle A B C -> Per B A C -> SQ B C E D -> TS D C B A ->
   exists X Y, PG B X Y D /\ BetS B X C /\ PG X C E Y /\ BetS D Y E /\ BetS Y X A /\ Per D Y A.
Proof.
intros A B C D E H H0 H1 H2.
let Tf:=fresh in
assert (Tf:exists N, (BetS D N A /\ Col C B N /\ nCol C B D)) by (conclude_def TS );destruct Tf as [N];spliter.
assert (nCol C A B) by (conclude lemma_rightangleNC).
assert (nCol A B C) by (conclude_def Triangle ).
assert (Cong B C E D) by (conclude_def SQ ).
assert_diffs.
let Tf:=fresh in
assert (Tf:exists q, (BetS D q A /\ Col C B q /\ nCol C B D)) by (conclude_def TS );destruct Tf as [q];spliter.
assert (PG B C E D) by (conclude lemma_squareparallelogram).
assert (Par B C E D) by (conclude_def PG ).
assert (~ Meet B C E D) by (conclude_def Par ).
assert (~ eq A E).
 {
 intro.
 assert (BetS D q E) by (conclude cn_equalitysub).
 assert (Col D q E) by (conclude_def Col ).
 assert_diffs.
 assert (Meet B C E D) by (conclude_def Meet ).
 contradict.
 }
assert (~ Col D E A).
 {
 intro.
 assert (Col E D q) by ColR.
 assert_diffs.
 assert (Meet B C E D) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists L, Perp_at A L D E L) by (conclude proposition_12);destruct Tf as [L];spliter.
let Tf:=fresh in
assert (Tf:exists p, (Col A L L /\ Col D E L /\ Col D E p /\ Per p L A)) by (conclude_def Perp_at );destruct Tf as [p];spliter.
assert (Per A L p) by (Perm).
assert (~ eq B N).
 {
 intro.
 assert (BetS D B A) by (conclude cn_equalitysub).
 assert (Col D B A) by (conclude_def Col ).
  assert (Per D B C) by (conclude_def SQ ).
 assert_diffs.
 assert (Per A B C) by (conclude lemma_collinearright).
 assert (~ Per C A B) by (conclude lemma_8_7).
 contradict.
 }
assert (Par B C E D) by (conclude_def PG ).
assert (Par D E B N) by (perm_apply lemma_collinearparallel).
assert (TP D E B N) by (conclude lemma_paralleldef2B).
assert (OS B N D E) by (conclude_def TP ).
assert (Col D D E) by ColR.
assert_diffs.
assert (Out D N A) by (conclude lemma_ray4).
assert (OS B A E D) by (perm_apply lemma_sameside2).
assert (~ eq D L).
 {
 intro.
 assert (Per A D p) by (conclude cn_equalitysub).
 assert (Per E D A) by (conclude lemma_collinearright).
 assert (Per E D B) by (conclude_def SQ ).
 assert (Out D A B) by (conclude lemma_erectedperpendicularunique).
 assert (Col D A B) by (conclude lemma_rayimpliescollinear).
 assert (Col B C D) by ColR.
 contradict.
 }
assert (Par L D B C) by (perm_apply lemma_collinearparallel).
assert (TP B C L D) by (conclude lemma_paralleldef2B).
assert (OS L D B C) by (conclude_def TP ).
assert (nCol B C D) by (forward_using lemma_parallelNC).
assert (TS D B C A) by (conclude_def TS ).
assert (TS L B C A) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists M, (BetS L M A /\ Col B C M /\ nCol B C L)) by (conclude_def TS );destruct Tf as [M];spliter.
assert_diffs.
assert (Out L M A) by (conclude lemma_ray4).
assert (Out L A M) by (conclude lemma_ray5).
assert (Per E D B) by (conclude_def SQ ).
assert (Col D p L) by ColR.
assert (Per D L A) by (conclude lemma_collinearright).
assert (Per D L M) by (conclude lemma_8_3).
assert (~ eq B M).
 {
 intro.
 assert (Per D L B) by (conclude cn_equalitysub).
 assert (Per B D L) by (perm_apply lemma_collinearright).
 assert (~ Per B D L) by (conclude lemma_8_7).
 contradict.
 }
assert (Par L D M B) by (conclude lemma_collinearparallel).
assert (TP D L B M) by (conclude lemma_paralleldef2B).
assert (OS B M D L) by (conclude_def TP ).
assert (Per L D B) by (conclude lemma_collinearright).
assert (Par B D L M) by (conclude lemma_twoperpsparallel).
assert (PG B M L D) by (conclude_def PG ).
assert (Par M L B D) by (Perm).
assert (TP M L B D) by (conclude lemma_paralleldef2B).
assert (OS B D M L) by (conclude_def TP ).
assert (CongA A M B M L D) by (conclude proposition_29C).
assert (Per A M B) by (conclude lemma_equaltorightisright).
assert (Col B C B) by (conclude_def Col ).
assert (BetS B M C) by (conclude lemma_altitudeofrighttriangle).
assert (~ eq M C).
 {
 intro.
 assert (Per A C B) by (conclude cn_equalitysub).
 assert (~ Per B A C) by (conclude lemma_8_7).
 contradict.
 }
assert (~ eq L E).
 {
 intro.
 assert (Par B D C E) by (conclude_def PG ).
 assert (Par M E B D) by (conclude cn_equalitysub).
 assert (Col E C M) by (conclude lemma_Playfair).
 assert (Col B C E) by ColR.
 assert (nCol B C E) by (forward_using lemma_parallelNC).
 contradict.
 }
assert (Par B M L D) by (conclude_def PG ).
assert (Par B M E L) by (conclude lemma_collinearparallel).
assert (Par M C E L) by (perm_apply lemma_collinearparallel).
assert (Per M L E) by (perm_apply lemma_collinearright).
assert (Per C E D) by (conclude_def SQ ).
assert (Per L E C) by (conclude lemma_collinearright).
assert (TP L E M C) by (conclude lemma_paralleldef2B).
assert (OS M C L E) by (conclude_def TP ).
assert (Par M L C E) by (perm_apply lemma_twoperpsparallel).
assert (PG M C E L) by (conclude_def PG ).
assert (Cong B M D L) by (forward_using proposition_34).
assert (Cong M C L E) by (forward_using proposition_34).
assert (Cong B C D E) by (forward_using proposition_34).
assert (BetS D L E) by (conclude lemma_betweennesspreserved).
close.
Qed.

End Euclid.


