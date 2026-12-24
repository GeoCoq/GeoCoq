Require Export GeoCoq.Elements.OriginalProofs.proposition_23.
Require Export GeoCoq.Elements.OriginalProofs.proposition_11B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_Euclid4.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_9_5.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_23B : 
   forall A B C D E P, 
   neq A B -> nCol D C E -> nCol A B P ->
   exists X Y, Out A B Y /\ CongA X A Y D C E /\ TS X A B P.
Proof.
intros A B C D E P H H0 H1.
let Tf:=fresh in
assert (Tf:exists F G, (Out A B G /\ CongA F A G D C E)) by (conclude proposition_23);destruct Tf as [F[G]];spliter.
assert (~ Col A B F).
 {
 intro.
 assert (nCol F A G) by (conclude lemma_equalanglesNC).
 assert (Col A B G) by (conclude lemma_rayimpliescollinear).
 assert (Col B F G) by (conclude lemma_collinear4).
 assert (~ eq F B).
  {
  intro.
  assert (Out A F G) by (conclude cn_equalitysub).
  assert (Col F A G) by (perm_apply lemma_rayimpliescollinear).
  contradict.
  }
 assert (Col F A G) by (conclude lemma_collinear4).
 contradict.
 }
rename_H H;let Tf:=fresh in
assert (Tf:exists H, Perp_at F H A B H) by (conclude proposition_12);destruct Tf as [H];spliter.
let Tf:=fresh in
assert (Tf:exists J, (Col F H H /\ Col A B H /\ Col A B J /\ Per J H F)) by (conclude_def Perp_at );destruct Tf as [J];spliter.
assert (nCol J H F) by (conclude lemma_rightangleNC).
assert (~ eq F H).
 {
 intro.
 assert (Col A B F) by (conclude cn_equalitysub).
 contradict.
 }
assert (~ eq J H).
 {
 intro.
 assert (Col J H F) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists T, (BetS J H T /\ Cong H T H J)) by (conclude lemma_extension);destruct Tf as [T];spliter.
assert (Col J H T) by (conclude_def Col ).
assert (Col B J H) by (conclude lemma_collinear4).
assert (Col J B T) by (conclude lemma_collinear4).
assert (Col A J H) by (conclude lemma_collinear4).
assert (Col J A T) by (conclude lemma_collinear4).
assert (~ Col J T P).
 {
 intro.
 assert_diffs.
 assert (Col A B P) by (conclude lemma_collinear5).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists Q, (Per J H Q /\ TS Q J T P)) by (conclude proposition_11B);destruct Tf as [Q];spliter.
assert (nCol J H Q) by (conclude lemma_rightangleNC).
assert (~ eq H Q).
 {
 intro.
 assert (Col J H Q) by (conclude_def Col ).
 contradict.
 }
assert (~ eq H F).
 {
 intro.
 assert (Col J H F) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists S, (Out H Q S /\ Cong H S H F)) by (conclude lemma_layoff);destruct Tf as [S];spliter.
assert (Per J H S) by (conclude lemma_8_3).
assert (CongA J H F J H S) by (conclude lemma_Euclid4).
assert (CongA F A G S A G).
by cases on (eq A H \/ neq A H).
{
 assert (Per J A F) by (conclude cn_equalitysub).
 assert (Per J A S) by (conclude cn_equalitysub).
 assert (Col A B G) by (conclude lemma_rayimpliescollinear).
 assert (Col J H G) by (conclude lemma_collinear5).
 assert (Col J A G) by (conclude cn_equalitysub).
 assert_diffs.
 assert (Per G A F) by (conclude lemma_collinearright).
 assert (Per G A S) by (conclude lemma_collinearright).
 assert (CongA F A G S A G) by (conclude lemma_Euclid4).
 close.
 }
{
 assert (Per A H F) by (conclude lemma_collinearright).
 assert (Per A H S) by (conclude lemma_collinearright).
 assert (CongA A H F A H S) by (conclude lemma_Euclid4).
 assert (nCol F H A) by (conclude lemma_rightangleNC).
 assert (CongA F H A A H F) by (conclude lemma_ABCequalsCBA).
 assert (CongA F H A A H S) by (conclude lemma_equalanglestransitive).
 assert (nCol A H S) by (conclude lemma_rightangleNC).
 assert (CongA A H S S H A) by (conclude lemma_ABCequalsCBA).
 assert (CongA F H A S H A) by (conclude lemma_equalanglestransitive).
 assert (Cong H A H A) by (conclude cn_congruencereflexive).
 assert (~ Col S H A).
  {
  intro.
  contradict.
  }
 assert ((Cong F A S A /\ CongA H F A H S A /\ CongA H A F H A S)) by (conclude proposition_04);split_hyps.
 assert (~ Col F A H).
  {
  intro.
  contradict.
  }
 assert (CongA F A H H A F) by (conclude lemma_ABCequalsCBA).
 assert (~ Col H A S).
  {
  intro.
  contradict.
  }
 assert (CongA H A S S A H) by (conclude lemma_ABCequalsCBA).
 assert (CongA F A H H A S) by (conclude lemma_equalanglestransitive).
 assert (CongA F A H S A H) by (conclude lemma_equalanglestransitive).
 assert (Col A B A) by (conclude_def Col ).
 assert (Col A B G) by (conclude lemma_rayimpliescollinear).
 assert (Col G H A).
 by cases on (eq G H \/ neq G H).
 {
  assert (Col G H A) by (conclude_def Col ).
  close.
  }
 {
  assert (Col G H A) by (conclude lemma_collinear5).
  close.
  }
(** cases *)
 assert_diffs.
 assert (Out A F F) by (conclude lemma_ray4).
 assert (Out A S S) by (conclude lemma_ray4).
 assert ((eq G H \/ eq G A \/ eq H A \/ BetS H G A \/ BetS G H A \/ BetS G A H)) by (conclude_def Col ).
 assert (CongA F A G S A G).
 by cases on (eq G H \/ eq G A \/ eq H A \/ BetS H G A \/ BetS G H A \/ BetS G A H).
 {
  assert (~ ~ CongA F A G S A G).
   {
   intro.
   assert (CongA F A G S A G) by (conclude cn_equalitysub).
   contradict.
   }
  close.
  }
 {
  assert (~ ~ CongA F A G S A G).
   {
   intro.
   assert (neq G A) by (perm_apply lemma_raystrict).
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ CongA F A G S A G).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (Out A H G) by (conclude lemma_ray4).
  assert (CongA F A H F A H) by (conclude lemma_equalanglesreflexive).
  assert (~ Col S A H).
   {
   intro.
   contradict.
   }
  assert (CongA S A H S A H) by (conclude lemma_equalanglesreflexive).
  assert (CongA F A H F A G) by (conclude lemma_equalangleshelper).
  assert (CongA S A H S A G) by (conclude lemma_equalangleshelper).
  assert (CongA F A G S A H) by (conclude lemma_equalanglestransitive).
  assert (CongA F A G S A G) by (conclude lemma_equalanglestransitive).
  close.
  }
 {
  assert (Out A H G) by (conclude lemma_ray4).
  assert (CongA F A H F A H) by (conclude lemma_equalanglesreflexive).
  assert (~ Col S A H).
   {
   intro.
   contradict.
   }
  assert (CongA S A H S A H) by (conclude lemma_equalanglesreflexive).
  assert (CongA F A H F A G) by (conclude lemma_equalangleshelper).
  assert (CongA S A H S A G) by (conclude lemma_equalangleshelper).
  assert (CongA F A G S A H) by (conclude lemma_equalanglestransitive).
  assert (CongA F A G S A G) by (conclude lemma_equalanglestransitive).
  close.
  }
 {
  assert (Supp H A F F G) by (conclude_def Supp ).
  assert (Supp H A S S G) by (conclude_def Supp ).
  assert (CongA F A G S A G) by (conclude lemma_supplements).
  close.
  }
(** cases *)
 close.
 }
(** cases *)
assert (CongA S A G D C E) by (conclude lemma_equalanglestransitive).
assert (Out H S Q) by (conclude lemma_ray5).
assert (TS S J T P) by (conclude lemma_9_5).
let Tf:=fresh in
assert (Tf:exists M, (BetS S M P /\ Col J T M /\ nCol J T S)) by (conclude_def TS );destruct Tf as [M];spliter.
assert_diffs.
assert (Col T A B) by (conclude lemma_collinear4).
assert (Col J T A) by (perm_apply lemma_collinear4).
assert (Col J T B) by (perm_apply lemma_collinear4).
assert (Col A B M) by (conclude lemma_collinear5).
assert (~ Col A B S).
 {
 intro.
 assert (Col J T S) by (conclude lemma_collinear5).
 contradict.
 }
assert (TS S A B P) by (conclude_def TS ).
close.
Qed.

End Euclid.


