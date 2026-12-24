Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesflip.
Require Export GeoCoq.Elements.OriginalProofs.proposition_16.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angletrichotomy.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearbetween.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_27 : 
   forall A B C D E F, 
   BetS A E B -> BetS C F D -> CongA A E F E F D -> TS A E F D ->
   Par A B C D.
Proof.
intros A B C D E F H H0 H1 H2.
rename_H H;let Tf:=fresh in
assert (Tf:exists H, (BetS A H D /\ Col E F H /\ nCol E F A)) by (conclude_def TS );destruct Tf as [H];spliter.
assert (Col A E B) by (conclude_def Col ).
assert (Col C F D) by (conclude_def Col ).
assert (nCol E F D) by (conclude_def CongA ).
assert (~ Meet A B C D).
 {
 intro.
 let Tf:=fresh in
 assert (Tf:exists G, (neq A B /\ neq C D /\ Col A B G /\ Col C D G)) by (conclude_def Meet );destruct Tf as [G];spliter.
 assert (Col A E G) by ColR.
 assert_diffs.
 assert (Out E F F) by (conclude lemma_ray4).
 assert (Supp A E F F B) by (conclude_def Supp ).
 assert (Out F E E) by (conclude lemma_ray4).
 assert (Supp D F E E C) by (conclude_def Supp ).
 assert (CongA E F D D F E) by (conclude lemma_ABCequalsCBA).
 assert (CongA A E F D F E) by (conclude lemma_equalanglestransitive).
 assert (CongA F E B E F C) by (conclude lemma_supplements).
 assert (CongA B E F C F E) by (perm_apply lemma_supplements).
 assert (~ BetS A E G).
  {
  intro.
  assert (Col E F E) by (conclude_def Col ).
  assert (Col C F D) by (conclude_def Col ).
  assert (Col G F D) by ColR.
  assert (~ eq F G).
   {
   intro.
   assert (Col A E F) by (conclude cn_equalitysub).
   assert (Col E F A) by (perm_apply cn_equalitysub).
   contradict.
   }
  assert (~ Col E F G).
   {
   intro.
   assert (Col E F D) by ColR.
   contradict.
   }
  assert (OS D G E F) by (unfold OS;exists A;exists H;exists E;splits;auto).
  assert (Col E F F) by (conclude_def Col ).
  assert (TS D E F C) by (conclude_def TS ).
  assert (TS G E F C) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists R, (BetS G R C /\ Col E F R /\ nCol E F G)) by (conclude_def TS );destruct Tf as [R];spliter.
  assert (~ neq F R).
   {
   intro.
   assert (Col E F D) by ColR.
   contradict.
   }
  assert (BetS G F C) by (conclude cn_equalitysub).
  assert (~ Col E G F).
   {
   intro.
   contradict.
   }
  assert (Triangle E G F) by (conclude_def Triangle ).
  assert (LtA G E F E F C) by (conclude proposition_16).
  assert (LtA G E F F E B) by (conclude lemma_angleorderrespectscongruence).
  assert (Out E F F) by (conclude lemma_ray4).
  assert (Out E G B) by (conclude_def Out ).
  assert (~ Col G E F).
   {
   intro.
   contradict.
   }
  assert (CongA G E F G E F) by (conclude lemma_equalanglesreflexive).
  assert (CongA G E F B E F) by (conclude lemma_equalangleshelper).
  assert (nCol B E F) by (conclude_def CongA ).
  assert (CongA B E F F E B) by (conclude lemma_ABCequalsCBA).
  assert (CongA G E F F E B) by (conclude lemma_equalanglestransitive).
  assert (LtA F E B F E B) by (conclude lemma_angleorderrespectscongruence2).
  assert (~ LtA F E B F E B) by (conclude lemma_angletrichotomy).
  contradict.
  }
 assert (~ Out E A G).
  {
  intro.
  assert (Out E F F) by (conclude lemma_ray4).
  assert (Out E G A) by (conclude lemma_ray5).
  assert (CongA E F D A E F) by (perm_apply lemma_equalanglestransitive).
  assert (CongA E F D G E F) by (conclude lemma_equalangleshelper).
  assert ((BetS E A G \/ eq G A \/ BetS E G A)) by (conclude lemma_ray1).
  assert (BetS B E G).
  by cases on (BetS E A G \/ eq G A \/ BetS E G A).
  {
   assert (BetS B E G) by (conclude lemma_3_7b).
   close.
   }
  {
   assert (BetS B E G) by (conclude cn_equalitysub).
   close.
   }
  {
   assert (BetS B E G) by (conclude axiom_innertransitivity).
   close.
   }
(** cases *)
  assert (Col E F E) by (conclude_def Col ).
  assert (~ Col E F G).
   {
   intro.
   assert (Col E F A) by ColR.
   contradict.
   }
  assert (OS A G E F) by (conclude_def OS ).
  assert (TS G E F D) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists P, (BetS G P D /\ Col E F P /\ nCol E F G)) by (conclude_def TS );destruct Tf as [P];spliter.
  assert (~ neq P F).
   {
   intro.
   assert (Col F D E) by ColR.
   assert (~ Col F D E).
    {
    intro.
    contradict.
    }
   contradict.
   }
  assert (BetS G F D) by (conclude cn_equalitysub).
  assert (~ Col F E A).
   {
   intro.
   contradict.
   }
  assert (CongA F E A F E A) by (conclude lemma_equalanglesreflexive).
  assert (CongA F E G F E A) by (perm_apply lemma_equalangleshelper).
  assert (nCol F E G) by (conclude_def CongA ).
  assert (~ Col E G F).
   {
   intro.
   contradict.
   }
  assert (Triangle E G F) by (conclude_def Triangle ).
  assert (LtA G E F E F D) by (conclude proposition_16).
  assert (LtA E F D E F D) by (conclude lemma_angleorderrespectscongruence2).
  assert (~ LtA E F D E F D) by (conclude lemma_angletrichotomy).
  contradict.
  }
 assert ((eq A E \/ eq A G \/ eq E G \/ BetS E A G \/ BetS A E G \/ BetS A G E)) by (conclude_def Col ).
 assert (~ Meet A B C D).
 by cases on (eq A E \/ eq A G \/ eq E G \/ BetS E A G \/ BetS A E G \/ BetS A G E).
 {
  assert (~ Meet A B C D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ neq H F).
   {
   intro.
   assert (Col D G F) by ColR.
   assert (Col D A F) by (conclude cn_equalitysub).
   assert (Col E F A) by ColR.
   contradict.
   }
  assert (BetS A F D) by (conclude cn_equalitysub).
  assert (~ Col E A F).
   {
   intro.
   contradict.
   }
  assert (Triangle E A F) by (conclude_def Triangle ).
  assert (LtA A E F E F D) by (conclude proposition_16).
  assert (CongA E F D A E F) by (perm_apply lemma_equalanglestransitive).
  assert (LtA E F D E F D) by (conclude lemma_angleorderrespectscongruence2).
  assert (~ Meet A B C D).
   {
   intro.
   assert (~ LtA E F D E F D) by (conclude lemma_angletrichotomy).
   contradict.
   }
  close.
  }
 {
  assert (Col C D E) by (conclude cn_equalitysub).
  assert (~ neq E F).
   {
   intro.
   assert (~ neq H F).
    {
    intro.
    assert (Col E F A) by ColR.
    contradict.
    }
   assert (Col A H D) by (conclude_def Col ).
   assert (Col A F D) by (conclude cn_equalitysub).
   assert (Col D F A) by (perm_apply cn_equalitysub).
   assert (neq D F) by (conclude cn_equalitysub).
   assert (~ neq C F).
    {
    intro.
    assert (Col F A G) by ColR.
    assert (Col F A E) by (conclude cn_equalitysub).
    contradict.
    }
   assert (Col A C D) by (conclude cn_equalitysub).
   assert (Col C D E) by (conclude cn_equalitysub).
   assert (Col F D E) by (conclude cn_equalitysub).
   assert (Col D F A) by (perm_apply cn_equalitysub).
   assert (neq D F) by (conclude cn_equalitysub).
   contradict.
   }
  assert (~ Meet A B C D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (Out E A G) by (conclude lemma_ray4).
  assert (~ Meet A B C D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ Meet A B C D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (Out E A G) by (conclude lemma_ray4).
  assert (~ Meet A B C D).
   {
   intro.
   contradict.
   }
  close.
  }
(** cases *)
 contradict.
 }
assert (Col A B A) by (conclude_def Col ).
assert (Col A B E) by (conclude_def Col ).
assert (Col C D D) by (conclude_def Col ).
assert (Col C D F) by (conclude_def Col ).
assert_diffs.
assert (BetS E H F) by (conclude lemma_collinearbetween).
assert (Par A B C D) by (conclude_def Par ).
close.
Qed.

End Euclid.


