Require Export GeoCoq.Elements.OriginalProofs.proposition_35A.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelPasch.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_35 :
   forall A B C D E F,
   PG A B C D -> PG E B C F -> Col A D E -> Col A D F ->
   EF A B C D E B C F.
Proof.
intros A B C D E F H H0 H1 H2.
assert ((Par A B C D /\ Par A D B C)) by (conclude_def PG );split_hyps.
assert ((Par E B C F /\ Par E F B C)) by (conclude_def PG );split_hyps.
assert (Cong A D B C) by (forward_using proposition_34).
assert (Cong B C E F) by (forward_using proposition_34).
assert (neq A D) by (conclude_def Par ).
assert (neq E F) by (conclude_def Par ).
assert (~ ~ EF A B C D E B C F).
 {
 intro.
 assert (~ BetS A D F).
  {
  intro.
  assert (Col A E F) by ColR.
  assert (EF A B C D E B C F) by (conclude proposition_35A).
  contradict.
  }
 assert (~ BetS A D E).
  {
  intro.
  rename_H H;
  let Tf:=fresh in
  assert (Tf:exists H, (BetS B H E /\ BetS C H D)) by (conclude lemma_parallelPasch);destruct Tf as [H];spliter.
  assert (Col B E H) by ColR.
  assert (nCol A D B) by (forward_using lemma_parallelNC).
  assert (Col A D E) by (conclude_def Col ).
  assert (Col A D D) by (conclude_def Col ).
  assert (nCol D E B) by nColR.
  assert (nCol B E D) by (perm_apply lemma_NChelper).
  assert (TS D B E C) by (conclude_def TS ).
  assert (TP B E F C) by (conclude lemma_paralleldef2B).
  assert (OS F C B E) by (conclude_def TP ).
  assert (TS F B E D) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists e, (BetS F e D /\ Col B E e /\ nCol B E F)) by (conclude_def TS );destruct Tf as [e];spliter.
  assert (~ neq e E).
   {
   intro.
   assert (Col B E D) by ColR.
   contradict.
   }
  assert (BetS F E D) by (conclude cn_equalitysub).
  assert (BetS A D F) by (conclude lemma_3_7b).
  contradict.
  }
 assert (PG D C B A) by (conclude_def PG ).
 assert (PG F C B E) by (conclude_def PG ).
 assert (~ BetS E A D).
  {
  intro.
  assert (Col D F E) by ColR.
  assert (EF D C B A F C B E) by (conclude proposition_35A).
  assert (EF D C B A E B C F) by (forward_using axiom_EFpermutation).
  assert (EF E B C F D C B A) by (conclude axiom_EFsymmetric).
  assert (EF E B C F A B C D) by (forward_using axiom_EFpermutation).
  assert (EF A B C D E B C F) by (conclude axiom_EFsymmetric).
  contradict.
  }
 assert (~ BetS D A F).
  {
  intro.
  rename_H H;
  let Tf:=fresh in
  assert (Tf:exists H, (BetS C H F /\ BetS B H A)) by (conclude lemma_parallelPasch);destruct Tf as [H];spliter.
  assert (Col C F H) by ColR.
  assert (nCol D A C) by (forward_using lemma_parallelNC).
  assert (Col D A F) by (conclude_def Col ).
  assert (Col D A A) by (conclude_def Col ).
  assert (nCol C F A) by nColR.
  assert (TS A C F B) by (conclude_def TS ).
  assert (TP C F E B) by (conclude lemma_paralleldef2B).
  assert (OS E B C F) by (conclude_def TP ).
  assert (TS E C F A) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists e, (BetS E e A /\ Col C F e /\ nCol C F E)) by (conclude_def TS );destruct Tf as [e];spliter.
  assert (~ neq e F).
   {
   intro.
   assert (Col C F A) by ColR.
   contradict.
   }
  assert (BetS E F A) by (conclude cn_equalitysub).
  assert (BetS D A E) by (conclude lemma_3_7b).
  contradict.
  }
 assert ((eq A D \/ eq A F \/ eq D F \/ BetS D A F \/ BetS A D F \/ BetS A F D)) by (conclude_def Col ).
 assert ((eq A D \/ eq A E \/ eq D E \/ BetS D A E \/ BetS A D E \/ BetS A E D)) by (conclude_def Col ).
 assert (~ eq A F).
  {
  intro.
  assert ((eq F D \/ eq F E \/ eq D E \/ BetS D A E \/ BetS A D E \/ BetS A E D)) by (conclude cn_equalitysub).
  assert (neq A F).
  by cases on (eq F D \/ eq F E \/ eq D E \/ BetS D A E \/ BetS A D E \/ BetS A E D).
  {
   assert (eq A D) by (conclude cn_equalitysub).
   assert (~ eq A F).
    {
    intro.
    assert_diffs.
    assert_diffs.
    contradict.
    }
   close.
   }
  {
   assert (~ eq A F).
    {
    intro.
    assert_diffs.
    contradict.
    }
   close.
   }
  {
   assert (~ eq A F).
    {
    intro.
    let Tf:=fresh in
    assert (Tf:exists p, (BetS E p C /\ BetS B p F)) by (conclude lemma_diagonalsmeet);destruct Tf as [p];spliter.
    assert (Col F B p) by ColR.
    assert (Col E C p) by ColR.
    assert (nCol E F C) by (forward_using lemma_parallelNC).
    assert (nCol E F B) by (forward_using lemma_parallelNC).
    assert_diffs.
    assert (Meet E C F B) by (conclude_def Meet ).
    assert (Meet D C F B) by (conclude cn_equalitysub).
    assert (Meet D C A B) by (conclude cn_equalitysub).
    assert (~ Meet D C A B) by (conclude_def Par ).
    contradict.
    }
   close.
   }
  {
   assert (~ eq A F).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (~ eq A F).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (~ eq A F).
    {
    intro.
    assert (Cong A E A E) by (conclude cn_congruencereflexive).
    assert (Cong A E F E) by (perm_apply cn_equalitysub).
    assert (Lt F E A D) by (conclude_def Lt ).
    assert (Lt F E E F) by (conclude lemma_lessthancongruence).
    assert (Cong E F F E) by (conclude cn_equalityreverse).
    assert (Lt F E F E) by (conclude lemma_lessthancongruence).
    assert (~ Lt F E F E) by (conclude lemma_trichotomy2).
    contradict.
    }
   close.
   }
  contradict.
  }
 assert (~ eq D F).
  {
  intro.
  assert ((eq A F \/ eq A E \/ eq F E \/ BetS D A E \/ BetS A D E \/ BetS A E D)) by (conclude cn_equalitysub).
  assert (neq D F).
  by cases on (eq A F \/ eq A E \/ eq F E \/ BetS D A E \/ BetS A D E \/ BetS A E D).
  {
   assert (~ eq D F).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (~ eq D F).
    {
    intro.
    let Tf:=fresh in
    assert (Tf:exists M, (BetS A M C /\ BetS B M D)) by (conclude lemma_diagonalsmeet);destruct Tf as [M];spliter.
    assert (~ Col A B C).
     {
     intro.
     assert (Col C D C) by (conclude_def Col ).
     assert (neq A B) by (conclude_def Par ).
     assert (neq C D) by (conclude_def Par ).
     assert_diffs.
     assert_diffs.
     assert (Meet A B C D) by (conclude_def Meet ).
     assert (~ Meet A B C D) by (conclude_def Par ).
     contradict.
     }
    assert (EF A B C D A B C D) by (conclude lemma_EFreflexive).
    assert (EF A B C D E B C D) by (conclude cn_equalitysub).
    assert (EF A B C D E B C F) by (conclude cn_equalitysub).
    contradict.
    }
   close.
   }
  {
   assert (~ eq D F).
    {
    intro.
    assert (eq E F) by (perm_apply cn_equalitysub).
    assert_diffs.
    contradict.
    }
   close.
   }
  {
   assert (~ eq D F).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (~ eq D F).
    {
    intro.
    contradict.
    }
   close.
   }
  {
   assert (~ eq D F).
    {
    intro.
    assert (Cong D E D E) by (conclude cn_congruencereflexive).
    assert (Lt D E D A) by (conclude_def Lt ).
    assert (Cong D E F E) by (conclude cn_equalitysub).
    assert (Lt F E D A) by (conclude lemma_lessthancongruence2).
    assert (Cong F E E F) by (conclude cn_equalityreverse).
    assert (Lt E F D A) by (conclude lemma_lessthancongruence2).
    assert (Cong D A A D) by (conclude cn_equalityreverse).
    assert (Lt E F A D) by (conclude lemma_lessthancongruence).
    assert (Lt E F E F) by (conclude lemma_lessthancongruence).
    assert (~ Lt E F E F) by (conclude lemma_trichotomy2).
    contradict.
    }
   close.
   }
  contradict.
  }
 assert (BetS A F D).
 by cases on (eq A D \/ eq A F \/ eq D F \/ BetS D A F \/ BetS A D F \/ BetS A F D).
 {
  assert (~ ~ BetS A F D).
   {
   intro.
   assert_diffs.
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A F D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A F D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A F D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A F D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  close.
  }
 assert (BetS A E D).
 by cases on (eq A D \/ eq A E \/ eq D E \/ BetS D A E \/ BetS A D E \/ BetS A E D).
 {
  assert (~ ~ BetS A E D).
   {
   intro.
   assert_diffs.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A E D).
   {
   intro.
   assert (Cong A F A F) by (conclude cn_congruencereflexive).
   assert (Cong A F E F) by (conclude cn_equalitysub).
   assert (Lt E F A D) by (conclude_def Lt ).
   assert (Lt E F E F) by (conclude lemma_lessthancongruence).
   assert (~ Lt E F E F) by (conclude lemma_trichotomy2).
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A E D).
   {
   intro.
   assert (Cong D F D F) by (conclude cn_congruencereflexive).
   assert (Lt D F D A) by (conclude_def Lt ).
   assert (Lt E F D A) by (conclude cn_equalitysub).
   assert (Cong D A E F) by (perm_apply lemma_congruencetransitive).
   assert (Lt E F E F) by (conclude lemma_lessthancongruence).
   assert (~ Lt E F E F) by (conclude lemma_trichotomy2).
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A E D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  assert (~ ~ BetS A E D).
   {
   intro.
   contradict.
   }
  close.
  }
 {
  close.
  }
 assert (~ BetS A E F).
  {
  intro.
  assert (BetS E F D) by (conclude lemma_3_6a).
  assert (Cong E F E F) by (conclude cn_congruencereflexive).
  assert (Lt E F E D) by (conclude_def Lt ).
  assert (Cong D E D E) by (conclude cn_congruencereflexive).
  assert (Lt D E D A) by (conclude_def Lt ).
  assert (Cong E D D E) by (conclude cn_equalityreverse).
  assert (Lt E F D E) by (conclude lemma_lessthancongruence).
  assert (Lt E F D A) by (conclude lemma_lessthantransitive).
  assert (Cong D A A D) by (conclude cn_equalityreverse).
  assert (Lt E F A D) by (conclude lemma_lessthancongruence).
  assert (Lt E F E F) by (conclude lemma_lessthancongruence).
  assert (~ Lt E F E F) by (conclude lemma_trichotomy2).
  contradict.
  }
 assert (~ BetS A F E).
  {
  intro.
  assert (BetS F E D) by (conclude lemma_3_6a).
  assert (Cong F E F E) by (conclude cn_congruencereflexive).
  assert (Lt F E F D) by (conclude_def Lt ).
  assert (Cong D F D F) by (conclude cn_congruencereflexive).
  assert (Lt D F D A) by (conclude_def Lt ).
  assert (Cong F D D F) by (conclude cn_equalityreverse).
  assert (Lt F E D F) by (conclude lemma_lessthancongruence).
  assert (Lt F E D A) by (conclude lemma_lessthantransitive).
  assert (Cong D A A D) by (conclude cn_equalityreverse).
  assert (Lt F E A D) by (conclude lemma_lessthancongruence).
  assert (Cong A D F E) by (perm_apply lemma_congruencetransitive).
  assert (Lt F E F E) by (conclude lemma_lessthancongruence).
  assert (~ Lt F E F E) by (conclude lemma_trichotomy2).
  contradict.
  }
 assert (eq E F) by (conclude axiom_connectivity).
 contradict.
 }
close.
Qed.

End Euclid.