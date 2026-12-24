Require Export GeoCoq.Elements.OriginalProofs.proposition_12.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Export GeoCoq.Elements.OriginalProofs.lemma_droppedperpendicularunique.
Require Export GeoCoq.Elements.OriginalProofs.lemma_fiveline.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma proposition_07 : 
   forall A B C D, 
   neq A B -> Cong C A D A -> Cong C B D B -> OS C D A B ->
   eq C D.
Proof.
intros A B C D H H0 H1 H2.
assert (nCol A B C) by (conclude_def OS ).
let Tf:=fresh in
assert (Tf:exists F, Perp_at C F A B F) by (conclude proposition_12);destruct Tf as [F];spliter.
rename_H H;
let Tf:=fresh in
assert (Tf:exists H, (Col C F F /\ Col A B F /\ Col A B H /\ Per H F C)) by (conclude_def Perp_at );destruct Tf as [H];spliter.
assert (~ eq C F).
 {
 intro.
 assert (Col A B C) by (conclude cn_equalitysub).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists E, (BetS C F E /\ Cong F E F C)) by (conclude lemma_extension);destruct Tf as [E];spliter.
assert (Cong A C A E).
by cases on (eq A F \/ neq A F).
{
 assert (Cong A E A C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Col H F A) by ColR.
 assert (Per C F A) by (perm_apply lemma_collinearright).
 let Tf:=fresh in
 assert (Tf:exists P, (BetS C F P /\ Cong C F P F /\ Cong C A P A /\ neq F A)) by (conclude_def Per );destruct Tf as [P];spliter.
 assert (Cong F E P F) by (conclude lemma_congruencetransitive).
 assert (eq E P) by (conclude lemma_extensionunique).
 assert (Cong C A E A) by (conclude cn_equalitysub).
 close.
 }
(** cases *)
assert (Cong B C B E).
by cases on (eq B F \/ neq B F).
{
 assert (Cong B E B C) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Col H F B) by ColR.
 assert (Per C F B) by (perm_apply lemma_collinearright).
 let Tf:=fresh in
 assert (Tf:exists P, (BetS C F P /\ Cong C F P F /\ Cong C B P B /\ neq F B)) by (conclude_def Per );destruct Tf as [P];spliter.
 assert (Cong F E P F) by (conclude lemma_congruencetransitive).
 assert (eq E P) by (conclude lemma_extensionunique).
 assert (Cong C B E B) by (conclude cn_equalitysub).
 close.
 }
(** cases *)
assert (TS C A B E) by (conclude_def TS ).
assert (TS D A B E) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists G, (BetS D G E /\ Col A B G /\ nCol A B D)) by (conclude_def TS );destruct Tf as [G];spliter.
assert (Cong A E D A) by (conclude lemma_congruencetransitive).
assert (Cong A D A E) by (Perm).
assert (Cong B D B E) by (conclude lemma_congruencetransitive).
assert (Cong A G A G) by (conclude cn_congruencereflexive).
assert (Cong G B G B) by (conclude cn_congruencereflexive).
assert ((eq A B \/ eq A G \/ eq B G \/ BetS B A G \/ BetS A B G \/ BetS A G B)) by (conclude_def Col ).
assert (Cong G D G E).
by cases on (eq A B \/ eq A G \/ eq B G \/ BetS B A G \/ BetS A B G \/ BetS A G B).
{
 assert (~ ~ Cong G D G E).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (Cong G D G E) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Cong G D G E) by (conclude cn_equalitysub).
 close.
 }
{
 assert (Cong B A B A) by (conclude cn_congruencereflexive).
 assert (Cong A G A G) by (conclude cn_congruencereflexive).
 assert (Cong D G E G)
  by (pose proof (axiom_5_line B A G D B A G E); auto). 
 close.
 }
{
 assert (Cong A B A B) by (conclude cn_congruencereflexive).
 assert (Cong B G B G) by (conclude cn_congruencereflexive).
 assert (Cong D G E G) by (pose proof (axiom_5_line A B G D A B G E); auto).
 close.
 }
{
 assert (Cong A G A G) by (conclude cn_congruencereflexive).
 assert (Cong G B G B) by (conclude cn_congruencereflexive).
 assert (Cong G D G E) by (conclude lemma_interior5).
 close.
 }
(** cases *)
assert (eq F G).
by cases on (eq A G \/ neq A G).
{
 assert (~ eq G B).
  {
  intro.
  assert (eq A B) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Per E G B) by (conclude_def Per ).
 assert (~ eq F B).
  {
  intro.
  assert (BetS E A D) by (conclude cn_equalitysub).
  assert (Per E A B) by (conclude_def Per ).
  assert (BetS E B C) by (conclude cn_equalitysub).
  assert (Per E B A) by (conclude_def Per ).
  let Tf:=fresh in
  assert (Tf:exists J, (BetS B A J /\ Cong A J A B)) by (conclude lemma_extension);destruct Tf as [J];spliter.
  assert (Out B A J) by (conclude lemma_ray4).
  assert (Per E B J) by (conclude lemma_8_3).
  assert (Col A B J) by (conclude_def Col ).
  assert_diffs.
  assert (Per J A E) by (conclude lemma_collinearright).
  assert (eq A B) by (conclude lemma_droppedperpendicularunique).
  contradict.
  }
 assert (Per E F B) by (conclude_def Per ).
 assert (Col B G F) by ColR.
 assert (eq G F) by (conclude lemma_droppedperpendicularunique).
 close.
 }
{
 assert (eq F G).
 by cases on (eq A F \/ neq A F).
 {
  assert (neq F B) by (conclude cn_equalitysub).
  assert (Per E F B) by (conclude_def Per ).
  assert (~ eq B G).
   {
   intro.
   assert (Cong A E A D) by (conclude lemma_congruencetransitive).
   assert (BetS E B D) by (conclude cn_equalitysub).
   assert (Per E B A) by (conclude_def Per ).
   assert (BetS E A C) by (conclude cn_equalitysub).
   assert (Per E A B) by (conclude_def Per ).
   let Tf:=fresh in
   assert (Tf:exists K, (BetS A B K /\ Cong B K B A)) by (conclude lemma_extension);destruct Tf as [K];spliter.
   assert (Out A B K) by (conclude lemma_ray4).
   assert (Per E A K) by (conclude lemma_8_3).
   assert (Col B A K) by (conclude_def Col ).
   assert_diffs.
   assert (Per K B E) by (conclude lemma_collinearright).
   assert (Col A B K) by (conclude_def Col ).
   assert (eq B A) by (conclude lemma_droppedperpendicularunique).
   contradict.
   }
  assert (Per E G B) by (conclude_def Per ).
  assert (Col F B G) by (conclude cn_equalitysub).
  assert (eq G F) by (conclude lemma_droppedperpendicularunique).
  close.
  }
 {
  assert (Per E F A) by (conclude_def Per ).
  assert (Per E G A) by (conclude_def Per ).
  assert (Col A F G) by ColR.
  assert (eq F G) by (conclude lemma_droppedperpendicularunique).
  close.
  }
(** cases *)
 close.
 }
(** cases *)
assert (Cong A F A F) by (conclude cn_congruencereflexive).
assert (Cong B F B F) by (conclude cn_congruencereflexive).
assert (Cong A F A G) by (conclude cn_equalitysub).
assert (Cong B F B G) by (conclude cn_equalitysub).
assert (Cong A B A B) by (conclude cn_congruencereflexive).
assert (Cong F B F B) by (conclude cn_congruencereflexive).
assert (Cong F B G B) by (conclude cn_equalitysub).
assert (Cong A B A B) by (conclude cn_congruencereflexive).
assert (Cong F C G D) by (conclude lemma_fiveline).
assert (Cong F C F D) by (conclude cn_equalitysub).
assert (BetS E F D) by (conclude cn_equalitysub).
assert (Out F D C) by (conclude_def Out ).
assert (~ eq F D).
 {
 intro.
 assert (Col A B D) by (conclude cn_equalitysub).
 contradict.
 }
assert (Out F D D) by (conclude lemma_ray4).
assert (eq C D) by (conclude lemma_layoffunique).
close.
Qed.

End Euclid.


