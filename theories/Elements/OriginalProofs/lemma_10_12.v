Require Export GeoCoq.Elements.OriginalProofs.lemma_linereflectionisometry.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_10_12 : 
   forall A B C H, 
   Per A B C -> Per A B H -> Cong B C B H ->
   Cong A C A H.
Proof.
intros A B C H H0 H1 H2.
let Tf:=fresh in
assert (Tf:exists D, (BetS A B D /\ Cong A B D B /\ Cong A C D C /\ neq B C)) by (conclude_def Per );destruct Tf as [D];spliter.
let Tf:=fresh in
assert (Tf:exists F, (BetS A B F /\ Cong A B F B /\ Cong A H F H /\ neq B H)) by (conclude_def Per );destruct Tf as [F];spliter.
assert (Cong D B F B) by (conclude lemma_congruencetransitive).
assert (eq F D) by (conclude lemma_extensionunique).
assert (Cong A H D H) by (conclude cn_equalitysub).
assert (Cong A C A H).
by cases on (eq C H \/ neq C H).
{
 assert (Cong A C A C) by (conclude cn_congruencereflexive).
 assert (Cong A C A H) by (conclude cn_equalitysub).
 close.
 }
{
 let Tf:=fresh in
 assert (Tf:exists M, (BetS C M H /\ Cong M C M H)) by (conclude proposition_10);destruct Tf as [M];spliter.
 assert (Cong A C A H).
 by cases on (eq B M \/ neq B M).
 {
  assert (BetS C B H) by (conclude cn_equalitysub).
  assert (Cong B C B H) by (conclude cn_equalitysub).
  assert (Cong C A H A) by (conclude lemma_rightreverse).
  close.
  }
 {
  assert (Per C M B) by (conclude_def Per ).
  assert (Cong C M C M) by (conclude cn_congruencereflexive).
  assert (Cong M H M H) by (conclude cn_congruencereflexive).
  assert (Cong A M D M) by (perm_apply lemma_interior5).
  assert (Per A B M) by (conclude_def Per ).
  assert (Cong C A H D) by (conclude lemma_linereflectionisometry).
  assert (Cong A H D H) by (conclude lemma_rightreverse).
  assert (Cong C A H A) by (conclude lemma_congruencetransitive).
  close.
  }
(** cases *)
 close.
 }
(** cases *)
close.
Qed.

End Euclid.


