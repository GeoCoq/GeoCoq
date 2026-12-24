Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidecollinear.
Require Export GeoCoq.Elements.OriginalProofs.lemma_PGflip.
Require Export GeoCoq.Elements.OriginalProofs.proposition_41_bis.
Require Export GeoCoq.Elements.OriginalProofs.proposition_38_bis.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_ColR.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Existing Instance area_follows_Euclid.

Lemma proposition_42_bis :
   forall A B C D E J K,
   Triangle A B C -> nCol J D K -> Midpoint B E C ->
   exists X Z, PG X E C Z /\ EF A B E C X E C Z /\ CongA C E X J D K /\ Col X Z A.
Proof.
intros A B C D E J K H H0 H1.
assert ((BetS B E C /\ Cong B E E C)) by (conclude_def Midpoint );split_hyps.
assert (nCol A B C) by (conclude_def Triangle ).
assert (neq E C) by (forward_using lemma_betweennotequal).
assert (nCol E C A) by nColR.
let Tf:=fresh in
assert (Tf:exists f c, (Out E C c /\ CongA f E c J D K /\ OS f A E C)) by (conclude proposition_23C);destruct Tf as [f[c]];spliter.
let Tf:=fresh in
assert (Tf:exists P Q M, (BetS P A Q /\ CongA Q A E A E B /\ CongA Q A E B E A /\ CongA E A Q B E A /\ CongA P A E A E C /\ CongA P A E C E A /\ CongA E A P C E A /\ Par P Q B C /\ Cong P A E C /\ Cong A Q B E /\ Cong A M M E /\ Cong P M M C /\ Cong B M M Q /\ BetS P M C /\ BetS B M Q /\ BetS A M E)) by (conclude proposition_31);destruct Tf as [P[Q[M]]];spliter.
assert (nCol E A P) by (perm_apply lemma_equalanglesNC).
assert (Col B C E) by ColR.
assert (Col B C B) by (conclude_def Col ).
assert (neq B E) by (forward_using lemma_betweennotequal).
assert (nCol B E A) by nColR.
assert (Col B C C) by (conclude_def Col ).
assert (neq E C) by (forward_using lemma_betweennotequal).
assert (neq C E) by (forward_using lemma_betweennotequal).
assert (nCol C E A) by nColR.
assert (neq E A) by (forward_using lemma_NCdistinct).
assert (~ ~ Meet E f P Q).
 {
 intro.
 assert (~ LtA C E f C E A).
  {
  intro.
  assert (Out E C C) by (conclude lemma_ray4).
  assert (Out E A A) by (conclude lemma_ray4).
  let Tf:=fresh in
  assert (Tf:exists m, (BetS A m C /\ Out E f m)) by (conclude lemma_crossbar2);destruct Tf as [m];spliter.
  let Tf:=fresh in
  assert (Tf:exists F, (BetS E m F /\ BetS P A F)) by (conclude postulate_Euclid5);destruct Tf as [F];spliter.
  assert (Col m E f) by (perm_apply lemma_rayimpliescollinear).
  assert (neq m E) by (forward_using lemma_betweennotequal).
  assert (Col E f F) by ColR.
  assert (Col P A F) by (conclude_def Col ).
  assert (Col P A Q) by (conclude_def Col ).
  assert (neq P A) by (forward_using lemma_betweennotequal).
  assert (neq A P) by (forward_using lemma_betweennotequal).
  assert (Col P Q F) by ColR.
  assert (neq E f) by (conclude lemma_ray2).
  assert (neq P Q) by (forward_using lemma_betweennotequal).
  assert (Meet E f P Q) by (conclude_def Meet ).
  contradict.
  }
 assert (neq B E) by (forward_using lemma_betweennotequal).
 assert (neq E B) by (forward_using lemma_betweennotequal).
 assert (OS A f E B) by (conclude lemma_samesidecollinear).
 assert (OS f A E B) by (perm_apply lemma_samesidecollinear).
 assert (nCol E B f) by (conclude_def OS ).
 assert (neq E f) by (forward_using lemma_NCdistinct).
 assert (Col B E C) by (conclude_def Col ).
 assert (Col E B E) by (conclude_def Col ).
 assert (nCol E C f) by nColR.
 assert (nCol C E f) by (perm_apply lemma_NChelper).
 assert (~ LtA C E A C E f).
  {
  intro.
  assert (Out E A A) by (conclude lemma_ray4).
  assert (Out E f f) by (conclude lemma_ray4).
  assert (Supp C E A A B) by (conclude_def Supp ).
  assert (Supp C E f f B) by (conclude_def Supp ).
  assert (LtA f E B A E B) by (conclude lemma_supplementinequality).
  assert (CongA B E f f E B) by (conclude lemma_ABCequalsCBA).
  assert (LtA B E f A E B) by (conclude lemma_angleorderrespectscongruence2).
  assert (CongA B E A A E B) by (conclude lemma_ABCequalsCBA).
  assert (LtA B E f B E A) by (conclude lemma_angleorderrespectscongruence).
  assert (Out E B B) by (conclude lemma_ray4).
  assert (Out E A A) by (conclude lemma_ray4).
  let Tf:=fresh in
  assert (Tf:exists m, (BetS A m B /\ Out E f m)) by (conclude lemma_crossbar2);destruct Tf as [m];spliter.
  assert (Col P A Q) by (conclude_def Col ).
  assert (Col P A A) by (conclude_def Col ).
  assert (neq A Q) by (forward_using lemma_betweennotequal).
  assert (neq Q A) by (forward_using lemma_betweennotequal).
  assert (nCol E A Q) by nColR.
  let Tf:=fresh in
  assert (Tf:exists F, (BetS E m F /\ BetS Q A F)) by (conclude postulate_Euclid5);destruct Tf as [F];spliter.
  assert (Col m E f) by (perm_apply lemma_rayimpliescollinear).
  assert (neq m E) by (forward_using lemma_betweennotequal).
  assert (Col E f F) by ColR.
  assert (Col Q A F) by (conclude_def Col ).
  assert (Col Q A P) by (conclude_def Col ).
  assert (neq Q A) by (forward_using lemma_betweennotequal).
  assert (neq A Q) by (forward_using lemma_betweennotequal).
  assert (Col P Q F) by ColR.
  assert (neq E f) by (conclude lemma_ray2).
  assert (neq Q P) by (forward_using lemma_betweennotequal).
  assert (neq P Q) by (forward_using lemma_betweennotequal).
  assert (Meet E f P Q) by (conclude_def Meet ).
  contradict.
  }
 assert (~ ~ CongA C E A C E f).
  {
  intro.
  assert (LtA C E A C E f) by (conclude lemma_angletrichotomy2).
  contradict.
  }
 let Tf:=fresh in
 assert (Tf:exists d a p q, (Out E C d /\ Out E A a /\ Out E C p /\ Out E f q /\ Cong E d E p /\ Cong E a E q /\ Cong d a p q /\ nCol C E A))
  by (remove_double_neg;unfold CongA in *; assumption);destruct Tf as [d[a[p[q]]]];spliter.
 assert (Col P Q A) by (conclude_def Col ).
 assert (eq d p) by (conclude lemma_layoffunique).
 assert (Cong d a d q) by (conclude cn_equalitysub).
 assert (Cong a d q d) by (perm_apply cn_equalitysub).
 assert (neq E d) by (conclude lemma_raystrict).
 assert (Col E C d) by (conclude lemma_rayimpliescollinear).
 assert (OS A f E d) by (conclude lemma_samesidecollinear).
 assert (Col E d E) by (conclude_def Col ).
 assert (OS A q E d) by (conclude lemma_sameside2).
 assert (OS q A E d) by (perm_apply lemma_sameside2).
 assert (OS q a E d) by (conclude lemma_sameside2).
 assert (OS a q E d) by (perm_apply lemma_sameside2).
 assert (eq a q) by (conclude proposition_07).
 assert (Col E A a) by (conclude lemma_rayimpliescollinear).
 assert (Col E f q) by (conclude lemma_rayimpliescollinear).
 assert (Col E A q) by (conclude cn_equalitysub).
 assert (Col q E A) by (perm_apply cn_equalitysub).
 assert (neq E q) by (conclude lemma_raystrict).
 assert (neq q E) by (perm_apply lemma_raystrict).
 assert (Col E f A) by ColR.
 assert (neq P Q) by (forward_using lemma_betweennotequal).
 assert (Meet E f P Q) by (conclude_def Meet ).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists F, (neq E f /\ neq P Q /\ Col E f F /\ Col P Q F)) by (conclude_def Meet );destruct Tf as [F];spliter.
assert (neq C E) by (forward_using lemma_betweennotequal).
assert (Par P Q E C) by (conclude lemma_collinearparallel).
assert (Par E C P Q) by (perm_apply lemma_collinearparallel).
let Tf:=fresh in
assert (Tf:exists G, (PG F G C E /\ Col P Q G)) by (conclude lemma_triangletoparallelogram);destruct Tf as [G];spliter.
assert (PG F E C G) by Perm.
assert (Col P A Q) by (conclude_def Col ).
assert (Par F E C G) by (conclude_def PG ).
assert (nCol F E G) by (forward_using lemma_parallelNC).
assert (neq F G) by (forward_using lemma_NCdistinct).
assert (Col F G A) by ColR.
assert (ET F E C A E C) by (conclude proposition_41_bis).
assert (neq E B) by (forward_using lemma_betweennotequal).
assert (Par P Q E B) by (conclude lemma_collinearparallel).
assert (Par P Q B E) by (perm_apply lemma_collinearparallel).
assert (Col B E E) by (conclude_def Col ).
assert (ET A B E A E C) by (conclude proposition_38_bis).
assert (ET A E C A B E) by (conclude axiom_ETsymmetric).
assert (ET A E C A E B) by (forward_using axiom_ETpermutation).
assert (ET A E B A E C) by (conclude axiom_ETsymmetric).
assert (Col A E E) by (conclude_def Col ).
assert (nCol A E B) by (perm_apply lemma_NChelper).
assert (TS B A E C) by (conclude_def TS ).
assert (Cong_3 F E C C G F) by (conclude proposition_34).
assert (nCol F E C) by (forward_using lemma_parallelNC).
assert (Triangle F E C) by (conclude_def Triangle ).
assert (ET F E C C G F) by (conclude axiom_congruentequal).
assert (ET F E C F C G) by (forward_using axiom_ETpermutation).
assert (ET F C G F E C) by (conclude axiom_ETsymmetric).
assert (ET F C G F C E) by (forward_using axiom_ETpermutation).
assert (ET F C E F C G) by (conclude axiom_ETsymmetric).
let Tf:=fresh in
assert (Tf:exists m, (BetS E m G /\ BetS F m C)) by (conclude lemma_diagonalsmeet);destruct Tf as [m];spliter.
assert (Col F C m) by ColR.
assert (Par F E C G) by (conclude_def PG ).
assert (nCol F E C) by (forward_using lemma_parallelNC).
assert (nCol F C E) by (forward_using lemma_parallelNC).
assert (TS E F C G) by (conclude_def TS ).
assert (ET A E C F E C) by (conclude axiom_ETsymmetric).
assert (ET A E B F E C) by (conclude axiom_ETtransitive).
assert (ET A E B F C E) by (forward_using axiom_ETpermutation).
assert (ET A E C F E C) by (conclude axiom_ETsymmetric).
assert (ET F C G F C E) by (conclude axiom_ETsymmetric).
assert (ET F C G F E C) by (forward_using axiom_ETpermutation).
assert (ET F E C F C G) by (conclude axiom_ETsymmetric).
assert (ET A E C F C G) by (conclude axiom_ETtransitive).
assert (EF A B E C F E C G) by (conclude axiom_paste3).
assert (CongA C E F C E F) by (conclude lemma_equalanglesreflexive).
assert ((eq E f \/ eq E F \/ eq f F \/ BetS f E F \/ BetS E f F \/ BetS E F f)) by (conclude_def Col ).
assert (neq F E) by (forward_using lemma_NCdistinct).
assert (neq E F) by (forward_using lemma_NCdistinct).
assert (Out E F f).
by cases on (eq E f \/ eq E F \/ eq f F \/ BetS f E F \/ BetS E f F \/ BetS E F f).
{
 assert (~ ~ Out E F f).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (~ ~ Out E F f).
  {
  intro.
  contradict.
  }
 close.
 }
{
 assert (Out E F F) by (conclude lemma_ray4).
 assert (Out E F f) by (conclude cn_equalitysub).
 close.
 }
{
 assert (~ ~ Out E F f).
  {
  intro.
  assert (Col E C E) by (conclude_def Col ).
  assert (nCol E C F) by (forward_using lemma_parallelNC).
  assert (TS F E C f) by (conclude_def TS ).
  assert (TS A E C F) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists j, (BetS A j F /\ Col E C j /\ nCol E C A)) by (conclude_def TS );destruct Tf as [j];spliter.
  assert (neq Q P) by (forward_using lemma_betweennotequal).
  assert (neq P Q) by (forward_using lemma_betweennotequal).
  assert (neq A F) by (forward_using lemma_betweennotequal).
  assert (Col P Q j) by ColR.
  assert (Meet P Q E C) by (conclude_def Meet ).
  assert (~ Meet P Q E C) by (conclude_def Par ).
  contradict.
  }
 close.
 }
{
 assert (Out E F f) by (conclude lemma_ray4).
 close.
 }
{
 assert (Out E F f) by (conclude lemma_ray4).
 close.
 }
assert (CongA C E F c E f) by (conclude lemma_equalangleshelper).
assert (CongA F E C f E c) by (perm_apply lemma_equalangleshelper).
assert (CongA F E C J D K) by (conclude lemma_equalanglestransitive).
assert (CongA C E F F E C) by (conclude lemma_ABCequalsCBA).
assert (CongA C E F J D K) by (conclude lemma_equalanglestransitive).
close.
Qed.

End Euclid.