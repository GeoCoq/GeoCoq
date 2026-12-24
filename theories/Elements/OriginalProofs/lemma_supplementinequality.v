Require Export GeoCoq.Elements.OriginalProofs.lemma_supplements.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesreflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleorderrespectscongruence.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleorderrespectscongruence2.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_supplementinequality : 
   forall A B C D F a b c d f, 
   Supp A B C D F -> Supp a b c d f -> LtA a b c A B C ->
   LtA D B F d b f.
Proof.
intros A B C D F a b c d f H H0 H1.
let Tf:=fresh in
assert (Tf:exists P Q R, (BetS P R Q /\ Out B A P /\ Out B C Q /\ CongA a b c A B R)) by (conclude_def LtA );destruct Tf as [P[Q[R]]];spliter.
assert (nCol A B R) by (conclude lemma_equalanglesNC).
assert ((Out B C D /\ BetS A B F)) by (conclude_def Supp );split_hyps.
assert ((BetS B P A \/ eq A P \/ BetS B A P)) by (conclude lemma_ray1).
assert (BetS F B P).
by cases on (BetS B P A \/ eq A P \/ BetS B A P).
{
 assert (BetS F B P) by (conclude axiom_innertransitivity).
 close.
 }
{
 assert (BetS F B P) by (conclude cn_equalitysub).
 close.
 }
{
 assert (BetS F B P) by (conclude lemma_3_7b).
 close.
 }
(** cases *)
assert (~ Col F P Q).
 {
 intro.
 assert (Col B A P) by (conclude lemma_rayimpliescollinear).
 assert (Col A B R) by ColR.
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS F M R /\ BetS Q M B)) by (conclude postulate_Pasch_inner);destruct Tf as [M];spliter.
assert (~ eq B R).
 {
 intro.
 contradict.
 }
assert (Out B R R) by (conclude lemma_ray4).
assert (Supp A B R R F) by (conclude_def Supp ).
assert (CongA R B F d b f) by (conclude lemma_supplements).
assert_diffs.
assert (Out B F F) by (conclude lemma_ray4).
assert (nCol R B F) by (conclude lemma_equalanglesNC).
assert (~ Col F B Q).
 {
 intro.
 assert (Col R B F) by ColR.
 contradict.
 }
assert (CongA F B Q F B Q) by (conclude lemma_equalanglesreflexive).
assert (Out B M Q) by (conclude lemma_ray4).
assert (Out B Q M) by (conclude lemma_ray5).
assert (CongA F B Q F B M) by (conclude lemma_equalangleshelper).
assert (LtA F B Q F B R) by (conclude_def LtA ).
assert (LtA F B Q f b d) by (conclude lemma_angleorderrespectscongruence).
assert (Out B Q D) by (conclude lemma_ray3).
assert (CongA F B Q F B D) by (conclude lemma_equalangleshelper).
assert (~ Col F B D).
 {
 intro.
 assert (Col B Q D) by (conclude lemma_rayimpliescollinear).
 assert (Col F B Q) by ColR.
 contradict.
 }
assert (CongA F B D D B F) by (conclude lemma_ABCequalsCBA).
assert (CongA D B F F B Q) by (perm_apply lemma_equalanglestransitive).
assert (LtA D B F f b d) by (conclude lemma_angleorderrespectscongruence2).
assert (nCol f b d) by (conclude lemma_equalanglesNC).
assert (~ Col d b f).
 {
 intro.
 contradict.
 }
assert (CongA d b f f b d) by (conclude lemma_ABCequalsCBA).
assert (LtA D B F d b f) by (conclude lemma_angleorderrespectscongruence).
close.
Qed.

End Euclid.


