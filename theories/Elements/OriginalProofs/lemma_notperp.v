Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidereflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_sameside2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.proposition_12.
Require Export GeoCoq.Elements.OriginalProofs.lemma_8_7.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_notperp : 
   forall A B C P, 
   BetS A C B -> nCol A B P ->
   exists X, nCol A B X /\ OS X P A B /\ ~ Per A C X.
Proof.
intros A B C P H H0.
assert (~ eq C P).
 {
 intro.
 assert (nCol A B C) by (conclude cn_equalitysub).
 assert (Col A C B) by (conclude_def Col ).
 contradict.
 }
let Tf:=fresh in
assert_diffs.
assert (Tf:exists Q, (BetS B C Q /\ Cong C Q C P)) by (conclude lemma_extension);destruct Tf as [Q];spliter.
assert (~ eq P Q).
 {
 intro.
 assert (Col B C Q) by (conclude_def Col ).
 assert (Col B C P) by (conclude cn_equalitysub).
 assert (Col A C B) by (conclude_def Col ).
 assert (Col B A P) by (conclude lemma_collinear4).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists M, (BetS P M Q /\ Cong M P M Q)) by (conclude proposition_10);destruct Tf as [M];spliter.
assert (Col A C B) by (conclude_def Col ).
assert (Col C B Q) by (conclude_def Col ).
assert (Col B A Q) by (conclude lemma_collinear4).
assert (OS P P A B) by (conclude lemma_samesidereflexive).
assert (Out Q P M) by (conclude lemma_ray4).
assert (OS P M A B) by (conclude lemma_sameside2).
assert (~ Col A B M).
 {
 intro.
 assert (Col B M Q) by (conclude lemma_collinear4).
 assert (Col P M Q) by (conclude_def Col ).
 assert_diffs.
 assert (Col Q B P) by (perm_apply lemma_collinear4).
 assert (Col B P A) by (conclude lemma_collinear4).
 contradict.
 }
let Tf:=fresh in
assert (Tf:exists R, Perp_at M R A B R) by (conclude proposition_12);destruct Tf as [R];spliter.
let Tf:=fresh in
assert (Tf:exists E, (Col M R R /\ Col A B R /\ Col A B E /\ Per E R M)) by (conclude_def Perp_at );destruct Tf as [E];spliter.
assert (~ eq M R).
 {
 intro.
 assert (Col A B M) by (conclude cn_equalitysub).
 contradict.
 }
assert (~ Per A C M).
 {
 intro.
 assert (~ neq R C).
  {
  intro.
  assert (Col A C R) by (conclude lemma_collinear4).
  assert (Per R C M) by (conclude lemma_collinearright).
  assert (~ Per M R C) by (conclude lemma_8_7).
  assert (Col B C R) by (conclude lemma_collinear4).
  assert (Col B C E) by (conclude lemma_collinear4).
  assert (Col C R E) by (conclude lemma_collinear4).
  assert (Per M R C) by (perm_apply lemma_collinearright).
  contradict.
  }
 assert (~ eq M C).
  {
  intro.
  assert (Col A B M) by (conclude cn_equalitysub).
  contradict.
  }
 assert (Per Q M C) by (conclude_def Per ).
 assert_diffs.
 assert (neq Q R) by (conclude cn_equalitysub).
 assert (Col B C Q) by (conclude_def Col ).
 assert (Col B E R) by (conclude lemma_collinear4).
 assert (Col B E Q) by (conclude lemma_collinear4).
 assert (~ neq B E).
  {
  intro.
  assert (Col E R Q) by (conclude lemma_collinear4).
  assert (Per Q R M) by (conclude lemma_collinearright).
  assert (Per Q C M) by (conclude cn_equalitysub).
  assert (~ Per Q M C) by (conclude lemma_8_7).
  contradict.
  }
 assert (Col A E R) by (conclude cn_equalitysub).
 assert (Col A B Q) by (Perm).
 assert (Col A E Q) by (conclude cn_equalitysub).
 assert (neq A E) by (conclude cn_equalitysub).
 assert (Col E R Q) by (conclude lemma_collinear4).
 assert (Per Q R M) by (conclude lemma_collinearright).
 assert (Per Q C M) by (conclude cn_equalitysub).
 assert (~ Per Q M C) by (conclude lemma_8_7).
 contradict.
 }
exists M;close.
Qed.

End Euclid.


