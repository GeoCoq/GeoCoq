Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {Ax1 : euclidean_neutral_ruler_compass EN}.

Lemma lemma_oppositesidesymmetric : 
   forall A B P Q, 
   TS P A B Q ->
   TS Q A B P.
Proof.
intros A B P Q H.
let Tf:=fresh in
assert (Tf:exists R, (BetS P R Q /\ Col A B R /\ nCol A B P)) by (conclude_def TS );destruct Tf as [R];spliter.
assert (~ eq A B).
 {
 intro.
 assert (Col A B P) by (conclude_def Col ).
 contradict.
 }
assert (~ Col A B Q).
 {
 intro.
 assert (Col P R Q) by (conclude_def Col ).
 assert (Col B Q R) by (conclude lemma_collinear4).
 assert_diffs.
 assert (Col R B P) by (conclude lemma_collinear4).
 assert (Col A P B).
 by cases on (eq R B \/ neq R B).
 {
  assert (Col P B Q) by (conclude cn_equalitysub).
  assert (neq B Q) by (conclude cn_equalitysub).
  assert (Col Q P A) by (conclude lemma_collinear4).
  assert (Col P A B) by (conclude lemma_collinear4).
  close.
  }
 {
  assert (Col B P A) by (conclude lemma_collinear4).
  close.
  }
(** cases *)
 contradict.
 }
assert (TS Q A B P) by (conclude_def TS ).
close.
Qed.

End Euclid.

#[global]
Hint Resolve lemma_oppositesidesymmetric : perm.
