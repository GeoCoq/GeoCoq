Require Export GeoCoq.Elements.OriginalProofs.lemma_30helper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crossimpliesopposite.
Require Export GeoCoq.Elements.OriginalProofs.proposition_30B.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinearparallel2.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelsymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Export GeoCoq.Elements.OriginalProofs.lemma_parallelNC.
Require Export GeoCoq.Elements.OriginalProofs.lemma_NCorder.
Require Export GeoCoq.Elements.OriginalProofs.lemma_samesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_planeseparation.
Require Export GeoCoq.Elements.OriginalProofs.lemma_oppositesidesymmetric.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma lemma_TSchoice :
   forall A G H E b f,
   Par A b E f -> BetS A G b -> BetS E H f ->
   TS A G H f \/ TS b G H f.
Proof.
intros A G H E b f H0 H1 H2.
assert (Col A G b) by (conclude_def Col ).
assert (Col A b A) by (conclude_def Col ).
assert (Col E H f) by (conclude_def Col ).
assert (Col E f E) by (conclude_def Col ).
assert (Col E f f) by (conclude_def Col ).
assert (neq f H) by (forward_using lemma_betweennotequal).
assert_diffs.
assert (Par E f A G) by (conclude lemma_collinearparallel2).
assert (Par A G E H) by (conclude lemma_collinearparallel2).
assert_diffs.
assert_diffs.
assert (Par A G f H) by (conclude lemma_collinearparallel2).
assert (nCol G H f) by (forward_using lemma_parallelNC).
assert (nCol G H A) by (forward_using lemma_parallelNC).
assert (~ ~ (CR A f G H \/ CR A E G H)).
 {
 intro.
 assert (CR A E G H) by (conclude lemma_30helper).
 contradict.
 }
by cases on (CR A f G H \/ CR A E G H).
{
 assert (TS A G H f) by (forward_using lemma_crossimpliesopposite).
 left.
 close.
 }
{
 assert (TS A G H E) by (forward_using lemma_crossimpliesopposite).
 assert (Col G H H) by (conclude_def Col ).
 assert (TS f G H E) by (conclude_def TS ).
 let Tf:=fresh in
 assert (Tf:exists U, (BetS A U E /\ Col G H U /\ nCol G H A)) by (conclude_def TS );destruct Tf as [U];spliter.
 let Tf:=fresh in
 assert (Tf:exists V, (BetS f V E /\ Col G H V /\ nCol G H f)) by (conclude_def TS );destruct Tf as [V];spliter.
 assert (OS A f G H) by (conclude_def OS ).
 assert (Col G H G) by (conclude_def Col ).
 assert (TS A G H b) by (conclude_def TS ).
 assert (TS f G H b) by (conclude lemma_planeseparation).
 right.
 close.
 }
Qed.

Lemma lemma_paralleltransitiveouter :
   forall A B C D E F G H K,
   Par A B E F -> Par C D E F -> BetS G K H -> Col A B G -> Col E F H -> Col C D K ->
   neq A G -> neq E H -> neq C K ->
   Par A B C D.
Proof.
intros A B C D E F G H K H0 H1 H2 H3 H4 H5 H6 H7 H8.
let Tf:=fresh in
assert (Tf:exists b, (BetS A G b /\ Cong G b A G)) by (conclude lemma_extension);destruct Tf as [b];spliter.
let Tf:=fresh in
assert (Tf:exists f, (BetS E H f /\ Cong H f E H)) by (conclude lemma_extension);destruct Tf as [f];spliter.
let Tf:=fresh in
assert (Tf:exists d, (BetS C K d /\ Cong K d C K)) by (conclude lemma_extension);destruct Tf as [d];spliter.
assert (nCol C D E) by (forward_using lemma_parallelNC).
assert (Col B A b) by ColR.
assert_diffs.
assert (Par E F b A) by (conclude lemma_collinearparallel).
assert (Col F E f) by ColR.
assert (Par A b f E) by (conclude lemma_collinearparallel).
assert (Col C K d) by (conclude_def Col ).
assert (Col D C d) by ColR.
assert (Par E F d C) by (conclude lemma_collinearparallel).
assert (Par C d f E) by (conclude lemma_collinearparallel).
assert (TS A G H f \/ TS b G H f) by (conclude lemma_TSchoice).
assert (TS C K H f \/ TS d K H f) by (conclude lemma_TSchoice).
assert (Par A b C d).
by cases on (TS A G H f \/ TS b G H f).
{
 by cases on (TS C K H f \/ TS d K H f).
 {
  assert (Par A b C d) by (conclude proposition_30B).
  close.
  }
 {
  assert (Par A b d C) by (conclude proposition_30B).
  close.
  }
 }
{
 by cases on (TS C K H f \/ TS d K H f).
 {
  assert (Par b A C d) by (conclude proposition_30B).
  close.
  }
 {
  assert (Par b A d C) by (conclude proposition_30B).
  close.
  }
 }
assert (Par A b D C) by (conclude lemma_collinearparallel).
assert (nCol A B E) by (forward_using lemma_parallelNC).
assert (Par C D B A) by (conclude lemma_collinearparallel).
close.
Qed.

End Euclid.