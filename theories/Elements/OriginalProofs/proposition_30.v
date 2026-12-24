Require Export GeoCoq.Elements.OriginalProofs.lemma_30helper.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crossimpliesopposite.
Require Export GeoCoq.Elements.OriginalProofs.proposition_30A.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN  : euclidean_neutral}
        {ERC : euclidean_neutral_ruler_compass EN}
        {Ax  : euclidean_euclidean ERC}.

Lemma parnotmeet: forall A B C D,
 Par A B C D -> ~ Meet A B C D.
Proof.
intros A B C D H.
conclude_def Par.
Qed.

Lemma proposition_30 : 
   forall A B C D E F G H K, 
   Par A B E F -> Par C D E F -> BetS G H K -> Col A B G -> Col E F H -> Col C D K -> neq A G -> neq E H -> neq C K ->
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
assert (neq C D) by (forward_using lemma_NCdistinct).
assert (Col A G b) by (conclude_def Col ).
assert (Col A b B) by (conclude lemma_collinear4).
assert (neq A b) by (forward_using lemma_betweennotequal).
assert_diffs.
assert (Par E F b A) by (conclude lemma_collinearparallel).
assert (Col E H f) by (conclude_def Col ).
assert (Col E f F) by (conclude lemma_collinear4).
assert (neq E f) by (forward_using lemma_betweennotequal).
assert (Par A b f E) by (conclude lemma_collinearparallel).
assert (Par A b E f) by (Perm).
assert (Col C K d) by (conclude_def Col ).
assert (Col C d D) by (conclude lemma_collinear4).
assert (neq C d) by (forward_using lemma_betweennotequal).
assert (Par E F d C) by (conclude lemma_collinearparallel).
assert (Par C d f E) by (conclude lemma_collinearparallel).
assert (Par C d E f) by (Perm).
assert (Col E H H) by (conclude_def Col ).
assert (Par A b H E) by (conclude lemma_collinearparallel).
assert (Par E H G A) by (conclude lemma_collinearparallel).
assert (Par C d H E) by (conclude lemma_collinearparallel).
assert (Col C K d) by (conclude_def Col ).
assert (neq C K) by (forward_using lemma_betweennotequal).
assert (Par H E K C) by (conclude lemma_collinearparallel).
assert (TP E H C K) by (conclude lemma_paralleldef2B).
assert (OS C K E H) by (conclude_def TP ).
assert (nCol E H K) by (forward_using lemma_parallelNC).
assert (TS K E H G) by (conclude_def TS ).
assert (TS C E H G) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists Q, (BetS C Q G /\ Col E H Q /\ nCol E H C)) by (conclude_def TS );destruct Tf as [Q];spliter.
assert (TP E f C d) by (conclude lemma_paralleldef2B).
assert (OS C d E f) by (conclude_def TP ).
assert (Col E H f) by (conclude_def Col ).
assert (Col E f Q) by (conclude lemma_collinear4).
assert (nCol C E f) by (forward_using lemma_parallelNC).
assert (TS C E f G) by (conclude_def TS ).
assert (TS d E f G) by (conclude lemma_planeseparation).
let Tf:=fresh in
assert (Tf:exists P, (BetS d P G /\ Col E f P /\ nCol E f d)) by (conclude_def TS );destruct Tf as [P];spliter.
assert (~ ~ (CR A f G H \/ CR A E G H)).
 {
 intro.
 assert (CR A E G H) by (conclude lemma_30helper).
 contradict.
 }
assert (~ ~ (CR C f K H \/ CR C E K H)).
 {
 intro.
 assert (CR C E K H) by (conclude lemma_30helper).
 contradict.
 }
assert (Par A B H E) by (conclude lemma_collinearparallel).
assert (Par E H G A) by (conclude lemma_collinearparallel).
assert (nCol A G H) by (forward_using lemma_parallelNC).
assert (Par C D H E) by (conclude lemma_collinearparallel).
assert (Par E H K C) by (conclude lemma_collinearparallel).
assert (nCol C K H) by (forward_using lemma_parallelNC).
assert (nCol E H K) by (forward_using lemma_parallelNC).
assert (Col E H f) by (conclude_def Col ).
assert (neq H f) by (forward_using lemma_betweennotequal).
assert (Col E H H) by (conclude_def Col ).
assert (nCol f H K) by (conclude lemma_NChelper).
assert (Col K H H) by (conclude_def Col ).
assert (Par A b C d).
by cases on (CR A f G H \/ CR A E G H).
{
 assert (TS A G H f) by (forward_using lemma_crossimpliesopposite).
 assert (Par A b C d).
 by cases on (CR C f K H \/ CR C E K H).
 {
  assert (TS f H K C) by (forward_using lemma_crossimpliesopposite).
  assert (Par A b C d)
   by (apply (proposition_30A _ _ _ _ E f G H K);Perm).
  close.
  }
 {
  let Tf:=fresh in
  assert (Tf:exists M, (BetS C M E /\ BetS K M H)) by (conclude_def CR );destruct Tf as [M];spliter.
  assert (Col K M H) by (conclude_def Col ).
  assert (OS f C K H) by (conclude_def OS ).
  assert (Col K H K) by (conclude_def Col ).
  assert (TS C K H d) by (conclude_def TS ).
  assert (TS f K H d) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists m, (BetS f m d /\ Col K H m /\ nCol K H f)) by (conclude_def TS );destruct Tf as [m];spliter.
  assert (Par f E C d) by (Perm).
  assert (~ Meet f E C d) by (auto using parnotmeet).
  assert (neq f E) by (forward_using lemma_betweennotequal).
  assert (neq K d) by (forward_using lemma_betweennotequal).
  assert (BetS H m K) by (conclude lemma_collinearbetween).
  assert (CR d f K H) by (conclude_def CR ).
  assert (Col C K d) by (conclude_def Col ).
  assert (Col C K K) by (conclude_def Col ).
  assert (nCol d K H) by (conclude lemma_NChelper).
  assert (TS d H K f) by (forward_using lemma_crossimpliesopposite).
  assert (Par A b d C) by (eapply proposition_30A; perm_atom_rare; perm_atom).
  close.
  }
(** cases *)
 close.
 }
{
 assert (Par A b C d).
 by cases on (CR C f K H \/ CR C E K H).
 {
  let Tf:=fresh in
  assert (Tf:exists M, (BetS C M f /\ BetS K M H)) by (conclude_def CR );destruct Tf as [M];spliter.
  assert (Col K M H) by (conclude_def Col ).
  assert (OS E C K H) by (conclude_def OS ).
  assert (Col K H K) by (conclude_def Col ).
  assert (TS C K H d) by (conclude_def TS ).
  assert (TS E K H d) by (conclude lemma_planeseparation).
  let Tf:=fresh in
  assert (Tf:exists m, (BetS E m d /\ Col K H m /\ nCol K H E)) by (conclude_def TS );destruct Tf as [m];spliter.
  assert (Par E f C d) by (Perm).
  assert (~ Meet E f C d) by (auto using parnotmeet).
  assert (BetS H m K) by (conclude lemma_collinearbetween).
  assert (CR d E K H) by (conclude_def CR ).
  assert (Col C K d) by (conclude_def Col ).
  assert (Col C K K) by (conclude_def Col ).
  assert (nCol d K H) by (conclude lemma_NChelper).
  assert (TS E H K d) by (forward_using lemma_crossimpliesopposite).
  assert (TS A G H E) by (forward_using lemma_crossimpliesopposite).
  assert (Par A b d C) by (conclude proposition_30A).
  close.
  }
 {
  assert (TS C H K E) by (forward_using lemma_crossimpliesopposite).
  assert (TS A G H E) by (forward_using lemma_crossimpliesopposite).
  assert (Par A b C d) by (eapply proposition_30A; perm_atom_rare; perm_atom).
  close.
  }
(** cases *)
 close.
 }
(** cases *)
assert (Par A b D C) by (conclude lemma_collinearparallel).
assert (nCol A B E) by (forward_using lemma_parallelNC).
assert (Par C D B A) by (conclude lemma_collinearparallel).
close.
Qed.

End Euclid.


