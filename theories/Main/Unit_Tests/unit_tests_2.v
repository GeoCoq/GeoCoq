Require Import GeoCoq.Main.Annexes.suma.

Section UnitTests.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Goal forall A B C D E F G H : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G ->
  True.
Proof.
intros A B C D E F G H H0 H1 H2 H3 H4 H5 H6 H7.
first [not_exist_hyp4 A B C D E F G H | clear H0].
first [not_exist_hyp4 A B C D E F G H | clear H1].
not_exist_hyp4 A B C D E F G H.
auto.
Qed.

Goal forall A B C D E F G H : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G ->
  True.
Proof.
intros A B C D E F G H H0 H1 H2 H3 H4 H5 H6 H7.
first [not_exist_hyp4 A B C D E F G H | clear H2].
first [not_exist_hyp4 A B C D E F G H | clear H3].
not_exist_hyp4 A B C D E F G H.
auto.
Qed.

Goal forall A B C D E F G H : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G ->
  True.
Proof.
intros A B C D E F G H H0 H1 H2 H3 H4 H5 H6 H7.
first [not_exist_hyp4 A B C D E F G H | clear H4].
first [not_exist_hyp4 A B C D E F G H | clear H5].
not_exist_hyp4 A B C D E F G H.
auto.
Qed.

Goal forall A B C D E F G H : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G ->
  True.
Proof.
intros A B C D E F G H H0 H1 H2 H3 H4 H5 H6 H7.
first [not_exist_hyp4 A B C D E F G H | clear H6].
first [not_exist_hyp4 A B C D E F G H | clear H7].
not_exist_hyp4 A B C D E F G H.
auto.
Qed.

Goal forall A B C D E F,
  congruentAngles A B C D E F ->
  A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C P, insideAngle P A B C -> A <> B /\ C <> B /\ P <> B.
Proof.
intros A B C P H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F,
  lessEqualAngles A B C D E F ->
  A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F,
  lessThanAngles A B C D E F ->
  A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C, acute A B C -> A <> B /\ C <> B.
Proof.
intros A B C H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C, obtuse A B C -> A <> B /\ C <> B.
Proof.
intros A B C H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F,
  supplementary A B C D E F ->
  A <> B /\ B <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H0].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H1].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H2].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H3].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H4].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H5].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H6].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H7].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H8].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H9].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I J K L : Tpoint,
  A <> B -> B <> A -> C <> D -> D <> C -> E <> F -> F <> E -> G <> H ->
  H <> G -> I <> J -> J <> I -> K <> L -> L <> K ->
  True.
Proof.
intros A B C D E F G H I J K L H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
first [not_exist_hyp6 A B C D E F G H I J K L | clear H10].
first [not_exist_hyp6 A B C D E F G H I J K L | clear H11].
not_exist_hyp6 A B C D E F G H I J K L.
auto.
Qed.

Goal forall A B C D E F G H I,
  sumAngles A B C D E F G H I ->
  A <> B /\ B <> C /\ D <> E /\ E <> F /\ G <> H /\ H <> I.
Proof.
intros A B C D E F G H I H0.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  A <> B /\ B <> C /\ A <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  A <> B /\ B <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D,
  ~ Coplanar A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C U V X,
  Orth_at X A B C U V ->
  A <> B /\ B <> C /\ A <> C /\ U <> V.
Proof.
intros A B C U V X H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C U V, Orth A B C U V -> A <> B /\ B <> C /\ A <> C /\ U <> V.
Proof.
intros A B C U V H.
assert_diffs.
repeat split; assumption.
Qed.

End UnitTests.