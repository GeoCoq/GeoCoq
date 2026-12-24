Require Import GeoCoq.Main.Annexes.quadrilaterals_inter_dec.

Section UnitTests.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Goal forall A B I, A <> B -> midpoint I A B -> I <> A /\ I <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, B <> A -> midpoint I A B -> I <> A /\ I <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, I <> A -> midpoint I A B -> I <> B /\ A <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, I <> B -> midpoint I A B -> I <> A /\ A <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, A <> I -> midpoint I A B -> I <> B /\ A <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, B <> I -> midpoint I A B -> I <> A /\ A <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B I, A <> B -> midpoint I A B -> A <> I /\ I <> B.
Proof.
intros A B I H H0.
assert_diffs.
split; auto.
Qed.

Goal forall A B : Tpoint, A <> B -> B <> A -> True.
Proof.
intros A B H H0.
first [not_exist_hyp_comm A B | clear H].
first [not_exist_hyp_comm A B | clear H0].
not_exist_hyp_comm A B.
auto.
Qed.

Goal forall A B C,
  collinear A B C -> collinear A C B -> collinear B A C -> collinear B C A ->
  collinear C A B -> collinear C B A ->
  True.
Proof.
intros A B C H H0 H1 H2 H3 H4.
first [not_exist_hyp_perm_col A B C | clear H].
first [not_exist_hyp_perm_col A B C | clear H0].
first [not_exist_hyp_perm_col A B C | clear H1].
first [not_exist_hyp_perm_col A B C | clear H2].
first [not_exist_hyp_perm_col A B C | clear H3].
first [not_exist_hyp_perm_col A B C | clear H4].
not_exist_hyp_perm_col A B C.
auto.
Qed.

Goal forall A B C,
  ~ collinear A B C -> ~ collinear A C B -> ~ collinear B A C ->
  ~ collinear B C A -> ~ collinear C A B -> ~ collinear C B A ->
  True.
Proof.
intros A B C H H0 H1 H2 H3 H4.
first [not_exist_hyp_perm_ncol A B C | clear H].
first [not_exist_hyp_perm_ncol A B C | clear H0].
first [not_exist_hyp_perm_ncol A B C | clear H1].
first [not_exist_hyp_perm_ncol A B C | clear H2].
first [not_exist_hyp_perm_ncol A B C | clear H3].
first [not_exist_hyp_perm_ncol A B C | clear H4].
not_exist_hyp_perm_ncol A B C.
auto.
Qed.

Goal forall A B C Q,
  B <> A -> collinear A B C -> midpoint Q A C -> A <> C -> B <> C ->
  midpoint A B C ->
  Q <> C.
Proof.
intros A B C Q H H0 H1 H2 H3 H4.
assert_diffs.
assumption.
Qed.

Goal forall A B C, A <> B -> rightAngle A B C -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, B <> A -> rightAngle A B C -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, B <> C -> rightAngle A B C -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
auto.
Qed.

Goal forall A B C, C <> B -> rightAngle A B C -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
auto.
Qed.

Goal forall A B C D, perpendicular A B C D -> A <> B /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D, A <> B -> perpendicular A B C D -> A <> B /\ C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D, A <> B -> perpendicular B A C D -> A <> B /\ C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D, A <> B -> perpendicular B A D C -> A <> B /\ C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
split; intuition.
Qed.

Goal forall A B C D,
  A <> B -> C <> D -> perpendicular B A D C ->
  A <> B /\ C <> D.
Proof.
intros A B C D H H0 H1.
assert_diffs.
split; intuition.
Qed.

Goal forall A B C D, D <> C -> perpendicular B A D C -> A <> B /\ C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
split; intuition.
Qed.

Goal forall X A B C D, perpendicularAt X A B C D -> A <> B /\ C <> D.
Proof.
intros X A B C D H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D, parallel A B C D -> A <> B /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D, parallelNonReflexive A B C D -> A <> B /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C, onRay A B C -> B <> A /\ C <> A.
Proof.
intros A B C H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C, onRay A B C -> collinear B A C.
Proof.
intros A B C H.
assert_cols.
Col.
Qed.

Goal forall A B C D, ~ collinear A B C -> ~ collinear A B D -> A <> D.
Proof.
intros A B C D H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D I, midpoint I A B -> parallel A B C D -> I <> A.
Proof.
intros A B C D I H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C D I, midpoint I A B -> parallel A I C D -> B <> A.
Proof.
intros A B C D I H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D, congruent A B C D -> C <> D -> A <> B.
Proof.
intros A B C D H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D, congruent A B C D -> D <> C -> A <> B.
Proof.
intros A B C D H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D, congruent A B C D -> A <> B -> C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D, congruent A B C D -> B <> A -> C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
intuition.
Qed.

Goal forall A B C D E,
  ~ collinear A B C -> ~ collinear B D E -> A <> B -> collinear A B D ->
  collinear A B E ->
  collinear A B C.
Proof.
intros A B C D E H H0 H1 H2 H3.
search_contradiction.
Qed.
(*
Goal forall A B C D E,
  ~ collinear A B C -> ~ collinear B D E -> A <> B -> collinear A B D ->
  collinear A B E ->
  C <> D.
Proof.
intros.
assert_diffs.
assert_all_diffs_by_contradiction'.
finish.
Qed.
*)

Goal forall A B C D X, Inter A B C D X -> A <> B /\ C <> D.
Proof.
intros A B C D X H.
assert_diffs.
split; auto.
Qed.

Goal forall A B C D,
  parallelNonReflexive A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
repeat split; auto.
Qed.

Goal forall A B C,
  (A <> B -> B <> C -> A <> C -> collinear A B C) ->
  collinear A B C.
Proof.
intros A B C H.
assert_diffs_by_cases.
intuition.
Qed.
(*
Goal forall A B C D I,
  I <> A -> I <> B -> I <> C -> I <> D -> collinear I A B -> collinear I C D ->
  ~ collinear A B C ->
  ~ collinear A B D.
Proof.
intros.
assert_diffs.
assert_all_not_cols_by_contradiction.
finish.
Qed.

Goal forall A B C D I,
  I <> A -> I <> B -> I <> C -> I <> D -> collinear I A B -> collinear I C D ->
  ~ collinear A B C ->
  A <> D.
Proof.
intros.
assert_diffs.
assert_all_diffs_by_contradiction'.
finish.
Qed.
*)

Goal forall A B C, midpoint A B C -> congruent A B C A.
Proof.
intros.
assert_congs_perm.
finish.
Qed.

Goal forall A B C, betweenNonStrict A B C -> A <> B -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, betweenNonStrict A B C -> B <> A -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, betweenNonStrict A B C -> B <> C -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, betweenNonStrict A B C -> C <> B -> A <> C.
Proof.
intros A B C H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C, ~ betweenNonStrict A B C -> A <> B /\ B <> C.
Proof.
intros A B C H.
assert_diffs.
split; assumption.
Qed.

Goal forall A B C D,
  oppositeSides A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof.
intros A B C D H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D,
  sameSide A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D.
Proof.
intros A B C D H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D,
  parallelogramNdg A B C D ->
  A <> B /\ B <> C /\ C <> D /\ D <> A /\ A <> C /\ B <> D.
Proof.
intros A B C D H.
assert_diffs.
repeat split; assumption.
Qed.

Goal forall A B C D, A <> B -> lessEqual A B C D -> C <> D.
Proof.
intros A B C D H H0.
assert_diffs.
assumption.
Qed.

Goal forall A B C D, lessThan A B C D -> C <> D.
Proof.
intros A B C D H.
assert_diffs.
assumption.
Qed.

Goal forall A B C, betweenNonStrict A B C -> betweenNonStrict B A C -> A = B.
Proof.
intros A B C H H0.
treat_equalities.
trivial.
Qed.

Goal forall A B C, betweenNonStrict A B C -> betweenNonStrict A C B -> B = C.
Proof.
intros A B C H H0.
treat_equalities.
trivial.
Qed.

Goal forall A B C, betweenNonStrict A B C -> betweenNonStrict C A B -> A = B.
Proof.
intros A B C H H0.
treat_equalities.
trivial.
Qed.

Goal forall A B C, betweenNonStrict A B C -> betweenNonStrict B C A -> B = C.
Proof.
intros A B C H H0.
treat_equalities.
trivial.
Qed.

Goal forall A B X Y,
  oppositeSides A B X Y ->
  ~ collinear A B X /\ ~ collinear A B Y.
Proof.
intros A B X Y H.
assert_ncols.
split; assumption.
Qed.

Goal forall A B X Y, sameSide A B X Y -> ~ collinear A B X /\ ~ collinear A B Y.
Proof.
intros A B X Y H.
assert_ncols.
split; assumption.
Qed.

Goal forall A B C D,
  ~ Coplanar A B C D ->
  ~ collinear A B C /\ ~ collinear A B D /\ ~ collinear A C D /\
  ~ collinear B C D.
Proof.
intros A B C D H.
assert_ncols.
repeat split; assumption.
Qed.

Goal forall A B C D,
  parallelNonReflexive A B C D ->
  ~ collinear A B C /\ ~ collinear B C D /\ ~ collinear C D A /\
  ~ collinear A B D.
Proof.
intros A B C D H.
assert_ncols.
repeat split; assumption.
Qed.

Goal forall A B C D,
  parallelogramNdg A B C D ->
  ~ collinear A B C /\ ~ collinear B C D /\ ~ collinear C D A /\
  ~ collinear A B D.
Proof.
intros A B C D H.
assert_ncols.
repeat split; assumption.
Qed.

Goal forall A B C D,
  collinear A B C \/ collinear A B D \/ collinear A C D \/ collinear B C D ->
  Coplanar A B C D.
Proof.
intros A B C D [|[|[|]]];
Cop.
Qed.

End UnitTests.

Section UnitTestsEucl.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Goal forall A B C D, parallelogram A B C D -> congruent A B C D.
Proof.
intros A B C D H.
assert_congs_perm.
finish.
Qed.

End UnitTestsEucl.