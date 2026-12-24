Require Export GeoCoq.Axioms.Definitions.
Require Export GeoCoq.Axioms.finish.

Section T1_1.

Context {Tn: Tarski_neutral}.

Lemma cong_reflexivity : forall A B,
  congruent A B A B.
Proof.
intros A B; assert (H := cong_pseudo_reflexivity B A).
exact (cong_inner_transitivity B A A B A B H H).
Qed.

Lemma cong_symmetry : forall A B C D,
  congruent A B C D -> congruent C D A B.
Proof.
intros A B C D HC.
exact (cong_inner_transitivity A B C D A B HC (cong_reflexivity A B)).
Qed.

Lemma cong_transitivity : forall A B C D E F,
  congruent A B C D -> congruent C D E F -> congruent A B E F.
Proof.
intros A B C D E F HC1 HC2.
exact (cong_inner_transitivity C D A B E F (cong_symmetry A B C D HC1) HC2).
Qed.

Lemma cong_left_commutativity : forall A B C D,
  congruent A B C D -> congruent B A C D.
Proof.
intros A B C D HC.
exact (cong_transitivity B A A B C D (cong_pseudo_reflexivity B A) HC).
Qed.

Lemma cong_right_commutativity : forall A B C D,
  congruent A B C D -> congruent A B D C.
Proof.
intros A B C D HC.
exact (cong_transitivity A B C D D C HC (cong_pseudo_reflexivity C D)).
Qed.

Lemma cong_3421 : forall A B C D,
  congruent A B C D -> congruent C D B A.
Proof.
intros A B C D HC; apply cong_right_commutativity, cong_symmetry; exact HC.
Qed.

Lemma cong_4312 : forall A B C D,
  congruent A B C D -> congruent D C A B.
Proof.
intros A B C D HC; apply cong_symmetry, cong_right_commutativity; exact HC.
Qed.

Lemma cong_4321 : forall A B C D,
  congruent A B C D -> congruent D C B A.
Proof.
intros A B C D HC; apply cong_right_commutativity.
apply cong_symmetry, cong_right_commutativity; exact HC.
Qed.

Lemma cong_trivial_identity : forall A B,
  congruent A A B B.
Proof.
intros A B; destruct (segment_construction B A B B) as [E [HB HC]].
cut (A = E); [intro; subst E; exact HC|exact (cong_identity A E B HC)].
Qed.

Lemma cong_reverse_identity : forall A C D,
  congruent A A C D -> C = D.
Proof.
intros A C D HC; exact (cong_identity C D A (cong_symmetry A A C D HC)).
Qed.

Lemma cong_commutativity : forall A B C D,
  congruent A B C D -> congruent B A D C.
Proof.
intros A B C D HC; apply cong_left_commutativity, cong_right_commutativity.
exact HC.
Qed.

Lemma five_segment_with_def : forall A B C D A' B' C' D',
  OFSC A B C D A' B' C' D' -> A <> B -> congruent C D C' D'.
Proof.
intros A B C D A' B' C' D' [HB1 [HB2 [HC1 [HC2 [HC3 HC4]]]]].
apply (five_segment A A' B B'); assumption.
Qed.

Lemma cong_3_sym : forall A B C A' B' C',
  congruentTriangles A B C A' B' C' -> congruentTriangles A' B' C' A B C.
Proof.
intros A B C A' B' C' [HC1 [HC2 HC3]].
split; [|split]; apply cong_symmetry; assumption.
Qed.

Lemma cong_3_swap : forall A B C A' B' C',
  congruentTriangles A B C A' B' C' -> congruentTriangles B A C B' A' C'.
Proof.
intros A B C A' B' C' [HC1 [HC2 HC3]].
split; [apply cong_commutativity, HC1|split; assumption].
Qed.

Lemma cong_3_swap_2 : forall A B C A' B' C',
  congruentTriangles A B C A' B' C' -> congruentTriangles A C B A' C' B'.
Proof.
intros A B C A' B' C' [HC1 [HC2 HC3]].
split; [exact HC2|split; [exact HC1|apply cong_commutativity, HC3]].
Qed.

Lemma cong3_transitivity : forall A0 B0 C0 A1 B1 C1 A2 B2 C2,
  congruentTriangles A0 B0 C0 A1 B1 C1 ->
  congruentTriangles A1 B1 C1 A2 B2 C2 ->
  congruentTriangles A0 B0 C0 A2 B2 C2.
Proof.
intros A0 B0 C0 A1 B1 C1 A2 B2 C2 [HC1 [HC2 HC3]] [HC4 [HC5 HC6]].
split; [|split];
[apply cong_transitivity with A1 B1|apply cong_transitivity with A1 C1|
 apply cong_transitivity with B1 C1]; assumption.
Qed.

End T1_1.

Section T1_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma eq_dec_points : forall A B : Tpoint,
  A = B \/ ~ A=B.
Proof. exact point_equality_decidability. Qed.

Lemma l2_11 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent A B A' B' -> congruent B C B' C' ->
  congruent A C A' C'.
Proof.
intros A B C A' B' C' HB1 HB2 HC1 HC2; elim (eq_dec_points A B).
- intro H; subst B.
  assert (A' = B') by (apply (cong_identity A' B' A), cong_symmetry, HC1).
  subst; assumption.
- intro HAB; apply cong_commutativity.
  apply (five_segment A A' B B' C C' A A'); try assumption;
  [apply cong_trivial_identity|apply cong_commutativity, HC1].
Qed.

Lemma construction_uniqueness : forall Q A B C X Y,
  Q <> A ->
  betweenNonStrict Q A X -> congruent A X B C ->
  betweenNonStrict Q A Y -> congruent A Y B C ->
  X = Y.
Proof.
intros Q A B C X Y HQA HB1 HC1 HB2 HC2.
assert (HC3 : congruent A X A Y)
  by (apply cong_transitivity with B C; [exact HC1|apply cong_symmetry, HC2]).
assert (HC4 : congruent Q X Q Y)
  by (apply (l2_11 Q A X Q A Y); try apply cong_reflexivity; assumption).
apply (cong_reverse_identity X).
apply (five_segment_with_def Q A X X Q A X Y); [|exact HQA].
repeat split; try apply cong_reflexivity; assumption.
Qed.

End T1_2.

#[global]
Hint Resolve cong_commutativity cong_3421 cong_4312 cong_4321
             cong_trivial_identity cong_left_commutativity
             cong_right_commutativity cong_transitivity cong_symmetry
             cong_reflexivity cong_3_sym : cong.
#[global]
Hint Resolve cong_3_swap cong_3_swap_2 cong3_transitivity : cong3.
#[global]
Hint Unfold congruentTriangles : cong3.

Ltac Cong := auto 4 with cong.
Ltac eCong := eauto with cong.