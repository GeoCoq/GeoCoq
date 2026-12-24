Require Import GeoCoq.Algebraic.Counter_models.Planar.independence.

Inductive Point := P0 | P1 | P2.
Definition betweenNonStrict (A B C : Point) := (A = B) \/ (A = C) \/ (B = C).
Definition congruent (A B C D : Point) :=
  ((A = B) /\ (C = D)) \/ ((A <> B) /\ (C <> D)).
Definition PA := P0.
Definition PB := P1.
Definition PC := P2.

Lemma bet_inner_transitivity : ~ bet_inner_transitivityP Point betweenNonStrict.
Proof.
unfold bet_inner_transitivityP, betweenNonStrict.
intro H; elim (H P0 P1 P2 P1); intuition discriminate.
Qed.

Lemma point_equality_decidability : point_equality_decidabilityP Point.
Proof.
unfold point_equality_decidabilityP;
destruct A, B; try tauto; right; discriminate.
Qed.

Lemma cong_pseudo_reflexivity : cong_pseudo_reflexivityP Point congruent.
Proof.
unfold cong_pseudo_reflexivityP, congruent; destruct A, B;
intuition discriminate.
Qed.

Lemma cong_identity : cong_identityP Point congruent.
Proof. unfold cong_identityP, congruent; tauto. Qed.

Lemma cong_inner_transitivity : cong_inner_transitivityP Point congruent.
Proof. unfold  cong_inner_transitivityP, congruent; tauto. Qed.

Lemma inner_pasch : inner_paschP Point betweenNonStrict.
Proof. unfold inner_paschP, betweenNonStrict; intuition. Qed.

Lemma bet_symmetry : bet_symmetryP Point betweenNonStrict.
Proof. unfold bet_symmetryP, betweenNonStrict; intuition. Qed.

Lemma col_alt_def : forall A B C, collinear Point betweenNonStrict A B C <->
  A = B \/ B = C \/ A = C.
Proof.
split.
unfold collinear.
intros [? | [? | ?]];
destruct H as [? | [? | ?]]; subst ; tauto.
unfold collinear, betweenNonStrict.
tauto.
Qed.

Lemma proclus : euclidP Point betweenNonStrict.
Proof.
unfold euclidP, parallel.
intros A B C D P Q [Hpar | Hpar].
  unfold parallelNonReflexive in Hpar.
  destruct Hpar as [ AB_neq [ CD_ned [_ Ncol]]].
  exfalso.
  apply Ncol.
  destruct A, B, C, D ; try tauto;
  try (
  exists P0;
  split;
  apply col_alt_def; tauto);
  try (
  exists P1;
  split;
  apply col_alt_def; tauto);
  try (
  exists P2;
  split;
  apply col_alt_def; tauto).
intros H H0 H1.
exists P.
destruct Hpar as [ AB_neq [ CD_ned [Col_ACD Col_BCD]]].
split.
  apply col_alt_def; tauto.
apply col_alt_def.
apply col_alt_def in H.
destruct H as [ ? | [ ? | ? ]]; try tauto ; subst.
apply col_alt_def in Col_BCD.
destruct Col_BCD as [ ? | [ ? | ?]]; subst ; tauto.
apply col_alt_def in Col_ACD.
destruct Col_ACD as [ ? | [ ? | ?]]; subst ; tauto.
Qed.

Lemma five_segment : five_segmentP Point betweenNonStrict congruent.
Proof.
unfold five_segmentP, congruent, betweenNonStrict; intuition; repeat subst;
tauto.
Qed.

Lemma segment_construction :
  segment_constructionP Point betweenNonStrict congruent.
Proof.
unfold segment_constructionP, betweenNonStrict, congruent.
destruct A, B, C, D;
try (exists P0; solve [intuition discriminate]);
try (exists P1; solve [intuition discriminate]);
exists P2; intuition discriminate.
Qed.

Lemma lower_dim : lower_dimP Point betweenNonStrict PA PB PC.
Proof.
unfold lower_dimP, collinear, betweenNonStrict, PA, PB, PC;
intuition discriminate.
Qed.

Lemma upper_dim : upper_dimP Point betweenNonStrict congruent.
Proof.
unfold upper_dimP, collinear, betweenNonStrict, congruent;
destruct P, Q, A, B, C; tauto.
Qed.

Lemma continuity : continuityP Point betweenNonStrict.
Proof.
unfold continuityP, betweenNonStrict; intros Xi Upsilon [A H]; exists A;
intros X Y HX HY.
assert (HBet := H _ _ HX HY); destruct A, X, Y; tauto.
Qed.