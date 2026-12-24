Require Import GeoCoq.Algebraic.Counter_models.Planar.independence.

Inductive Point := P0.
Definition betweenNonStrict (A B C : Point) := False.
Definition congruent (A B C D : Point) := True.
Definition PA := P0.
Definition PB := P0.
Definition PC := P0.

Lemma segment_construction :
  ~ segment_constructionP Point betweenNonStrict congruent.
Proof.
unfold segment_constructionP, betweenNonStrict; intro H.
destruct (H P0 P0 P0 P0) as [E [HBet _]]; tauto.
Qed.

Lemma point_equality_decidability : point_equality_decidabilityP Point.
Proof. unfold point_equality_decidabilityP; destruct A, B; auto. Qed.

Lemma bet_inner_transitivity : bet_inner_transitivityP Point betweenNonStrict.
Proof. unfold bet_inner_transitivityP; tauto. Qed.

Lemma cong_pseudo_reflexivity : cong_pseudo_reflexivityP Point congruent.
Proof. unfold cong_pseudo_reflexivityP, congruent; auto. Qed.

Lemma cong_identity : cong_identityP Point congruent.
Proof. unfold cong_identityP; destruct A, B; auto. Qed.

Lemma cong_inner_transitivity : cong_inner_transitivityP Point congruent.
Proof. unfold cong_inner_transitivityP; tauto. Qed.

Lemma inner_pasch : inner_paschP Point betweenNonStrict.
Proof. unfold inner_paschP; tauto. Qed.

Lemma bet_symmetry : bet_symmetryP Point betweenNonStrict.
Proof. unfold bet_symmetryP; tauto. Qed.

Lemma euclid : euclidP Point betweenNonStrict.
Proof. unfold euclidP; tauto. Qed.

Lemma five_segment : five_segmentP Point betweenNonStrict congruent.
Proof. unfold five_segmentP; tauto. Qed.

Lemma lower_dim : lower_dimP Point betweenNonStrict PA PB PC.
Proof. unfold lower_dimP, collinear, betweenNonStrict; tauto. Qed.

Lemma upper_dim : upper_dimP Point betweenNonStrict congruent.
Proof. unfold upper_dimP; destruct P, Q; tauto. Qed.

Lemma continuity : continuityP Point betweenNonStrict.
Proof. unfold continuityP, betweenNonStrict; firstorder. Qed.