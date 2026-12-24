Require Export GeoCoq.Main.Annexes.quadrilaterals_inter_dec.

Ltac assert_all :=
  treat_equalities; assert_cols_perm; assert_diffs; assert_congs_perm.

Section TriangleMidpointsTheorems.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma col_permut132 : forall A B C, collinear A B C -> collinear A C B.
Proof.
exact col_permutation_5.
Qed.

(* Unused in GeoCoq. *)
Lemma col_permut213 : forall A B C, collinear A B C -> collinear B A C.
Proof.
exact col_permutation_4.
Qed.

(* Unused in GeoCoq. *)
Lemma col_permut231 : forall A B C, collinear A B C -> collinear B C A.
Proof.
exact col_permutation_1.
Qed.

(* Unused in GeoCoq. *)
Lemma col_permut312 : forall A B C, collinear A B C -> collinear C A B.
Proof.
exact col_permutation_2.
Qed.

(* Unused in GeoCoq. *)
Lemma col_permut321 : forall A B C, collinear A B C -> collinear C B A.
Proof.
exact col_permutation_3.
Qed.

(* Unused in GeoCoq. *)
Lemma col123_124__col134 : forall P Q A B,
  P <> Q -> collinear P Q A -> collinear P Q B -> collinear P A B.
Proof.
exact col_transitivity_1.
Qed.

(* Unused in GeoCoq. *)
Lemma col123_124__col234 : forall P Q A B,
  P <> Q -> collinear P Q A -> collinear P Q B -> collinear Q A B.
Proof.
exact col_transitivity_2.
Qed.

(** The segment joining the midpoints of two sides of a triangle is half the
    third side. *)

Lemma mid3__cong : forall A B C P Q R,
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  congruent A R P Q.
Proof.
intros A B C P Q R HP HQ HR.
destruct (eq_dec_points B C) as [|HBC].
- subst C; apply l7_3 in HP; subst P.
  assert (HQR : Q = R) by (apply (l7_17 A B); assumption).
  subst; Cong.
- destruct (symmetric_point_construction P Q) as [X HX].
  assert (HPC : P <> C) by (intro; treat_equalities; auto).
  assert (HAX : A <> X)
    by (intro; subst X; apply HPC, (symmetric_point_uniqueness A Q); Midpoint).
  destruct (mid_par_cong1 A X C P Q) as [HCong HPar]; [assumption..|Midpoint|].
  destruct (par_cong_plg A X B P) as [[_ [M [HM1 HM2]]]|[_ [N [HN1 HN2]]]].
  + apply par_col2_par with C P; [intro; treat_equalities; auto|assumption|..];
    apply midpoint_col in HP; Col.
  + apply cong_transitivity with C P; Cong.
  + assert (HMQ : M = Q) by (apply (l7_17 X P); Midpoint).
    subst M; exfalso; apply HBC, (symmetric_point_uniqueness A Q); assumption.
  + apply (cong_cong_half_1 A R B P Q X); [assumption..|].
    apply (l7_13 N); Midpoint.
Qed.

Lemma triangle_mid_par_strict_cong_aux : forall A B C P Q R,
  ~ collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallelNonReflexive A B Q P /\ congruent A R P Q /\ congruent B R P Q.
Proof.
intros A B C P Q R HNCol HP HQ HR.
assert (HCong := mid3__cong A B C P Q R HP HQ HR).
split; [apply (triangle_mid_par A B C P Q); assumption|].
split; [assumption|apply cong_transitivity with A R; Cong].
Qed.

Lemma triangle_par_mid : forall A B C P Q,
  ~ collinear A B C -> midpoint P B C -> parallel A B Q P ->
  collinear Q A C ->
  midpoint Q A C.
Proof.
intros A B C P Q HNCol HP HPar HCol.
apply playfair_s_postulate_implies_midpoint_converse_postulate with B P; Col.
unfold playfair_s_postulate; apply parallel_uniqueness.
Qed.

(* Unused in GeoCoq. *)
Lemma triangle_mid_par_strict_cong_1 : forall A B C P Q R,
  ~ collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallelNonReflexive A B Q P /\ congruent A R P Q.
Proof.
intros A B C P Q R HNCol HP HQ HR.
destruct (triangle_mid_par_strict_cong_aux A B C P Q R) as [HPar [HCong _]];
[assumption..|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma triangle_mid_par_strict_cong_2 : forall A B C P Q R,
  ~ collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallelNonReflexive A B Q P /\ congruent B R P Q.
Proof.
intros A B C P Q R HNCol HP HQ HR.
destruct (triangle_mid_par_strict_cong_aux A B C P Q R) as [HPar [_ HCong]];
[assumption..|split; assumption].
Qed.

Lemma triangle_mid_par_strict_cong_simp : forall A B C P Q,
  ~ collinear A B C -> midpoint P B C -> midpoint Q A C ->
  parallelNonReflexive A B Q P.
Proof.
apply triangle_mid_par.
Qed.

Lemma triangle_mid_par_strict_cong : forall A B C P Q R,
  ~ collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallelNonReflexive A B Q P /\ parallelNonReflexive A C P R /\
  parallelNonReflexive B C Q R /\
  congruent A R P Q /\ congruent B R P Q /\ congruent A Q P R /\
  congruent C Q P R /\ congruent B P Q R /\ congruent C P Q R.
Proof.
intros A B C P Q R HNCol HP HQ HR.
destruct (triangle_mid_par_strict_cong_aux A B C P Q R)
  as [HPar1 [HCong1 HCong2]]; [assumption..|].
destruct (triangle_mid_par_strict_cong_aux A C B P R Q)
  as [HPar2 [HCong3 HCong4]]; [Col|Midpoint..|].
destruct (triangle_mid_par_strict_cong_aux C B A R Q P)
  as [HPar3 [HCong5 HCong6]]; [Col|Midpoint..|].
do 3 (split; [Par|]).
repeat split; Cong.
Qed.

Lemma triangle_mid_par_flat_cong_aux : forall A B C P Q R,
  B <> A -> collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel A B Q P /\ congruent A R P Q /\ congruent B R P Q.
Proof.
intros A B C P Q R HAB HCol HP HQ HR.
assert (HCong := mid3__cong A B C P Q R HP HQ HR).
split; [|split; [assumption|apply cong_transitivity with A R; Cong]].
assert (HPQ : Q <> P)
  by (intro; subst; apply HAB, (symmetric_point_uniqueness C P); Midpoint).
assert (HColP : collinear A B P)
  by (destruct (eq_dec_points B C); [treat_equalities; Col|];
      apply midpoint_col in HP; ColR).
assert (HColQ : collinear A B Q)
  by (destruct (eq_dec_points A C); [treat_equalities; Col|];
      apply midpoint_col in HQ; ColR).
right; repeat split; [auto|assumption|ColR|ColR].
Qed.

(* Unused in GeoCoq. *)
Lemma triangle_mid_par_flat_cong_1 : forall A B C P Q R,
  B <> A -> collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel A B Q P /\ congruent A R P Q.
Proof.
intros A B C P Q R HAB HCol HP HQ HR.
destruct (triangle_mid_par_flat_cong_aux A B C P Q R) as [HPar [HCong _]];
[assumption..|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma triangle_mid_par_flat_cong_2 : forall A B C P Q R,
  B <> A -> collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel A B Q P /\ congruent B R P Q.
Proof.
intros A B C P Q R HAB HCol HP HQ HR.
destruct (triangle_mid_par_flat_cong_aux A B C P Q R) as [HPar [_ HCong]];
[assumption..|split; assumption].
Qed.

Lemma triangle_mid_par_flat_cong : forall A B C P Q R,
  B <> A -> C <> A -> C <> B -> collinear A B C ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel A B Q P /\ parallel A C P R /\ parallel B C Q R /\
  congruent A R P Q /\ congruent B R P Q /\ congruent A Q P R /\
  congruent C Q P R /\ congruent B P Q R /\ congruent C P Q R.
Proof.
intros A B C P Q R HAB HAC HBC HCol HP HQ HR.
destruct (triangle_mid_par_flat_cong_aux A B C P Q R)
  as [HPar1 [HCong1 HCong2]]; [assumption..|].
destruct (triangle_mid_par_flat_cong_aux A C B P R Q)
  as [HPar2 [HCong3 HCong4]]; [assumption|Col|Midpoint..|].
destruct (triangle_mid_par_flat_cong_aux C B A R Q P)
  as [HPar3 [HCong5 HCong6]]; [auto|Col|Midpoint..|].
do 3 (split; [Par|]).
repeat split; Cong.
Qed.

Lemma triangle_mid_par_flat : forall A B C P Q,
  B <> A -> collinear A B C -> midpoint P B C -> midpoint Q A C ->
  parallel A B Q P.
Proof.
intros A B C P Q HAB HCol HP HQ.
destruct (midpoint_existence A B) as [R HR].
apply (triangle_mid_par_flat_cong_aux A B C P Q R); assumption.
Qed.

Lemma triangle_mid_par : forall A B C P Q,
  A <> B -> midpoint P B C -> midpoint Q A C ->
  parallel A B Q P.
Proof.
intros A B C P Q HAB HP HQ.
destruct (col_dec A B C) as [HCol|HNCol];
[apply triangle_mid_par_flat with C; auto|].
apply par_strict_par, triangle_mid_par with C; assumption.
Qed.

Lemma triangle_mid_par_cong : forall A B C P Q R,
  B <> A -> C <> A -> C <> B ->
  midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel A B Q P /\ parallel A C P R /\ parallel B C Q R /\
  congruent A R P Q /\ congruent B R P Q /\ congruent A Q P R /\
  congruent C Q P R /\ congruent B P Q R /\ congruent C P Q R.
Proof.
intros A B C P Q R HAB HAC HBC HP HQ HR.
destruct (col_dec A B C) as [HCol|HNCol];
[apply triangle_mid_par_flat_cong; assumption|].
destruct (triangle_mid_par_strict_cong A B C P Q R)
  as [HPar1 [HPar2 [HPar3 HCongs]]]; [assumption..|].
do 3 (split; [apply par_strict_par; assumption|]).
assumption.
Qed.

Lemma triangle_mid_par_cong_1 : forall A B C P Q R,
  C <> B -> midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  parallel B C Q R /\ congruent B P Q R.
Proof.
intros A B C P Q R HBC HP HQ HR.
split; [apply par_right_comm, (triangle_mid_par B C A Q R); Midpoint|].
apply (mid3__cong B C A Q R P); Midpoint.
Qed.

End TriangleMidpointsTheorems.