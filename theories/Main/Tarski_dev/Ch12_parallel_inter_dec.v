Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.par_trans_NID.

Section T12.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma cop_npars__inter_exists : forall A1 B1 A2 B2,
  Coplanar A1 B1 A2 B2 -> ~ parallelNonReflexive A1 B1 A2 B2 ->
  exists X, collinear X A1 B1 /\ collinear X A2 B2.
Proof.
intros A1 B1 A2 B2 HCop HNP.
destruct (eq_dec_points A1 B1) as [|HAB1]; [subst B1; exists A2; split; Col|].
destruct (eq_dec_points A2 B2) as [|HAB2]; [subst B2; exists A1; split; Col|].
destruct (inter_dec A1 B1 A2 B2) as [HI|HNI]; [exact HI|].
exfalso; apply HNP; split; assumption.
Qed.

Lemma cop_npar__inter_exists : forall A1 B1 A2 B2,
  Coplanar A1 B1 A2 B2 -> ~ parallel A1 B1 A2 B2 ->
  exists X, collinear X A1 B1 /\ collinear X A2 B2.
Proof.
intros A1 B1 A2 B2 HCop HNP; apply (cop_npars__inter_exists _ _ _ _ HCop).
intro HP; apply HNP; left; exact HP.
Qed.

Lemma cop_npar__inter : forall A1 B1 A2 B2,
  A1 <> B1 -> A2 <> B2 ->
  Coplanar A1 B1 A2 B2 -> ~ parallel A1 B1 A2 B2 ->
  exists X, Inter A1 B1 A2 B2 X.
Proof.
intros A1 B1 A2 B2 HAB1 HAB2 HCop HNP.
destruct (cop_npar__inter_exists A1 B1 A2 B2 HCop HNP) as [X [HX1 HX2]].
exists X; split; [exact HAB2|split; [|split; Col]].
destruct (col_dec A2 A1 B1) as [HC|HNC].
- exists B2; split; [Col|].
  intro HC'; apply HNP; right; repeat split; [assumption|assumption|ColR|ColR].
- exists A2; split; Col.
Qed.

(** Uniqueness of the parallel through a point. 12.11 *)

Lemma parallel_uniqueness : forall A1 A2 B1 B2 C1 C2 P,
  parallel A1 A2 B1 B2 -> collinear P B1 B2 ->
  parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
  collinear C1 B1 B2 /\ collinear C2 B1 B2.
Proof.
apply tarski_s_euclid_implies_playfair; unfold tarski_s_parallel_postulate.
apply euclid.
Qed.

(** Transitivity. 12.15 *)

Lemma par_trans : forall A1 A2 B1 B2 C1 C2,
  parallel A1 A2 B1 B2 -> parallel B1 B2 C1 C2 -> parallel A1 A2 C1 C2.
Proof. exact (playfair_implies_par_trans parallel_uniqueness). Qed.

(** Playfair's postulate: two lines through A parallel to the same line
    coincide. *)

Lemma par2__col : forall A B C P Q,
  parallel A B P Q -> parallel A C P Q -> collinear A B C.
Proof.
intros A B C P Q HP1 HP2.
apply par_id, (par_trans A B P Q A C); [exact HP1|apply par_symmetry, HP2].
Qed.

Lemma inter__npar : forall A1 A2 B1 B2 X,
  Inter A1 A2 B1 B2 X -> ~ parallel A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 X [HB1B2 [[P [HC1 HNC]] [HC2 HC3]]].
intros [HP|[HA1A2 [_ [HC4 HC5]]]].
- apply (par_not_col A1 A2 B1 B2 X); Col.
- apply HNC, (col3 B1 B2); Col.
Qed.

(** A line which intersects a line intersects every coplanar parallel to
    it. 12.16 *)

Lemma l12_16 : forall A1 A2 B1 B2 C1 C2 X,
  parallel A1 A2 B1 B2 -> Coplanar B1 B2 C1 C2 -> Inter A1 A2 C1 C2 X ->
  exists Y, Inter B1 B2 C1 C2 Y.
Proof.
intros A1 A2 B1 B2 C1 C2 X HP HCop HI.
destruct (par_distinct A1 A2 B1 B2 HP) as [_ HB1B2].
apply cop_npar__inter; [|destruct HI as [HC1C2 _]|..]; [easy..|].
intro HP'; apply (inter__npar A1 A2 C1 C2 X HI), (par_trans A1 A2 B1 B2); easy.
Qed.

(** Every parallelogram is centrally symmetric. 12.19 *)

Lemma l12_19 : forall A B C D,
  ~ collinear A B C -> parallel A B C D -> parallel B C D A ->
  congruent A B C D /\ congruent B C D A /\
  oppositeSides B D A C /\ oppositeSides A C B D.
Proof.
intros A B C D HNC HP1 HP2.
assert (HAB : A <> B) by (intro; subst B; apply HNC; Col).
assert (HBC : B <> C) by (intro; subst C; apply HNC; Col).
destruct (par_distinct A B C D HP1) as [_ HCD].
destruct (midpoint_existence A C) as [P HM1].
destruct (symmetric_point_construction B P) as [D' HM2].
assert (HBP : B <> P) by (intro; subst P; apply HNC; Col).
assert (HPD' : P <> D') by (intro; treat_equalities; auto).
assert (HC1 : congruent C D' A B) by (apply (l7_13 P); assumption).
assert (HC2 : congruent B C D' A) by (apply (l7_13 P); Midpoint).
assert (HP3 : parallel A B C D')
  by (apply (l12_17 A B C D' P); assumption).
assert (HP4 : parallel B C D' A)
  by (apply (l12_17 B C D' A P); [exact HBC|Midpoint|Midpoint]).
assert (HC3 : collinear C D D')
  by (apply (par2__col C D D' A B); [apply par_symmetry, HP1
                                     |apply par_symmetry, HP3]).
assert (HC4 : collinear A D D').
  {
  apply (par2__col A D D' B C); [apply par_left_comm, par_symmetry, HP2|].
  apply par_left_comm, par_symmetry, HP4.
  }
assert (HDD' : D = D')
  by (apply (l6_21 A D C D); [intro HC; apply HNC; ColR|Col..]).
subst D'.
assert (HBD : B <> D) by (intro; treat_equalities; auto).
split; [Cong|split; [Cong|split]].
- apply (l12_18_c A B C D P); [Cong|Cong|exact HNC|exact HBD|Col|Col].
- apply (l12_18_d A B C D P); [Cong|Cong|exact HNC|exact HBD|Col|Col].
Qed.

(** Every non-degenerate quadrilateral with a pair of congruent and parallel
    opposite sides is a parallelogram. 12.20 *)

Lemma l12_20_bis : forall A B C D,
  parallel A B C D -> congruent A B C D -> oppositeSides B D A C ->
  parallel B C D A /\ congruent B C D A /\ oppositeSides A C B D.
Proof.
intros A B C D HP HC HTS.
assert (HNC1 : ~ collinear B D A) by (apply (two_sides_not_col B D A C HTS)).
assert (HNC : ~ collinear A B C).
  {
  intro HC'; apply HNC1; cut (collinear A B D); [Col|].
  apply (not_strict_par1 A B D C C); [Par|Col|Col].
  }
assert (HBC : B <> C) by (intro; subst C; apply HNC; Col).
destruct (par_distinct A B C D HP) as [HAB HCD].
destruct (midpoint_existence A C) as [P HM1].
destruct (symmetric_point_construction B P) as [D' HM2].
assert (HP1 : parallel B C D' A)
  by (apply (l12_17 B C D' A P); [exact HBC|exact HM2|Midpoint]).
assert (HP2 : parallel A B C D')
  by (apply (l12_17 A B C D' P); [exact HAB|exact HM1|exact HM2]).
assert (HC1 : congruent C D' A B) by (apply (l7_13 P); assumption).
assert (HC2 : congruent B C D' A) by (apply (l7_13 P); Midpoint).
assert (HC3 : collinear C D D')
  by (apply (par2__col C D D' A B); [apply par_symmetry, HP
                                     |apply par_symmetry, HP2]).
assert (HC4 : congruent C D C D') by (apply (cong_transitivity _ _ A B); Cong).
destruct (l7_20 C D D') as [|HM3]; [Col|exact HC4| |].
- subst D'; assert (HP' : parallel B C D A) by Par.
  destruct (l12_19 A B C D HNC HP HP') as [_ [HC5 [_ HTS']]].
  split; [exact HP'|split; assumption].
- exfalso.
  assert (HTS1 : oppositeSides A C B D)
    by (apply par_two_sides_two_sides; assumption).
  assert (HNC2 : ~ collinear A C D).
    {
    apply (par_not_col A B C D A); [|Col].
    apply (par_not_col_strict _ _ _ _ C); Col.
    }
  assert (HNC3 : ~ collinear D' A C) by (intro; apply HNC2; ColR).
  assert (HTS2 : oppositeSides A C B D')
    by (repeat split; Col; exists P; split; [Col|destruct HM2; easy]).
  assert (HTS3 : oppositeSides A C D D')
    by (repeat split; Col; exists C; split; [Col|destruct HM3; easy]).
  apply (l9_9 A C B D HTS1), (l9_8_1 A C B D D'); assumption.
Qed.

Lemma l12_20 : forall A B C D,
  parallel A B C D -> congruent A B C D -> oppositeSides A C B D ->
  parallel B C D A /\ congruent B C D A /\ oppositeSides A C B D.
Proof.
intros A B C D HP HC HTS; apply (l12_20_bis A B C D HP HC).
apply par_two_sides_two_sides; [apply par_comm, HP|exact HTS].
Qed.

(** Parallel lines make congruent alternate angles. 12.21 *)

Lemma l12_21_a : forall A B C D,
  oppositeSides A C B D -> parallel A B C D -> congruentAngles B A C D C A.
Proof. exact (playfair__alternate_interior parallel_uniqueness). Qed.

Lemma l12_21 : forall A B C D,
  oppositeSides A C B D ->
  (congruentAngles B A C D C A <-> parallel A B C D).
Proof.
intros A B C D HTS; split;
[apply (l12_21_b A B C D HTS)|apply (l12_21_a A B C D HTS)].
Qed.

(** Parallel lines make congruent corresponding angles. 12.22 *)

Lemma l12_22_a : forall A B C D P,
  onRay P A C -> sameSide P A B D -> parallel A B C D ->
  congruentAngles B A P D C P.
Proof.
cut (forall A B C D P,
       A <> P -> betweenNonStrict P A C -> sameSide P A B D ->
       parallel A B C D -> congruentAngles B A P D C P).
  {
  intros Haux A B C D P [HAP [HCP [HB|HB]]] HOS HPar;
  [apply Haux; assumption|].
  apply conga_sym, Haux; [exact HCP|exact HB| |apply par_symmetry, HPar].
  apply one_side_symmetry, (col_one_side P A C B D); [Col|auto|exact HOS].
  }
intros A B C D P HAP HB HOS HPar.
assert (HNC : ~ collinear P A B) by (apply (one_side_not_col123 P A B D HOS)).
destruct (eq_dec_points A C) as [|HAC].
- subst C; apply out2__conga; [|apply out_trivial; auto].
  apply l6_6, (col_one_side_out A P B D); [|apply invert_one_side, HOS].
  apply par_id, HPar.
- destruct (segment_construction B A B A) as [B' [HB' HC']].
  assert (HAB : A <> B) by (intro; subst B; apply HNC; Col).
  assert (HAB' : A <> B') by (intro; treat_equalities; auto).
  apply (conga_trans _ _ _ B' A C); [apply l11_14; auto|].
  destruct (par_distinct A B C D HPar) as [_ HCD].
  apply (l11_10 B' A C D C A); [|apply out_trivial; auto
                                |apply out_trivial; auto
                                |apply out_trivial; auto
                                |apply l6_6, bet_out; [auto|Between]].
  apply l12_21_a; [|apply (par_col_par_2 _ B); [auto|Col|exact HPar]].
  apply l9_2, (l9_8_2 A C B D B').
  + assert (HNC1 : ~ collinear B A C) by (intro; apply HNC; ColR).
    split; [Col|split; [intro; apply HNC1; ColR|exists A; split; Col]].
  + apply (col_one_side A P C B D); [Col|exact HAC|].
    apply invert_one_side, HOS.
Qed.

Lemma l12_22 : forall A B C D P,
  onRay P A C -> sameSide P A B D ->
  (congruentAngles B A P D C P <-> parallel A B C D).
Proof.
intros A B C D P HO HOS; split;
[apply (l12_22_b A B C D P HO HOS)|apply (l12_22_a A B C D P HO HOS)].
Qed.

(** The angles of a triangle make up a straight angle. 12.23 *)

Lemma l12_23 : forall A B C,
  ~ collinear A B C ->
  exists B' C',
    oppositeSides A C B B' /\ oppositeSides A B C C' /\
    betweenNonStrict B' A C' /\
    congruentAngles A B C B A C' /\ congruentAngles A C B C A B'.
Proof.
intros A B C HNC.
destruct (midpoint_existence A B) as [B0 HM1].
destruct (midpoint_existence A C) as [C0 HM2].
destruct (segment_construction B C0 B C0) as [B' [HB1 HC1]].
destruct (segment_construction C B0 C B0) as [C' [HB2 HC2]].
exists B', C'.
assert (HAB : A <> B) by (intro; subst B; apply HNC; Col).
assert (HAC : A <> C) by (intro; subst C; apply HNC; Col).
assert (HTS1 : oppositeSides A C B B')
  by (apply (mid_two_sides A C C0 B B'); [exact HM2|Col|split; Cong]).
assert (HTS2 : oppositeSides A B C C')
  by (apply (mid_two_sides A B B0 C C'); [exact HM1|Col|split; Cong]).
split; [exact HTS1|split; [exact HTS2|]].
assert (HAB' : A <> B') by (intro; subst B'; apply HNC; ColR).
assert (HAC' : A <> C') by (intro; subst C'; apply HNC; ColR).
assert (HP1 : parallel A B' C B)
  by (apply (l12_17 A B' C B C0); [..|split]; finish).
assert (HP2 : parallel A C' B C)
  by (apply (l12_17 A C' B C B0); [..|split]; finish).
assert (HC : collinear A B' C')
  by (apply (par2__col A B' C' C B); [exact HP1|apply par_right_comm, HP2]).
assert (HOS1 : sameSide A C B0 C').
  {
  apply (out_one_side_1 A C B0 C' C); [intro; apply HNC; ColR|Col|].
  apply bet_out; [intro; subst B0; apply HNC; ColR|exact HB2].
  }
assert (HOS2 : sameSide A C B0 B).
  {
  apply (out_one_side_1 A C B0 B A); [intro; apply HNC; ColR|Col|].
  apply bet_out; [intro; treat_equalities; auto|destruct HM1; assumption].
  }
assert (HOS3 : sameSide A C B C')
  by (apply (one_side_transitivity A C B B0 C'); [Side|exact HOS1]).
assert (HTS3 : oppositeSides A C B' C')
  by (apply l9_2, (l9_8_2 A C B C' B'); assumption).
split; [apply (col_two_sides_bet A C); assumption|split].
- assert (HCA := l12_21_a A C' B C (l9_2 _ _ _ _ HTS2) HP2); CongA.
- assert (HCA := l12_21_a C B A B' (invert_two_sides _ _ _ _ HTS1)
                           (par_symmetry _ _ _ _ HP1)); CongA.
Qed.

End T12.