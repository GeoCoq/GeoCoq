Require Export GeoCoq.Main.Annexes.parallel_inter_dec.
Require GeoCoq.Main.Annexes.quadrilaterals_inter_dec.
Require GeoCoq.Main.Annexes.project.

Section Orientation.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** The triangles ABP and A1B1P1 have the same orientation.  C and C1 are
    the projections of P and P1 on the perpendiculars to AB at A and to A1B1
    at A1, and A1B2 = AB on the ray A1B1.  The half-turn about the midpoint
    M of A A1 maps A1, B2, C1 to A, B', C', and AK is the bisector of the
    angle BAB'.  The orientations are the same iff C and C' are on the same
    side of AK or, when B' is the symmetric of B with respect to A (K = A),
    iff A is between C and C'.  Without the condition K = A, the second case
    would also accept triangles with opposite orientations when B' = B. *)

Definition eqo := fun A B P A1 B1 P1 =>
  ~ collinear A B P /\ ~ collinear A1 B1 P1 /\
  forall C C1 B2 M B' C' K,
    perpendicular A B C A -> rightAngle P C A ->
    perpendicular A1 B1 C1 A1 -> rightAngle P1 C1 A1 ->
    onRay A1 B1 B2 -> congruent A B A1 B2 ->
    midpoint M A A1 -> midpoint M B2 B' -> midpoint M C1 C' ->
    midpoint K B B' ->
    (K = A /\ betweenNonStrict C A C') \/ sameSide A K C C'.

Definition eq_o := fun A B P A1 B1 P1 =>
  ~ collinear A B P /\ ~ collinear A1 B1 P1 /\
  forall C C1 B2 M B' C' K,
    perpendicular A B C A -> Projp P C A C ->
    perpendicular A1 B1 C1 A1 -> Projp P1 C1 A1 C1 ->
    onRay A1 B1 B2 -> congruent A B A1 B2 ->
    midpoint M A A1 -> midpoint M B2 B' -> midpoint M C1 C' ->
    midpoint K B B' ->
    (K = A /\ betweenNonStrict C A C') \/ sameSide A K C C'.

Lemma eqo_eq_o : forall A B P A1 B1 P1,
  eqo A B P A1 B1 P1 -> eq_o A B P A1 B1 P1.
Proof.
intros A B P A1 B1 P1 [HNCol1 [HNCol2 HEq]].
split; [assumption|split; [assumption|]].
intros C C1 B2 M B' C' K HPerp1 HProj1 HPerp2 HProj2.
apply HEq; [assumption| |assumption|].
- destruct HProj1 as [_ [[_ HP]|[_ HE]]]; [Perp|subst; apply l8_2, l8_5].
- destruct HProj2 as [_ [[_ HP]|[_ HE]]]; [Perp|subst; apply l8_2, l8_5].
Qed.

Lemma eq_o_eqo : forall A B P A1 B1 P1,
  eq_o A B P A1 B1 P1 -> eqo A B P A1 B1 P1.
Proof.
intros A B P A1 B1 P1 [HNCol1 [HNCol2 HEq]].
split; [assumption|split; [assumption|]].
intros C C1 B2 M B' C' K HPerp1 HPer1 HPerp2 HPer2.
apply HEq; [assumption| |assumption|].
- apply per_projp; [|assumption|apply l8_5|Col].
  destruct (perp_distinct A B C A HPerp1); auto.
- apply per_projp; [|assumption|apply l8_5|Col].
  destruct (perp_distinct A1 B1 C1 A1 HPerp2); auto.
Qed.

(** A point is on the same side of AB as its projection on a perpendicular
    at A. *)

Lemma proj_perp_os : forall A B P Cp,
  ~ collinear A B P -> perpendicular A B Cp A -> Projp P Cp A Cp ->
  sameSide A B P Cp.
Proof.
intros A B P Cp HNP HPerp HCp.
destruct (eq_dec_points P Cp) as [|HPCp];
[subst; apply one_side_reflexivity; Col|].
destruct HCp as [_ [[_ HPerp']|[_ HE]]]; [|subst; tauto].
apply l12_6, par_not_col_strict with P; Col.
apply par_symmetry, l12_9_2D with A Cp; Perp.
Qed.

(** The projections of X and Y on a perpendicular A D to A B are on the side
    of X and Y, and on the same ray from A. *)

Lemma eq_o_one_side : forall A B X Y,
  eq_o A B X A B Y -> sameSide A B X Y.
Proof.
intros A B X Y [HNX [HNY HEq]].
assert (HAB : A <> B) by (intro; subst; apply HNX; Col).
destruct (perp_exists A A B HAB) as [D HD].
assert (HAD : A <> D) by (apply perp_distinct in HD; spliter; auto).
assert (HProj : forall P, ~ collinear A B P ->
                  exists Cp, perpendicular A B Cp A /\ Projp P Cp A Cp /\
                             sameSide A B P Cp).
  {
  intros P HNP.
  destruct (projp_existence A D P HAD) as [Cp HCp].
  assert (HACp : A <> Cp).
    {
    intro; subst Cp.
    apply projp_char in HCp.
    destruct HCp as [_ [[_ [HPp _]]|[_ HE]]]; [|subst; apply HNP; Col].
    apply HNP, col_permutation_5, perp2__col with A D; Perp.
    }
  assert (HColCp : collinear A D Cp) by (apply projp_col in HCp; Col).
  assert (HPerp : perpendicular A B Cp A)
    by (apply perp_right_comm, perp_sym, perp_col with D; auto).
  assert (HCp' : Projp P Cp A Cp) by (apply projp_col_projp with D; auto).
  exists Cp; split; [|split]; auto.
  apply proj_perp_os; auto.
  }
destruct (HProj X HNX) as [C [HPC [HPrC HOS1]]].
destruct (HProj Y HNY) as [C1 [HPC1 [HPrC1 HOS2]]].
destruct (symmetric_point_construction B A) as [B' HB'].
destruct (symmetric_point_construction C1 A) as [C' HC'].
assert (HO : onRay A B B) by (apply out_trivial; auto).
destruct (HEq C C1 B A B' C' A HPC HPrC HPC1 HPrC1 HO (cong_reflexivity A B)
                (l7_3_2 A) HB' HC' HB') as [[_ HBet]|HOS'];
[|exfalso; apply one_side_not_col123 in HOS'; Col].
assert (HAC : A <> C) by (apply perp_distinct in HPC; spliter; auto).
assert (HAC1 : A <> C1) by (apply perp_distinct in HPC1; spliter; auto).
assert (HAC' : A <> C')
  by (intro; subst C'; apply HAC1, is_midpoint_id, l7_2; auto).
assert (HOut : onRay A C C1)
  by (apply (l6_2 C C1 C' A); auto; apply midpoint_bet; Midpoint).
apply one_side_transitivity with C; auto.
apply one_side_transitivity with C1; [|Side].
apply out_one_side; auto; left; apply perp_not_col; Perp.
Qed.

Lemma eqo_one_side : forall A B X Y,
  eqo A B X A B Y -> sameSide A B X Y.
Proof.
intros A B X Y HEq; apply eq_o_one_side, eqo_eq_o, HEq.
Qed.

Lemma eq_o_refl : forall A B P,
  ~ collinear A B P -> eq_o A B P A B P.
Proof.
intros A B P HNCol; split; [assumption|split; [assumption|]].
intros C C1 B2 M B' C' K HPerp1 HProj1 HPerp2 HProj2 HOut HCong HM HM2 HM3 HK.
apply l7_3 in HM; subst M.
assert (HProj : Projp P C1 A C).
  {
  apply projp_col_projp with C1;
  [assumption|destruct (perp_distinct A B C A HPerp1); auto|].
  apply perp2__col with A B; Perp.
  }
assert (HCC1 : C = C1) by (apply projp_id with P A C; assumption); subst C1.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HBB2 : B = B2).
  {
  apply (l6_11_uniqueness A A B B); Cong; [apply out_trivial; auto|].
  apply l6_6, HOut.
  }
subst B2.
assert (HKA : K = A) by (apply l7_17 with B B'; auto); subst K.
left; split; [reflexivity|destruct HM3; assumption].
Qed.

Lemma eqo_refl : forall A B P,
  ~ collinear A B P -> eqo A B P A B P.
Proof.
intros A B P HNCol; apply eq_o_eqo, eq_o_refl, HNCol.
Qed.

Lemma per_id : forall A B B' C,
  A <> B -> B <> C -> B' <> C ->
  rightAngle A B C -> rightAngle A B' C -> collinear C B B' ->
  B = B'.
Proof.
intros A B B' C HAB HBC HB'C HPer1 HPer2 HCol.
assert (HNCol : ~ collinear A B C) by (apply per_not_col; assumption).
assert (HAB' : A <> B') by (intro; subst; apply HNCol; Col).
apply (l8_7 A); [apply per_col with C|apply per_col with C]; Col.
Qed.

Lemma proj_one_side : forall A B A' B' P Q,
  Projp A A' P Q -> Projp B B' P Q ->
  collinear B A A' \/ sameSide A A' B B'.
Proof.
intros A B A' B' P Q HA HB.
destruct (col_dec B A A') as [|HNCol]; [left; assumption|right].
destruct (eq_dec_points B B') as [|HBB'];
[subst; apply one_side_reflexivity; Col|].
destruct HA as [HPQ [[HCol1 HP1]|[_ HE1]]]; [|subst; exfalso; apply HNCol; Col].
destruct HB as [_ [[HCol2 HP2]|[_ HE2]]]; [|contradiction].
apply l12_6, par_not_col_strict with B; [apply l12_9_2D with P Q; Perp|Col|Col].
Qed.

Lemma proj_eq_col : forall A B P Q C,
  Projp A C P Q -> Projp B C P Q -> collinear A B C.
Proof.
intros A B P Q C [HPQ [[HCol1 HP1]|[HCol1 HE1]]] [_ [[HCol2 HP2]|[HCol2 HE2]]];
subst; Col.
apply col_permutation_1, perp2__col with P Q; Perp.
Qed.

Lemma proj_par : forall A B A' B' P Q,
  A <> A' -> B <> B' -> Projp A A' P Q -> Projp B B' P Q ->
  parallel A A' B B'.
Proof.
intros A B A' B' P Q HAA' HBB' [HPQ [[HCol1 HP1]|[_ HE1]]]
       [_ [[HCol2 HP2]|[_ HE2]]];
[apply l12_9_2D with P Q; Perp|contradiction..].
Qed.

Lemma proj_not_col : forall A A' P Q,
  A <> A' -> Projp A A' P Q -> ~ collinear P Q A.
Proof.
intros A A' P Q HAA' [HPQ [[HCol HP]|[_ HE]]]; [|contradiction].
intro HColA; destruct (perp_not_col2 P Q A A' HP) as [HN|HN]; apply HN; Col.
Qed.

Lemma proj_comm : forall A B P Q,
  Projp A B P Q -> Projp A B Q P.
Proof.
intros A B P Q [HPQ [[HCol HP]|[HCol HE]]];
split; [auto|left; split; [Col|Perp]|auto|right; split; [Col|assumption]].
Qed.

Lemma proj_not_eq : forall A B A' B' P Q,
  A' <> B' -> Projp A A' P Q -> Projp B B' P Q -> A <> B.
Proof.
intros A B A' B' P Q HA'B' HA HB HAB; subst B.
apply HA'B', projp_id with A P Q; assumption.
Qed.

Lemma proj_not_eq_not_col : forall A B A' B' P Q,
  A' <> B' -> A <> A' -> Projp A A' P Q -> Projp B B' P Q ->
  ~ collinear A A' B'.
Proof.
intros A B A' B' P Q HA'B' HAA' HA HB HCol.
apply (proj_not_col A A' P Q); auto.
assert (HPQ : P <> Q) by (destruct HA; auto).
apply projp_col in HA; apply projp_col in HB; ColR.
Qed.

Lemma col_proj_proj : forall A B A' P Q,
  A <> A' -> collinear A B A' -> Projp A A' P Q -> Projp B A' P Q.
Proof.
intros A B A' P Q HAA' HCol [HPQ [[HCol' HPerp]|[_ HE]]]; [|contradiction].
split; [assumption|].
destruct (col_dec P Q B) as [HB|HB].
- right; split; [assumption|apply l6_21 with P Q A A'; Col].
  intro HColA.
  destruct (perp_not_col2 P Q A A' HPerp) as [HN|HN]; apply HN; Col.
- left; split; [assumption|].
  apply perp_col4 with P Q A A'; Col; intro; subst; auto.
Qed.

Lemma col_proj_col : forall A B A' B' P Q,
  A <> A' -> collinear A B A' -> Projp A A' P Q -> Projp B B' P Q ->
  collinear A B B'.
Proof.
intros A B A' B' P Q HAA' HCol HA HB.
assert (HE : A' = B')
  by (apply projp_id with B P Q; [apply col_proj_proj with A|]; assumption).
subst; assumption.
Qed.

Lemma proj_par_strict : forall A B A' B' P Q,
  A <> A' -> B <> B' -> A' <> B' -> Projp A A' P Q -> Projp B B' P Q ->
  parallelNonReflexive A A' B B'.
Proof.
intros A B A' B' P Q HAA' HBB' HA'B' HA HB.
apply par_not_col_strict with B; Col; [apply proj_par with P Q; auto|].
intro HCol; apply HA'B', projp_id with B P Q; auto.
apply col_proj_proj with A; Col.
Qed.

Lemma proj_id : forall A B A' B' P Q,
  A <> A' -> collinear A B A' -> Projp A A' P Q -> Projp B B' P Q ->
  A' = B'.
Proof.
intros A B A' B' P Q HAA' HCol HA HB.
apply projp_id with B P Q; [apply col_proj_proj with A|]; assumption.
Qed.

Lemma proj_diff : forall A P Q A',
  Projp A A' P Q -> P <> Q.
Proof.
intros A P Q A' [HPQ _]; assumption.
Qed.

Lemma proj3_col : forall A B C A' B' C' P Q,
  Projp A A' P Q -> Projp B B' P Q -> Projp C C' P Q ->
  collinear A' B' C'.
Proof.
intros A B C A' B' C' P Q HA HB HC.
assert (HPQ := proj_diff A P Q A' HA).
apply projp_col in HA; apply projp_col in HB; apply projp_col in HC; ColR.
Qed.

Lemma proj3_id : forall A B C C' P Q,
  A <> B -> collinear A B C ->
  Projp A A P Q -> Projp B B P Q -> Projp C C' P Q ->
  C = C'.
Proof.
intros A B C C' P Q HAB HCol HA HB HC.
assert (HPQ := proj_diff A P Q A HA).
apply projp_col in HA; apply projp_col in HB.
apply projp_id with C P Q; [|assumption].
split; [assumption|right; split; [ColR|reflexivity]].
Qed.

Lemma proj_inv_exists : forall P Q A',
  P <> Q -> collinear P Q A' -> exists A, A <> A' /\ Projp A A' P Q.
Proof.
intros P Q A' HPQ HCol.
destruct (perp_exists A' P Q HPQ) as [A HPerp].
assert (HAA' : A' <> A) by (apply perp_distinct in HPerp; spliter; auto).
exists A; split; [auto|split; [assumption|left; split; [Col|Perp]]].
Qed.

Lemma proj_perp_id : forall A B C A' B' P Q,
  A <> C -> collinear A B C ->
  Projp A A' P Q -> Projp B B' P Q -> Projp C A' P Q ->
  A' = B'.
Proof.
intros A B C A' B' P Q HAC HCol HA HB HC.
destruct (eq_dec_points A A') as [|HAA'].
- subst A'; apply (proj_id C B A B' P Q); [auto|Col|assumption|assumption].
- assert (HCol' : collinear A C A') by (apply proj_eq_col with P Q; assumption).
  apply (proj_id A B A' B' P Q); [assumption|ColR|assumption|assumption].
Qed.

Lemma proj_diff_not_col : forall A B A' B' P Q,
  A <> A' -> Projp A A' P Q -> Projp B B' P Q ->
  (A' <> B' <-> ~ collinear A B A').
Proof.
intros A B A' B' P Q HAA' HA HB; split.
- intros HA'B' HCol; apply HA'B', (proj_id A B A' B' P Q); assumption.
- intros HNCol HE; subst B'; apply HNCol, (proj_eq_col A B P Q A'); assumption.
Qed.

Lemma proj_diff_not_col_inv : forall A B A' B' P Q,
  A <> A' -> Projp A A' P Q -> Projp B B' P Q ->
  (A' = B' <-> collinear A B A').
Proof.
intros A B A' B' P Q HAA' HA HB; split.
- intro; subst B'; apply (proj_eq_col A B P Q A'); assumption.
- intro; apply (proj_id A B A' B' P Q); assumption.
Qed.

Lemma proj_preserves_bet1 : forall A B C B' C' P Q,
  betweenNonStrict A B C ->
  Projp A A P Q -> Projp B B' P Q -> Projp C C' P Q ->
  betweenNonStrict A B' C'.
Proof.
intros A B C B' C' P Q HBet HA HB HC.
apply (project.projp_preserves_bet A B C A B' C' P Q); auto.
Qed.

Lemma proj_preserves_bet : forall A B C A' B' C' P Q,
  betweenNonStrict A B C ->
  Projp A A' P Q -> Projp B B' P Q -> Projp C C' P Q ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' P Q HBet HA HB HC.
apply (project.projp_preserves_bet A B C A' B' C' P Q); auto.
Qed.

(** If M = A, B2 = B and K = A, then the projections C0 and C1 are on the same
    perpendicular to A B at A, on the same side. *)

Lemma one_side_out_eq_o : forall A B B' C D,
  A <> B -> sameSide A B C D -> onRay A B B' -> eq_o A B C A B' D.
Proof.
intros A B B0 C D HAB HOS HOut0.
assert (HNC := one_side_not_col123 A B C D HOS).
assert (HND := one_side_not_col124 A B C D HOS).
assert (HCol0 : collinear A B B0) by (apply out_col; auto).
assert (HAB0 : A <> B0) by (destruct HOut0 as [_ [? _]]; auto).
split; [auto|split; [intro; apply HND; ColR|]].
intros C0 C1 B2 M B' C' K HP0 HPr0 HP1 HPr1 HOut HCong HM HM2 HM3 HK.
apply l7_3 in HM; subst M.
assert (HBB2 : B = B2).
  {
  apply (l6_11_uniqueness A A B B); Cong; [apply out_trivial; auto|].
  apply l6_7 with B0; apply l6_6; auto.
  }
subst B2.
assert (HP1' : perpendicular A B C1 A) by (apply perp_col with B0; Col).
clear HP1; rename HP1' into HP1.
assert (HKA : K = A) by (apply l7_17 with B B'; auto); subst K.
left; split; [reflexivity|].
assert (HOS' : sameSide A B C0 C1).
  {
  apply one_side_transitivity with C;
  [apply one_side_symmetry, proj_perp_os; auto|].
  apply one_side_transitivity with D; auto; apply proj_perp_os; auto.
  }
assert (HOut' : onRay A C0 C1).
  {
  apply col_one_side_out with B; auto.
  apply perp2__col with A B; apply perp_left_comm; Perp.
  }
destruct HOut' as [HC0A [HC1A HOut']].
assert (HC'A : C' <> A)
  by (intro; subst C'; apply HC1A; symmetry; apply is_midpoint_id, l7_2; auto).
apply (l6_2 C1 C0 C' A); auto;
[apply midpoint_bet; Midpoint|repeat split; auto].
destruct HOut'; auto.
Qed.

Lemma one_side_eq_o : forall A B C D,
  A <> B -> sameSide A B C D -> eq_o A B C A B D.
Proof.
intros A B C D HAB HOS; apply one_side_out_eq_o; auto; apply out_trivial; auto.
Qed.

Lemma out_preserves_eq_o : forall A B B' P,
  ~ collinear A B P -> onRay A B B' -> eq_o A B P A B' P.
Proof.
intros A B B' P HNC HOut.
apply one_side_out_eq_o; auto;
[intro; subst; Col|apply one_side_reflexivity; Col].
Qed.

Lemma cong_identity_inv : forall A B C,
  A <> B -> ~ congruent A B C C.
Proof.
exact quadrilaterals.cong_identity_inv.
Qed.

Lemma midpoint_par : forall A B A' B' M,
  A <> B -> midpoint M A A' -> midpoint M B B' -> parallel A B A' B'.
Proof.
intros A B A' B' M HAB HA HB; apply l12_17 with M; auto.
Qed.

Lemma midpoint_par_strict : forall A B A' B' M,
  ~ collinear A B B' -> midpoint M A A' -> midpoint M B B' ->
  parallelNonReflexive A B A' B'.
Proof.
exact quadrilaterals.midpoint_par_strict.
Qed.

Lemma le_cong_le : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual A B A' B' -> congruent B C B' C' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HBet1 HBet2 HLe HCong.
apply bet2_le2__le1346 with B B'; auto; apply cong__le; auto.
Qed.

Lemma cong_le_le : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual B C B' C' -> congruent A B A' B' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HBet1 HBet2 HLe HCong.
apply bet2_le2__le1346 with B B'; auto; apply cong__le; auto.
Qed.

Lemma bet_le_le : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual A B A' B' -> lessEqual B C B' C' ->
  lessEqual A C A' C'.
Proof.
exact bet2_le2__le1346.
Qed.

Lemma bet_double_bet : forall A B C B' C',
  midpoint B' A B -> midpoint C' A C -> betweenNonStrict A B' C' ->
  betweenNonStrict A B C.
Proof.
exact quadrilaterals.bet_double_bet.
Qed.

Lemma bet_half_bet : forall A B C B' C',
  betweenNonStrict A B C -> midpoint B' A B -> midpoint C' A C ->
  betweenNonStrict A B' C'.
Proof.
exact quadrilaterals.bet_half_bet.
Qed.

Lemma midpoint_preserves_bet : forall A B C B' C',
  midpoint B' A B -> midpoint C' A C ->
  (betweenNonStrict A B C <-> betweenNonStrict A B' C').
Proof.
exact quadrilaterals.midpoint_preserves_bet.
Qed.

Lemma symmetry_preseves_bet1 : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' -> betweenNonStrict M A B ->
  betweenNonStrict M A' B'.
Proof.
exact quadrilaterals.symmetry_preseves_bet1.
Qed.

Lemma symmetry_preseves_bet2 : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' -> betweenNonStrict M A' B' ->
  betweenNonStrict M A B.
Proof.
exact quadrilaterals.symmetry_preseves_bet2.
Qed.

Lemma symmetry_preserves_bet : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' ->
  (betweenNonStrict M A' B' <-> betweenNonStrict M A B).
Proof.
exact quadrilaterals.symmetry_preserves_bet.
Qed.

Lemma par_cong_mid : forall A B A' B',
  parallel A B A' B' -> congruent A B A' B' ->
  exists M, midpoint M A A' /\ midpoint M B B' \/
            midpoint M A B' /\ midpoint M B A'.
Proof.
exact quadrilaterals_inter_dec.par_cong_mid.
Qed.

Lemma perp_not_eq_3 : forall A B C,
  perpendicular A B B C -> A <> C.
Proof.
intros A B C HPerp HAC; subst C.
destruct (perp_not_col2 A B B A HPerp) as [HN|HN]; apply HN; Col.
Qed.

Lemma per_diff : forall A B A' B' P,
  ~ collinear A B A' -> rightAngle A A' P -> rightAngle B B' P -> B' <> P ->
  A' <> B'.
Proof.
intros A B A' B' P HNCol HPer1 HPer2 HB'P HA'B'; subst B'.
apply HNCol, per2__col with P; assumption.
Qed.

(** A', B' and C' are the orthogonal projections of A, B and C on P Q. *)

Lemma per_preserves_bet : forall P Q A B C A' B' C',
  P <> Q -> betweenNonStrict A B C ->
  rightAngle A A' P -> collinear P Q A' ->
  rightAngle B B' P -> collinear P Q B' ->
  rightAngle C C' P -> collinear P Q C' ->
  P <> A'-> P <> B' -> P <> C' ->
  betweenNonStrict A' B' C'.
Proof.
intros P Q A B C A' B' C' HPQ HBet HA HA' HB HB' HC HC' HPA' HPB' HPC'.
assert (HProj : forall X X', rightAngle X X' P -> collinear P Q X' -> P <> X' ->
                  Projp X X' P Q)
  by (intros X X' HPer HCol HPX'; apply per_projp; auto;
      apply per_col with P; Col).
apply proj_preserves_bet with A B C P Q; auto.
Qed.

Lemma out_preserves_eqo1 : forall A B P B',
  ~ collinear A B P -> onRay A B B' -> eqo A B P A B' P.
Proof.
intros A B P B' HNCol HOut.
apply eq_o_eqo, out_preserves_eq_o; auto.
Qed.

Lemma out_preserves_eqo : forall A B P B' P',
  ~ collinear A B P -> onRay A B B' -> onRay A P P' -> eqo A B P A B' P'.
Proof.
intros A B P B' P' HNC HOut1 HOut2.
apply eq_o_eqo, one_side_out_eq_o; auto; [intro; subst; Col|].
apply out_one_side; auto.
Qed.

Lemma per_one_side : forall A B P Q C C',
  A <> P -> C' <> P -> ~ collinear A B C -> collinear P Q A ->
  collinear P Q C' -> perpendicular A B P Q -> rightAngle C C' P ->
  sameSide A B C C'.
Proof.
intros A B P Q C C' HAP HC'P HNCol HCol1 HCol2 HPerp HPer.
destruct (eq_dec_points C C') as [|HCC'];
[subst; apply one_side_reflexivity; Col|].
destruct (perp_distinct A B P Q HPerp) as [HAB HPQ].
assert (HP1 : perpendicular C C' C' P) by Perp.
assert (HPerp' : perpendicular C C' P Q)
  by (apply perp_sym, perp_col with C';
      [assumption|apply perp_sym, perp_right_comm, HP1|Col]).
assert (HPar : parallel C C' A B) by (apply l12_9_2D with P Q; assumption).
apply l12_6, par_strict_symmetry.
destruct HPar as [|[_ [_ [HCol3 HCol4]]]];
[assumption|exfalso; apply HNCol; Col].
Qed.

Lemma one_side_eqo : forall A B X Y,
  sameSide A B X Y -> eqo A B X A B Y.
Proof.
intros A B X Y HOS.
apply eq_o_eqo, one_side_eq_o; auto.
apply one_side_not_col123 in HOS; intro; subst; Col.
Qed.

End Orientation.