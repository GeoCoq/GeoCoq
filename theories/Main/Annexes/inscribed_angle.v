Require Export GeoCoq.Main.Annexes.circles.
Require Export GeoCoq.Main.Annexes.half_angles.
Require Export GeoCoq.Main.Annexes.parallel_inter_dec.

Import circles.

(** Importing circles after suma restores the step of assert_diffs of Ch11
    without the cases of suma, which are added back here. *)
Ltac assert_diffs_step_ch11 ::=
  first [assert_diffs_step_ch09|assert_diffs_new_ch11|assert_diffs_new_suma].

Section Inscribed_angle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** The sum of the angles of a triangle is the flat angle. *)

Lemma trisuma__bet : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F -> betweenNonStrict D E F.
Proof.
apply alternate_interior__triangle.
unfold alternate_interior_angles_postulate; apply l12_21_a.
Qed.

Lemma bet__trisuma : forall A B C D E F,
  betweenNonStrict D E F -> A <> B -> B <> C -> A <> C -> D <> E -> E <> F ->
  sumAnglesTriangleCongruent A B C D E F.
Proof.
intros A B C D E F HBet HAB HBC HAC HDE HEF.
destruct (ex_trisuma A B C) as [P [Q [R HTri]]]; [assumption..|].
apply conga_trisuma__trisuma with P Q R; [assumption|].
destruct (trisuma_distincts A B C P Q R HTri) as [_ [_ [_ [HPQ HQR]]]].
apply conga_line; [assumption..|apply (trisuma__bet A B C), HTri|assumption].
Qed.

Lemma right_saccheris : forall A B C D, saccheri A B C D -> rightAngle A B C.
Proof.
apply postulates_in_euclidean_context; simpl;
repeat (try (left; reflexivity); right).
Qed.

Lemma not_obtuse_saccheris : ~ hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
apply not_oah; right.
unfold hypothesis_of_right_saccheri_quadrilaterals; apply right_saccheris.
Qed.

Lemma suma123231__sams : forall A B C D E F,
  sumAngles A B C B C A D E F -> sumAnglesLessThanStraightAngle D E F C A B.
Proof.
exact (t22_20 not_obtuse_saccheris).
Qed.

Lemma bet_suma__suma : forall A B C D E F G H I,
  G <> H -> H <> I -> betweenNonStrict G H I ->
  sumAngles A B C B C A D E F ->
  sumAngles D E F C A B G H I.
Proof.
intros A B C D E F G H I HGH HHI HBet HSuma.
destruct (bet__trisuma A B C G H I) as [D' [E' [F' [HSuma1 HSuma2]]]];
[assumption|assert_diffs; auto..|].
assert_diffs; apply (conga3_suma__suma D' E' F' C A B G H I); CongA.
apply (suma2__conga A B C B C A); assumption.
Qed.

Lemma suma__suppa : forall A B C D E F,
  sumAngles A B C B C A D E F -> supplementary D E F C A B.
Proof.
intros A B C D E F HSuma.
destruct (point_construction_different A B) as [A' [HBet HBA']].
apply bet_suma__suppa with A B A'; [|assumption].
apply bet_suma__suma; [assert_diffs; auto|assumption..].
Qed.

Lemma high_school_exterior_angle_theorem : forall A B C B',
  A <> B -> B <> C -> A <> C -> A <> B' -> betweenNonStrict B A B' ->
  sumAngles A B C B C A C A B'.
Proof.
intros A B C B' HAB HBC HAC HAB' HBet.
destruct (ex_suma A B C B C A) as [D [E [F HSuma]]]; auto.
apply (conga3_suma__suma A B C B C A D E F); CongA.
apply suppa2__conga123 with C A B; [apply suma__suppa, HSuma|].
apply suppa_sym, suppa_left_comm, bet__suppa; auto.
Qed.

(** If A, B and C are points on a circle where the line AB is a diameter of the
    circle, then the angle ACB is a right angle. *)

Lemma thales_theorem : forall A B C M,
  midpoint M A B -> congruent M A M C -> rightAngle A C B.
Proof.
apply rah__thales_postulate.
unfold postulate_of_right_saccheri_quadrilaterals; apply right_saccheris.
Qed.

(** In a right triangle, the midpoint of the hypotenuse is the circumcenter. *)

Lemma thales_converse_theorem : forall A B C M,
  midpoint M A B -> rightAngle A C B -> congruent M A M C.
Proof.
apply thales_postulate__thales_converse_postulate.
unfold thales_postulate; apply thales_theorem.
Qed.

Lemma thales_converse_theorem_1 : forall A B C O,
  A <> C -> B <> C -> rightAngle A C B ->
  congruent O A O B -> congruent O A O C -> Coplanar A B C O ->
  midpoint O A B.
Proof.
intros A B C O HAC HBC HPer HCong1 HCong2 HCop.
destruct (midpoint_existence A B) as [M HM].
assert (HMO : M = O); [|subst; assumption].
assert_diffs; apply (cong4_cop2__eq A C B); Cong; [|Cop..].
apply cong_commutativity, thales_converse_theorem with B; assumption.
Qed.

Lemma bet_cong__ghalfa : forall A B C B',
  B <> C -> A <> B' -> betweenNonStrict B A B' -> congruent A B A C ->
  gHalfA A B C C A B'.
Proof.
intros A B C B' HBC HAB' HBet HCong.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; intuition|].
apply ghalfa_chara; split; [apply cong__acute; auto|].
assert_diffs; apply (conga3_suma__suma A B C B C A C A B'); CongA;
[apply high_school_exterior_angle_theorem; auto|].
apply conga_left_comm, l11_44_1_a; Cong.
Qed.

(** If the angle ACB is inscribed in a circle of center O and
    C, O lie on the same side of AB, then this angle is acute. *)

Lemma onc3_os__acute : forall O P A B C,
  onCircle A O P -> onCircle B O P -> onCircle C O P -> sameSide A B O C ->
  acute A C B.
Proof.
intros O P A B C HA HB HC HOS.
destruct (midpoint_existence A B) as [M HM].
assert (HNCol : ~ collinear A B C) by (apply one_side_not_col124 with O, HOS).
assert (HNCol1 : ~ collinear A B O) by (apply one_side_not_col123 with C, HOS).
assert (HMO : M <> O) by (intro; treat_equalities; apply HNCol1; Col).
assert (HOC : O <> C) by (intro; treat_equalities; auto).
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HMA : M <> A) by (intro; treat_equalities; auto).
assert (HMB : M <> B) by (intro; treat_equalities; auto).
assert (HCong : congruent O A O C) by (apply (onc2__cong O P); assumption).
assert (HLt : lessThan M A M C).
  {
  destruct (angle_partition M O C) as [HAcute|HNAcute].
  - assert (HNCol2 : ~ collinear M O C).
      {
      intro HCol.
      destruct (acute_col__out M O C) as [_ [_ [HBet|HBet]]];
      [Col|assumption|..].
      - apply l9_9_bis in HOS; apply HOS.
        repeat split; Col; exists M; split; Col.
      - apply (le__nlt O C O M); [Le|].
        apply (cong2_lt__lt O M O P); Cong.
        apply bet_inc2__incs with A B; Circle; Between.
      }
    destruct (l8_18_existence M O C HNCol2) as [H [HCol HPerp]].
    assert (HPerp1 : perpendicular O M A B)
      by (apply mid_onc2__perp with P; auto).
    assert (HOS1 : sameSide A B C H).
      {
      apply l12_6, par_not_col_strict with C; Col.
      apply l12_9 with O M; Perp; [|Cop| |Cop].
      - apply coplanar_perm_5, col_cop__cop with B; Col; Cop.
      - apply coplanar_perm_5, col_cop__cop with A; Col; Cop.
      }
    assert (HMH : M <> H)
      by (intro; subst; apply one_side_not_col124 in HOS1; apply HOS1; Col).
    assert (HPer : rightAngle M H C)
      by (apply perp_per_1, perp_left_comm, perp_col with O; Col).
    apply lt_transitivity with H C; [|assert_diffs; apply l11_46; auto].
    apply cong_lt_per2__lt_1 with O O; Cong.
    + apply l8_2, per_col with M; Col; Perp.
    + apply perp_per_1, perp_left_comm, perp_col1 with B; Col.
    + apply bet__lt1213; auto; apply out2__bet.
      * apply (acute_col_perp__out C); [apply acute_sym|..]; Col; Perp.
      * apply (l9_19 A B); Col; apply one_side_transitivity with C; assumption.
  - apply lt_transitivity with O C; [|apply l11_46; auto].
    apply (cong2_lt__lt M A O A); Cong.
    apply l11_46; auto.
    left; apply mid_onc2__per with P B; auto.
  }
destruct HLt as [[C' [HBet HCong']] HNCong].
exists A, C', B; split; [apply thales_theorem with M; assumption|].
assert (HCC' : C <> C') by (intro; subst; apply HNCong, HCong').
assert_diffs; apply os3__lta.
- apply one_side_transitivity with M.
  + apply invert_one_side, out_one_side; [Col|apply l6_6, bet_out; Between].
  + apply out_one_side; [left; intro; apply HNCol; ColR|].
    apply l6_6, bet_out; Between.
- apply out_one_side_1 with M; Col; apply l6_6, bet_out; auto.
- apply one_side_transitivity with M.
  + apply invert_one_side, out_one_side; [Col|apply l6_6, bet_out; Between].
  + apply out_one_side; [left; intro; apply HNCol; ColR|].
    apply l6_6, bet_out; Between.
Qed.

Lemma inscribed_angle_aux : forall O P A B C,
  onCircle A O P -> onCircle B O P -> onCircle C O P ->
  sameSide A B O C -> oppositeSides O C A B ->
  gHalfA A C B A O B.
Proof.
intros O P A B C HA HB HC HOS HTS.
destruct (segment_construction C O O P) as [C' [HBet HCong']].
assert (HOC' : O <> C')
  by (intro; treat_equalities; destruct HTS as [_ [HNC _]]; apply HNC; Col).
assert (HCong := onc2__cong O P).
assert_diffs;
apply suma_preserves_ghalfa with A C C' C' C B A O C' C' O B.
- apply (onc3_os__acute O P); assumption.
- apply ts__suma, invert_two_sides, col_two_sides with O; Side; Col.
- apply ts__suma, invert_two_sides, col_two_sides with C; Col.
- apply ghalfa_out4__ghalfa with A O A C'; try apply out_trivial; auto;
  [apply l6_6, bet_out|apply ghalfa_left_comm, bet_cong__ghalfa]; auto.
- apply ghalfa_out4__ghalfa with O B C' B; try apply out_trivial; auto;
  [apply l6_6, bet_out|apply ghalfa_right_comm, bet_cong__ghalfa]; auto.
Qed.

Lemma inscribed_angle_aux1 : forall O P A B C,
  onCircle A O P -> onCircle B O P -> onCircle C O P ->
  sameSide A B O C -> sameSide O C A B ->
  gHalfA A C B A O B.
Proof.
assert (Haux : forall O P A B C,
          onCircle A O P -> onCircle B O P -> onCircle C O P ->
          sameSide A B O C -> sameSide O C A B -> sameSide O B A C ->
          gHalfA A C B A O B).
  {
  intros O P A B C HA HB HC HOS1 HOS2 HOS3.
  destruct (chord_completion O P C O) as [C' [HC' HBet]]; Circle.
  assert (HC'O : C' <> O)
    by (intro; treat_equalities;
        apply (one_side_not_col123 _ _ _ _ HOS1); Col).
  assert (HTS : oppositeSides O B A C').
    {
    apply l9_8_2 with C; [|Side].
    apply one_side_not_col124 in HOS3.
    repeat split; [Col|intro; apply HOS3; ColR|exists O; split; Col].
    }
  assert (HCong := onc2__cong O P).
  assert_diffs;
  apply acute_ghalfa2_sams_suma2__ghalfa123 with B C O A C O B O C' A O C'.
  - repeat split; auto; [right; intro; assert_cols; assert_ncols; Col|].
    exists C'; split; CongA.
    repeat split; [Side| |Cop].
    apply l9_9_bis, invert_one_side, one_side_symmetry, os_ts1324__os; [|Side].
    apply col_one_side with C; Col; Side.
  - apply (onc3_os__acute O P); assumption.
  - exists O; repeat (split; CongA); [|Cop].
    apply l9_9, invert_two_sides, l9_31; Side.
  - exists C'; repeat (split; CongA); [Side|Cop].
  - apply ghalfa_left_comm, bet_cong__ghalfa; auto.
  - apply ghalfa_left_comm, bet_cong__ghalfa; auto.
  }
intros O P A B C HA HB HC HOS1 HOS2.
assert (HNC1 : ~ collinear A B O) by (apply one_side_not_col123 with C, HOS1).
assert (HNC2 : ~ collinear O C A) by (apply one_side_not_col123 with B, HOS2).
assert (HNC3 : ~ collinear O C B) by (apply one_side_not_col124 with A, HOS2).
destruct (cop__one_or_two_sides O B A C) as [HTS|HOS3]; Col; Cop.
- apply ghalfa_comm, Haux with P; auto;
  [..|apply one_side_symmetry, os_ts1324__os]; Side.
- apply Haux with P; assumption.
Qed.

(** Euclid Book III Prop 20:
    In a circle the angle at the centre is double of the angle at the
    circumference, when the angles have the same circumference as base. *)

Lemma inscribed_angle : forall O P A B C,
  onCircle A O P -> onCircle B O P -> onCircle C O P -> sameSide A B O C ->
  gHalfA A C B A O B.
Proof.
intros O P A B C HA HB HC HOS.
assert (HCong := onc2__cong O P).
assert (HNC1 : ~ collinear A B O) by (apply one_side_not_col123 with C, HOS).
assert (HNC2 : ~ collinear A B C) by (apply one_side_not_col124 with O, HOS).
assert (HOC : O <> C) by (intro; treat_equalities; apply HNC1; Col).
assert (HAC : A <> C) by (intro; subst; apply HNC2; Col).
assert (HBC : B <> C) by (intro; subst; apply HNC2; Col).
destruct (col_dec A O C) as [HCol1|HNCol1].
- assert (HBet : betweenNonStrict C O A)
    by (apply col_inc_onc2__bet with O P; Col; Circle).
  assert_diffs; apply ghalfa_right_comm, ghalfa_out4__ghalfa with O B B A;
  try apply out_trivial; auto; [apply l6_6, bet_out; auto|].
  apply bet_cong__ghalfa; auto.
- destruct (col_dec B O C) as [HCol2|HNCol2].
  + assert (HBet : betweenNonStrict C O B)
      by (apply col_inc_onc2__bet with O P; Col; Circle).
    assert_diffs; apply ghalfa_left_comm, ghalfa_out4__ghalfa with O A A B;
    try apply out_trivial; auto; [apply l6_6, bet_out; auto|].
    apply bet_cong__ghalfa; auto.
  + destruct (cop__one_or_two_sides O C A B) as [HTS|HOS2]; Cop.
    * apply inscribed_angle_aux with P; assumption.
    * apply inscribed_angle_aux1 with P; assumption.
Qed.

Lemma diam_onc2_ts__suppa : forall O P A B C C',
  onCircle A O P -> onCircle B O P -> diameter C C' O P ->
  oppositeSides A B C C' ->
  supplementary A C B A C' B.
Proof.
intros O P A B C C' HA HB [HBet [HC HC']] HTS.
assert (HCong := onc2__cong O P).
assert (HMid : midpoint O C C') by (split; Cong).
destruct (ts_distincts A B C C' HTS) as [HAB [HAC [HAC' [HBC [HBC' HCC']]]]].
assert (HNColA : ~ collinear C C' A) by (apply (onc3__ncol O P); auto).
assert (HNColB : ~ collinear C C' B) by (apply (onc3__ncol O P); auto).
assert (HSumaA : sumAngles A C C' C C' A C A C')
  by (apply cong_mid__suma with O; auto).
assert (HSumaB : sumAngles B C C' C C' B C B C')
  by (apply cong_mid__suma with O; auto).
assert (HPerA : rightAngle C A C') by (apply thales_theorem with O; auto).
assert (HPerB : rightAngle C B C') by (apply thales_theorem with O; auto).
assert (HOC : O <> C) by (intro; treat_equalities; auto).
assert (HOC' : O <> C') by (intro; treat_equalities; auto).
assert (HSuma : sumAngles C A C' C B C' C O C')
  by (apply bet_per2__suma; auto).
apply bet_suma__suppa with C O C'; [|assumption].
destruct (ex_suma C A C' C' C B) as [D [E [F HSuma1]]]; auto.
assert (HTS2 : oppositeSides C C' A B)
  by (apply (chord_intersection O P); assumption).
assert (HTS3 : oppositeSides C' C A B) by (apply invert_two_sides, HTS2).
assert (HAcute1 : acute C' C A)
  by (apply acute_out2__acute with O A;
      [apply l6_6, bet_out|apply out_trivial|apply cong__acute]; auto).
assert (HAcute2 : acute C' C B)
  by (apply acute_out2__acute with O B;
      [apply l6_6, bet_out|apply out_trivial|apply cong__acute]; auto).
assert (HAcute3 : acute C C' A)
  by (apply acute_out2__acute with O A;
      [apply l6_6, bet_out; Between|apply out_trivial|apply cong__acute];
      auto).
assert (HAcute4 : acute C C' B)
  by (apply acute_out2__acute with O B;
      [apply l6_6, bet_out; Between|apply out_trivial|apply cong__acute];
      auto).
assert (HSuma2 : sumAngles A C B A C' C D E F)
  by (apply suma_sym, suma_assoc_1 with A C C' C' C B C A C'; SumA).
assert (HSams : sumAnglesLessThanStraightAngle A C B A C' C)
  by (apply sams_sym, sams_assoc_1 with A C C' C' C B C A C'; SumA).
apply suma_assoc_1 with A C' C C C' B D E F; [SumA..|].
apply suma_assoc_2 with C A C' B C C' C B C'; SumA.
Qed.

(** In a circle the angle at the centre is double of the angle at the
    circumference. *)

Lemma inscribed_angle_1 : forall O P A B C,
  A <> B -> B <> C -> A <> C -> inscribedTriangle A B C O P ->
  sumAngles A C B A C B A O B.
Proof.
intros O P A B C HAB HBC HAC [HA [HB [HC HCop]]].
assert (HNC : ~ collinear A B C) by (apply (onc3__ncol O P); auto).
destruct (col_dec A B O) as [HCol|HNCol].
- assert (HMid : midpoint O A B) by (apply col_onc2__mid with P; auto).
  assert (HPer : rightAngle A C B)
    by (apply thales_theorem with O; auto; apply cong_transitivity with O P;
        Cong).
  assert_diffs; apply bet_per2__suma; Between.
- destruct (cop__one_or_two_sides A B O C) as [HTS|HOS]; Col; Cop.
  + destruct (chord_completion O P C O) as [C' [HC' HBet]]; Circle.
    assert (HTS' : oppositeSides A B C' C)
      by (apply l9_2, bet_ts__ts with O; Side).
    assert (HSuppa : supplementary A C' B A C B)
      by (apply (diam_onc2_ts__suppa O P); [..|repeat split|]; Between).
    apply (suma_suppa2__suma A C' B A C' B); [assumption|assumption|].
    apply ghalfa__suma, inscribed_angle with P; [assumption..|].
    exists C; split; assumption.
  + apply ghalfa__suma, inscribed_angle with P; assumption.
Qed.

(** If two angles ACB and ADB are inscribed in the same circle,
    then they are either congruent or supplementary. *)

Lemma cop2_onc4__or_conga_suppa : forall O P A B C C',
  A <> B -> B <> C -> A <> C -> B <> C' -> A <> C' ->
  inscribedTriangle A B C O P -> inscribedTriangle A B C' O P ->
  congruentAngles A C B A C' B \/ supplementary A C B A C' B.
Proof.
intros O P A B C C' HAB HBC HAC HBC' HAC' HIns HIns'.
apply suma2__or_conga_suppa with A O B;
apply inscribed_angle_1 with P; assumption.
Qed.

(** If the angle ACB is inscribed in a circle of center O and
    C, O lie on opposite sides of AB, then this angle is obtuse. *)

Lemma onc3_ts__obtuse : forall O P A B C,
  onCircle A O P -> onCircle B O P -> onCircle C O P -> oppositeSides A B O C ->
  obtuse A C B.
Proof.
intros O P A B C HA HB HC HTS.
destruct (chord_completion O P C O) as [C' [HC' HBet]]; Circle.
assert (HTS' : oppositeSides A B C C') by (apply bet_ts__ts with O; Side).
apply (acute_suppa__obtuse A C' B).
- apply (onc3_os__acute O P); [assumption..|exists C; split; Side].
- apply (diam_onc2_ts__suppa O P); [..|repeat split|]; Between; Side.
Qed.

(** Euclid Book III Prop 21:
    In a circle the angles in the same segment are equal to one another. *)

Lemma cop_onc4_os__conga : forall O P A B C C',
  inscribedTriangle A B C O P -> onCircle C' O P -> sameSide A B C C' ->
  congruentAngles A C B A C' B.
Proof.
intros O P A B C C' [HA [HB [HC HCop]]] HC' HOS.
assert (HNC : ~ collinear A B C) by (apply one_side_not_col123 with C', HOS).
assert (HNC' : ~ collinear A B C') by (apply one_side_not_col124 with C, HOS).
destruct (col_dec A B O) as [HCol|HNCol].
- assert_diffs.
  assert (HMid : midpoint O A B) by (apply col_onc2__mid with P; auto).
  apply l11_16; auto; apply thales_theorem with O; Col;
  apply cong_transitivity with O P; Cong.
- destruct (cop__one_or_two_sides A B O C) as [HTS|HOS1]; Col; Cop.
  + assert_diffs.
    destruct (cop2_onc4__or_conga_suppa O P A B C C') as [|HSuppa]; auto;
    [split; [|split; [|split]]; assumption
    |split; [|split; [|split]]; trivial;
     apply coplanar_trans_1 with C; Col; Cop|].
    exfalso; apply (nlta A C' B), acute_obtuse__lta.
    * apply (obtuse_suppa__acute A C B); [apply (onc3_ts__obtuse O P)|];
      assumption.
    * apply (onc3_ts__obtuse O P); [assumption..|].
      apply l9_2, l9_8_2 with C; Side.
  + apply ghalfa2__conga_2 with A O B;
    apply inscribed_angle with P; [assumption..|].
    apply one_side_transitivity with C; Side.
Qed.

(** Euclid Book III Prop 22:
    The opposite angles of quadrilaterals in circles are equal to two right
    angles. *)

Lemma cop_onc4_ts__suppa : forall O P A B C C',
  inscribedTriangle A B C O P -> onCircle C' O P -> oppositeSides A B C C' ->
  supplementary A C B A C' B.
Proof.
intros O P A B C C' [HA [HB [HC HCop]]] HC' HTS.
revert C C' HC HCop HC' HTS.
assert (Haux : forall C C',
          onCircle C O P -> onCircle C' O P -> oppositeSides A B C C' ->
          sameSide A B O C ->
          supplementary A C B A C' B).
  {
  intros C C' HC HC' HTS HOS.
  assert (HNC : ~ collinear C A B) by (destruct HTS; assumption).
  assert (HCop : Coplanar A B C' O) by (apply coplanar_trans_1 with C; Cop).
  assert_diffs;
  destruct (cop2_onc4__or_conga_suppa O P A B C C') as [HCongA|];
  try (split; [|split; [|split]]); Cop.
  exfalso.
  assert (HLtA : lessThanAngles A C B A C' B);
  [|destruct HLtA as [_ HN]; apply HN, HCongA].
  apply acute_obtuse__lta; [apply (onc3_os__acute O P); assumption|].
  apply (onc3_ts__obtuse O P); [assumption..|].
  apply l9_8_2 with C; Side.
  }
intros C C' HC HCop HC' HTS.
assert (HNC : ~ collinear C A B) by (destruct HTS; assumption).
destruct (col_dec A B O) as [HCol|HNCol].
- assert (HMid : midpoint O A B)
    by (assert_diffs; apply col_onc2__mid with P; auto).
  destruct HTS as [_ [HNC' _]].
  assert_diffs; apply per2__suppa; auto; apply thales_theorem with O; trivial;
  apply onc2__cong with P; assumption.
- destruct (cop__one_or_two_sides A B O C) as [HTS'|HOS]; Col; Cop.
  apply suppa_sym, Haux; [..|exists C; split]; Side.
Qed.

(** If the angle ACB is acute and inscribed in a circle of center O,
    then C and O lie on the same side of AB. *)

Lemma acute_cop_onc3__os : forall O P A B C,
  A <> B -> inscribedTriangle A B C O P -> acute A C B ->
  sameSide A B O C.
Proof.
intros O P A B C HAB [HA [HB [HC HCop]]] HAcute.
assert (HAC : A <> C) by (assert_diffs; auto).
assert (HBC : B <> C) by (assert_diffs; auto).
assert (HNC : ~ collinear A B C) by (apply (onc3__ncol O P); auto).
apply coplanar_perm_1 in HCop.
apply cop_nts__os; Col; intro HAbs; apply (nlta A C B).
- apply acute_per__lta; auto.
  apply thales_theorem with O; [apply col_onc2__mid with P; Col|].
  apply (onc2__cong O P); assumption.
- apply acute_obtuse__lta; [assumption|].
  apply (onc3_ts__obtuse O P); assumption.
Qed.

(** If the angle ACB is obtuse and inscribed in a circle of center O,
    then C and O lie on opposite sides of AB. *)

Lemma cop_obtuse_onc3__ts : forall O P A B C,
  inscribedTriangle A B C O P -> obtuse A C B ->
  oppositeSides A B O C.
Proof.
intros O P A B C [HA [HB [HC HCop]]] HObtuse.
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HAC : A <> C) by (assert_diffs; auto).
assert (HBC : B <> C) by (assert_diffs; auto).
assert (HNC : ~ collinear A B C) by (apply (onc3__ncol O P); auto).
apply coplanar_perm_1 in HCop.
apply cop_nos__ts; Col; intro HAbs; apply (nlta A C B).
- apply obtuse_per__lta; auto.
  apply thales_theorem with O; [apply col_onc2__mid with P; Col|].
  apply (onc2__cong O P); assumption.
- apply acute_obtuse__lta; [|assumption].
  apply (onc3_os__acute O P); assumption.
Qed.

(** If the angles ACB and ADB are congruent and inscribed in the same circle,
    then C and D lie on the same side of AB. *)

Lemma conga_cop2_onc4__os : forall O P A B C D,
  ~ collinear A B O ->
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  Coplanar A B O C -> Coplanar A B O D -> congruentAngles A C B A D B ->
  sameSide A B C D.
Proof.
intros O P A B C D HNCol HA HB HC HD HCopC HCopD HCongA.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HInsC : inscribedTriangle A B C O P)
  by (split; [|split; [|split]]; Cop).
assert (HInsD : inscribedTriangle A B D O P)
  by (split; [|split; [|split]]; Cop).
destruct (angle_partition A C B) as [HAcute|[HPer|HObtuse]].
- apply one_side_transitivity with O; [apply one_side_symmetry|];
  apply acute_cop_onc3__os with P; Cop.
  apply (acute_conga__acute A C B); assumption.
- exfalso; apply HNCol, col_permutation_1, midpoint_col.
  assert (HCong := onc2__cong O P).
  assert_diffs; apply thales_converse_theorem_1 with C; Cop.
- exists O; split; apply l9_2; apply cop_obtuse_onc3__ts with P; Cop.
  apply (conga_obtuse__obtuse A C B); assumption.
Qed.

(** If the angles ACB and ADB are supplementary and inscribed in the same
    circle, then C and D lie on opposite sides of AB. *)

Lemma cop2_onc4_suppa__ts : forall O P A B C D,
  ~ collinear A B O ->
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  Coplanar A B O C -> Coplanar A B O D -> supplementary A C B A D B ->
  oppositeSides A B C D.
Proof.
intros O P A B C D HNCol HA HB HC HD HCopC HCopD HSuppa.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HInsC : inscribedTriangle A B C O P)
  by (split; [|split; [|split]]; Cop).
assert (HInsD : inscribedTriangle A B D O P)
  by (split; [|split; [|split]]; Cop).
destruct (angle_partition A C B) as [HAcute|[HPer|HObtuse]].
- apply l9_8_2 with O.
  + apply cop_obtuse_onc3__ts with P; Cop.
    apply (acute_suppa__obtuse A C B); assumption.
  + apply acute_cop_onc3__os with P; Cop.
- exfalso; apply HNCol, col_permutation_1, midpoint_col.
  assert (HCong := onc2__cong O P).
  assert_diffs; apply thales_converse_theorem_1 with C; Cop.
- apply l9_2, l9_8_2 with O; [apply cop_obtuse_onc3__ts with P; Cop|].
  apply acute_cop_onc3__os with P; Cop.
  apply (obtuse_suppa__acute A C B); assumption.
Qed.

(** Non degenerated triangles can be circumscribed. *)

Lemma triangle_circumscription : forall A B C,
  ~ collinear A B C ->
  exists CC, congruent A CC B CC /\ congruent A CC C CC /\ Coplanar A B C CC.
Proof.
apply postulates_in_euclidean_context; simpl;
repeat (try (left; reflexivity); right).
Qed.

(** Euclid Book III Prop 23:
    On the same straight line there cannot be constructed
    two similar and unequal segments of circles on the same side. *)

Lemma conga_cop_onc6_os__eqc : forall A B C D O P O' P',
  inscribedTriangle A B C O P -> inscribedTriangle A B D O' P' ->
  sameSide A B C D -> congruentAngles A C B A D B ->
  EqC O P O' P'.
Proof.
intros A B C D O P O' P' HIns HIns' HOS HCongA.
assert (Hdup := HIns); destruct Hdup as [HA [HB [HC HCop]]].
assert (Hdup := HIns'); destruct Hdup as [HA' [HB' [HD' HCop']]].
apply eqc_chara.
assert (HOO' : O = O');
[|split; [assumption|]; subst O'; apply cong_transitivity with O A; Cong].
assert (HNCol : ~ collinear A B C) by (apply one_side_not_col123 with D, HOS).
assert (HNCol' : ~ collinear A B D) by (apply one_side_not_col124 with C, HOS).
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HAC : A <> C) by (intro; subst; apply HNCol; Col).
assert (HBC : B <> C) by (intro; subst; apply HNCol; Col).
assert (HAD : A <> D) by (intro; subst; apply HNCol'; Col).
assert (HBD : B <> D) by (intro; subst; apply HNCol'; Col).
assert (HCong := onc2__cong O P).
assert (HCong' := onc2__cong O' P').
destruct (col_dec A B O) as [HCol|HNCol1].
- assert (HMid : midpoint O A B) by (apply col_onc2__mid with P; assumption).
  apply (l7_17 A B); [assumption|].
  apply thales_converse_theorem_1 with D; auto.
  apply (l11_17 A C B); [|assumption].
  apply thales_theorem with O; auto.
- destruct (midpoint_existence A B) as [M HM].
  assert (HOS1 : sameSide A B O O').
    {
    destruct (angle_partition A C B) as [HAcute|[HPer|HObtuse]].
    - apply one_side_transitivity with C;
      [apply acute_cop_onc3__os with P; auto|].
      apply one_side_transitivity with D; [assumption|apply one_side_symmetry].
      apply acute_cop_onc3__os with P'; auto.
      apply (acute_conga__acute A C B); assumption.
    - exfalso; apply HNCol1, col_permutation_1, midpoint_col.
      apply thales_converse_theorem_1 with C; auto.
    - exists C; split; [apply cop_obtuse_onc3__ts with P; auto|].
      apply l9_2, l9_8_2 with D; [apply l9_2|Side].
      apply cop_obtuse_onc3__ts with P'; auto.
      apply (conga_obtuse__obtuse A C B); assumption.
    }
  assert (HNCol1' : ~ collinear A B O')
    by (apply one_side_not_col124 with O, HOS1).
  assert (HAM : A <> M) by (intro; treat_equalities; auto).
  assert (HBM : B <> M) by (intro; treat_equalities; auto).
  destruct (bet_cop_onc2__ex_onc_os_out O P A B C M)
    as [C1 [HOutC1 [HC1 HOSC1]]]; Between; Col.
  destruct (bet_cop_onc2__ex_onc_os_out O' P' A B D M)
    as [D1 [HOutD1 [HD1 HOSD1]]]; Between; Col.
  assert (HNCol2 : ~ collinear A B C1)
    by (apply one_side_not_col124 with C; assumption).
  assert (HNCol2' : ~ collinear A B D1)
    by (apply one_side_not_col124 with D; assumption).
  assert (HOM : O <> M) by (intro; subst; apply HNCol1; Col).
  assert (HO'M : O' <> M) by (intro; subst; apply HNCol1'; Col).
  assert (HOut : onRay M C1 D1).
    {
    apply (l9_19 A B); [Col| |apply one_side_transitivity with C;
                             [|apply one_side_transitivity with D]; Side].
    assert (HCol : collinear O O' M); [|ColR].
    apply (cop_per2__col A); auto;
    [|apply mid_onc2__per with P B; auto|apply mid_onc2__per with P' B; auto].
    apply coplanar_trans_1 with B; Col; [|Cop].
    apply coplanar_trans_1 with C; Col; [Cop|].
    apply coplanar_perm_12, coplanar_trans_1 with D; Col; Cop.
    }
  destruct (eq_dec_points C1 D1) as [|HC1D1].
  + subst D1; assert_diffs.
    apply (cong4_cop2__eq A B C1); Cong; exists M; left; split; Col.
  + assert (HCongA1 : congruentAngles A C1 B A C B)
      by (apply (cop_onc4_os__conga O P);
          [split; [|split; [|split]]; [..|exists M; left; split; Col]|..];
          Side).
    assert (HCongA2 : congruentAngles A D1 B A D B)
      by (apply (cop_onc4_os__conga O' P');
          [split; [|split; [|split]]; [..|exists M; left; split; Col]|..];
          Side).
    assert (HOutA : onRay A B M) by (apply l6_6, bet_out; Between).
    assert (HOutB : onRay B A M) by (apply l6_6, bet_out; Between).
    assert (Hdup := HOut); destruct Hdup as [HMC1 [HMD1 [HBet|HBet]]]; exfalso.
    * apply (lta_not_conga A D B A C B); CongA.
      apply (conga_preserves_lta A D1 B A C1 B); [assumption..|].
      assert (HOut' : onRay D1 M C1) by (apply l6_6, bet_out; Between).
      apply os3__lta; [|apply one_side_symmetry, l9_19 with M; Col|];
      apply one_side_transitivity with M;
      [apply invert_one_side, out_one_side; Col
      |apply out_one_side; [left; intro; apply HNCol2'; ColR|assumption]
      |apply invert_one_side, out_one_side; Col
      |apply out_one_side; [left; intro; apply HNCol2'; ColR|assumption]].
    * apply (lta_not_conga A C B A D B); [|assumption].
      apply (conga_preserves_lta A C1 B A D1 B); [assumption..|].
      assert (HOut' : onRay C1 M D1) by (apply l6_6, bet_out; Between).
      apply os3__lta; [|apply l9_19 with M; Col|];
      apply one_side_transitivity with M;
      [apply invert_one_side, out_one_side; Col
      |apply out_one_side; [left; intro; apply HNCol2; ColR|assumption]
      |apply invert_one_side, out_one_side; Col
      |apply out_one_side; [left; intro; apply HNCol2; ColR|assumption]].
Qed.

Lemma conga_cop_onc3_os__onc : forall A B C D O P,
  inscribedTriangle A B C O P -> sameSide A B C D ->
  congruentAngles A C B A D B ->
  onCircle D O P.
Proof.
intros A B C D O P HIns HOS HCongA.
destruct (triangle_circumscription A B D) as [O' [HCong1 [HCong2 HCop]]];
[apply one_side_not_col124 with C, HOS|].
assert (HIns' : inscribedTriangle A B D O' A)
  by (repeat split; unfold onCircle; Cong; Cop).
apply (conga_cop_onc6_os__eqc A B C D O P O' A); [assumption..|apply HIns'].
Qed.

(** If the angles ACB and ADB are congruent and C, D lie on the same side of
    AB, then A, B, C and D are concyclic. *)

Lemma conga_os__concyclic : forall A B C D,
  sameSide A B C D -> congruentAngles A C B A D B -> concyclic A B C D.
Proof.
intros A B C D HOS HCongA.
split; [apply os__coplanar, HOS|].
destruct (triangle_circumscription A B C) as [O [HCong1 [HCong2 HCop]]];
[apply one_side_not_col123 with D, HOS|].
assert (HIns : inscribedTriangle A B C O A)
  by (repeat split; unfold onCircle; Cong; Cop).
exists O, A; assert (Hdup := HIns); destruct Hdup as [HA [HB [HC _]]].
repeat split; [assumption..|].
apply (conga_cop_onc3_os__onc A B C); assumption.
Qed.

(** If the angles ACB and ADB are supplementary and C, D lie on opposite sides
    of AB, then A, B, C and D are concyclic. *)

Lemma suppa_ts__concyclic : forall A B C D,
  oppositeSides A B C D -> supplementary A C B A D B -> concyclic A B C D.
Proof.
intros A B.
assert (Haux : forall C D, oppositeSides A B C D -> obtuse A C B ->
                 supplementary A C B A D B -> concyclic A B C D).
  {
  intros C D HTS HObtuse HSuppa.
  split; [apply ts__coplanar, HTS|].
  assert (HNCol : ~ collinear A B C) by (destruct HTS; Col).
  destruct (triangle_circumscription A B C HNCol)
    as [O [HCong1 [HCong2 HCop]]].
  assert (HIns : inscribedTriangle A B C O A)
    by (repeat split; unfold onCircle; Cong; Cop).
  exists O, A; assert (Hdup := HIns); destruct Hdup as [HA [HB [HC _]]].
  repeat split; [assumption..|].
  destruct (chord_completion O A C O) as [C' [HC' HBet]]; Circle.
  assert (HTS' : oppositeSides A B C C')
    by (apply bet_ts__ts with O; [apply l9_2, cop_obtuse_onc3__ts with A|];
        assumption).
  apply (conga_cop_onc3_os__onc A B C' D O A).
  - repeat split; [assumption..|].
    apply coplanar_trans_1 with C; Col; Cop.
  - exists C; split; Side.
  - apply (suppa2__conga456 A C B); [|assumption].
    apply (cop_onc4_ts__suppa O A); assumption.
  }
intros C D HTS HSuppa.
assert (HCop : Coplanar A B C D) by (apply ts__coplanar, HTS).
assert (Hdup := HTS); destruct Hdup as [HNCol1 [HNCol2 _]].
assert_diffs; destruct (angle_partition A C B) as [HAcute|[HPer|HObtuse]].
- destruct (Haux D C) as [_ [O [P HOnc]]]; [Side| |apply suppa_sym, HSuppa|].
  + apply (acute_suppa__obtuse A C B); assumption.
  + split; [assumption|exists O, P; spliter; repeat split; assumption].
- split; [assumption|].
  destruct (midpoint_existence A B) as [M HM].
  exists M, A; unfold onCircle; repeat split; [Cong..| |];
  apply cong_symmetry, thales_converse_theorem with B; auto.
  apply (per_suppa__per A C B); assumption.
- apply Haux; assumption.
Qed.

(** In a convex quadrilateral, if two opposite angles are supplementary
    then the two other angles are also supplementary. *)

Lemma suppa_ts2__suppa : forall A B C D,
  oppositeSides A C B D -> oppositeSides B D A C ->
  supplementary A B C A D C ->
  supplementary B A D B C D.
Proof.
intros A B C D HTS1 HTS2 HSuppa.
destruct (concyclic_aux A C B D) as [O [P [[HA [HC [HB HCop]]] HD]]];
[apply suppa_ts__concyclic; assumption|].
apply (cop_onc4_ts__suppa O P); [|assumption..].
repeat split; [assumption..|].
apply coplanar_perm_2, coplanar_trans_1 with C; [destruct HTS1; Col|Cop..].
Qed.

End Inscribed_angle.

Section Inscribed_angle_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma chord_par_diam : forall O P A B C C' A' U,
  O <> P -> ~ collinear A B C' -> diameter C C' O P -> midpoint A' A C' ->
  onCircle A O P -> onCircle B O P -> collinear A B U ->
  perpendicular O U A B -> parallel A C' O U ->
  B = C.
Proof.
intros O P A B C C' A' U HOP HNCol HDiam HA' HA HB HCol HPerp HPar.
assert (HPerp' : perpendicular A B A C')
  by (apply perp_sym, (par_perp__perp O U A C' A B); Par).
assert (HMid : midpoint O B C').
  {
  assert (Hdup := HDiam); destruct Hdup as [_ [HC HC']].
  apply thales_converse_theorem_1 with A;
  [intro; subst; apply HNCol; Col|intro; subst; apply HNCol; Col
  |apply perp_per_1; Perp|apply cong_transitivity with O P; Cong
  |apply cong_transitivity with O P; Cong|apply all_coplanar].
  }
apply (symmetric_point_uniqueness C' O); [Midpoint|].
apply l7_2, (diam__midpoint O P), HDiam.
Qed.

End Inscribed_angle_2.