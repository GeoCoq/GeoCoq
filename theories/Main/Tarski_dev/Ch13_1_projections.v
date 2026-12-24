(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Annexes.suma.
Require Export GeoCoq.Main.Annexes.parallel.

Section T13.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma per13_preserves_bet : forall A B C A' C',
  betweenNonStrict A B C -> collinear A' B C' ->
  rightAngle B A' A -> rightAngle B C' C -> betweenNonStrict A' B C'.
Proof.
intros A B C A' C' HB HC [A'' [HM1 HC1]] [C'' [HM2 HC2]].
destruct (eq_dec_points B A') as [|HBA']; [subst A'; Between|].
destruct (eq_dec_points B C') as [|HBC']; [subst C'; Between|].
assert (HR1 : reflection A A'' B A')
  by (apply l10_4, cong_midpoint__image; assumption).
assert (HR2 : reflection C C'' B A').
  {
  assert (HR2 : reflection C'' C B C')
    by (apply cong_midpoint__image; assumption).
  apply is_image_is_image_spec in HR2; [|auto].
  destruct HR2 as [[M [HM HCM]] HP]; apply l10_4, is_image_is_image_spec;
  [auto|split; [exists M; split; [assumption|ColR]|]].
  destruct HP as [HP|]; [left; apply (perp_col _ C'); Col|right; assumption].
  }
apply (l7_22 A C A'' C'' B A' C'); [exact HB| |Cong|Cong|Midpoint|Midpoint].
apply (image_gen_preserves_bet A B C _ _ _ B A'); [..|exact HB];
[exact HR1|apply image_triv|exact HR2].
Qed.

Lemma l13_1_aux : forall A B C P Q R,
  ~ collinear A B C -> midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  exists X Y, perpendicularAt R X Y A B /\ perpendicular X Y P Q /\
              Coplanar A B C X /\ Coplanar A B C Y.
Proof.
intros A B C P Q R HNC MBC MAC MAB.
assert (HAB : A <> B) by (intro; subst; apply HNC; Col).
assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
assert (HPC : P <> C) by (intro; treat_equalities; auto).
assert (HQC : Q <> C) by (intro; treat_equalities; auto).
assert (HPQ : P <> Q)
  by (intro; subst; apply HAB; apply (l7_9 A B Q C); Midpoint).
assert (HNC1 : ~ collinear P Q C) by (intro; apply HNC; assert_cols; ColR).
assert (HNC2 : ~ collinear P Q A) by (intro; apply HNC1; assert_cols; ColR).
assert (HNC3 : ~ collinear P Q B) by (intro; apply HNC1; assert_cols; ColR).
destruct (l8_18_existence P Q C HNC1) as [C' [HC'1 HC'2]].
destruct (symmetric_point_construction C' Q) as [A' HA'].
destruct (symmetric_point_construction C' P) as [B' HB'].
assert (Hsym : forall M Z Z', collinear P Q M -> collinear P Q Z ->
                 midpoint M Z Z' -> collinear P Q Z').
  {
  intros M Z Z' HM HZ HZ'.
  destruct (eq_dec_points M Z) as [|HMZ]; [treat_equalities; Col|].
  apply midpoint_col in HZ'; ColR.
  }
assert (HCA' : collinear P Q A') by (apply (Hsym Q C'); Col).
assert (HCB' : collinear P Q B') by (apply (Hsym P C'); Col).
assert (HperC : forall Z, collinear P Q Z -> rightAngle C C' Z).
  {
  intros Z HZ; destruct (eq_dec_points Z C'); [subst; apply l8_5|].
  apply l8_2, perp_per_1, perp_left_comm, (perp_col2 P Q); Col; Perp.
  }
assert (HperA : forall Z, collinear P Q Z -> rightAngle A A' Z).
  {
  intros Z HZ; destruct (symmetric_point_construction Z Q) as [Z' HZ'].
  apply (midpoint_preserves_per C C' Z' A A' Z Q);
  [apply HperC, (Hsym Q Z); Col|Midpoint..].
  }
assert (HperB : forall Z, collinear P Q Z -> rightAngle B B' Z).
  {
  intros Z HZ; destruct (symmetric_point_construction Z P) as [Z' HZ'].
  apply (midpoint_preserves_per C C' Z' B B' Z P);
  [apply HperC, (Hsym P Z); Col|Midpoint..].
  }
assert (HCong1 : congruent A A' B B')
  by (apply (cong_transitivity _ _ C C');
      [apply (l7_13 Q)|apply cong_symmetry, (l7_13 P)]; Midpoint).
assert (HA'B' : A' <> B')
  by (intro; subst; apply HPQ, (l7_17 C' B'); assumption).
destruct (midpoint_existence A' B') as [X HX].
assert (HCX : collinear P Q X) by (apply midpoint_col in HX; ColR).
assert (HXA' : X <> A') by (intro; treat_equalities; auto).
assert (HXR : X <> R).
  {
  intro; subst X; apply (one_side_not_col124 P Q A R); [|Col].
  apply (l9_17 _ _ B); [|Between].
  apply (l9_8_1 _ _ _ _ C).
  - repeat split; Col; exists Q; split; [Col|Between].
  - repeat split; Col; exists P; split; [Col|Between].
  }
assert (HAA' : A <> A') by (intro; subst; apply HNC2; Col).
assert (HBA' : B <> A') by (intro; subst; apply HNC3; Col).
assert (HCong2 : congruent A B' B A')
  by (apply (l10_12 _ A' _ _ B'); [apply HperA|apply HperB|Cong|Cong]; Col).
destruct (l11_51 A A' B B B' A) as [HCongA _]; [auto..|Cong|Cong|Cong|].
destruct (l11_49 A' A R B' B R) as [HCong3 _]; [|Cong|Cong|].
  {
  assert_diffs; apply (l11_10 A' A B B' B A); [assumption|Out..].
  }
assert (HCong4 : congruent A X B X)
  by (apply (l10_12 _ A' _ _ B'); [apply HperA|apply HperB|Cong|Cong]; Col).
assert (HPer1 : rightAngle X R A) by (exists B; split; Cong).
assert (HPer2 : rightAngle R X A') by (exists B'; split; [assumption|Cong]).
exists X, R; split; [|split; [|split; [apply (col_cop2__cop _ _ _ P Q)|]]];
[| |auto|assert_cols; Cop..|Col|assert_cols; Cop].
- apply l8_14_2_1b_bis; Col.
  apply perp_sym, (perp_col2 R A); Col.
  apply perp_sym, per_perp; [auto|assert_diffs; auto|assumption].
- apply perp_sym, perp_right_comm, (perp_col2 X A'); [|auto|ColR|ColR].
  apply perp_sym, per_perp; auto.
Qed.

Lemma l13_1 : forall A B C P Q R,
  ~ collinear A B C -> midpoint P B C -> midpoint Q A C -> midpoint R A B ->
  exists X Y, perpendicularAt R X Y A B /\ perpendicular X Y P Q.
Proof.
intros A B C P Q R HNC HM1 HM2 HM3.
destruct (l13_1_aux A B C P Q R HNC HM1 HM2 HM3) as [X [Y [HP1 [HP2 _]]]].
exists X, Y; split; assumption.
Qed.

Lemma ts_per_per_ts : forall A B C D,
  oppositeSides A B C D -> rightAngle B C A -> rightAngle B D A ->
  oppositeSides C D A B.
Proof.
intros A B C D [HNC1 [HNC2 [T [HC1 HB1]]]] HP1 HP2.
assert (HCD : C <> D)
  by (intro; subst D; apply between_identity in HB1; subst T; apply HNC1, HC1).
destruct (l8_18_existence A B C) as [C' [HC2 HP3]]; [Col|].
destruct (l8_18_existence A B D) as [D' [HC3 HP4]]; [Col|].
assert (HPin3 := l8_15_1 A B C C' HC2 HP3).
assert (HPin4 := l8_15_1 A B D D' HC3 HP4).
destruct (l11_47 A B C C') as [HB2 [HAC' HBC']];
[apply l8_2, HP1|apply l8_14_2_1b_bis; Perp; Col|].
destruct (l11_47 A B D D') as [HB3 [HAD' HBD']];
[apply l8_2, HP2|apply l8_14_2_1b_bis; Perp; Col|].
assert (HB4 : betweenNonStrict C' T D').
  {
  destruct HPin3 as [_ [_ [_ [_ HPer3]]]].
  destruct HPin4 as [_ [_ [_ [_ HPer4]]]].
  apply (per13_preserves_bet C T D C' D');
  [exact HB1|ColR|apply HPer3; Col|apply HPer4; Col].
  }
assert (HB5 : betweenNonStrict A T B)
  by (apply (bet3__bet A C' T D' B); assumption).
split; [|split; [|exists T; split; [apply bet_col in HB1; Col|exact HB5]]].
- intro HC4; assert (HAT : A = T) by (apply (l6_21 A B C D); Col); subst T.
  destruct (l5_3 A C' D' B HB2 HB3) as [HB|HB];
  [apply HAC', (between_equality _ _ D')|apply HAD', (between_equality _ _ C')];
  Between.
- intro HC4; assert (HBT : B = T) by (apply (l6_21 A B C D); Col); subst T.
  destruct (l5_3 B C' D' A) as [HB|HB]; [Between|Between| |];
  [apply HBC', (between_equality _ _ D')|apply HBD', (between_equality _ _ C')];
  Between.
Qed.

Lemma triangle_mid_par : forall A B C P Q,
  ~ collinear A B C -> midpoint P B C -> midpoint Q A C ->
  parallelNonReflexive A B Q P.
Proof.
intros A B C P Q HNC HM1 HM2.
destruct (midpoint_existence A B) as [R HM3].
destruct (l13_1_aux A B C P Q R HNC HM1 HM2 HM3)
  as [X [Y [HPin [HP [HCopX HCopY]]]]].
assert (HC1 : collinear P B C) by (apply midpoint_col, HM1).
assert (HC2 : collinear Q A C) by (apply midpoint_col, HM2).
assert (HPar : parallel A B P Q).
  {
  apply (l12_9 A B P Q X Y);
  [..|apply perp_sym, (l8_14_2_1a R), HPin|apply perp_sym, HP];
  apply (coplanar_pseudo_trans _ _ _ _ A B C); Cop.
  }
destruct HPar as [HPs|[_ [HPQ [HC3 HC4]]]];
[apply par_strict_right_comm, HPs|exfalso].
assert (HCP : C <> P) by (intro; treat_equalities; apply HNC; Col).
assert (HC5 : collinear A B P) by ColR.
assert (HPB : P = B) by (apply (l6_21 A B C P); Col).
subst P; destruct HM1 as [_ HC'].
apply cong_symmetry, cong_identity in HC'; subst C; apply HNC; Col.
Qed.

Lemma inangle2_conga__conga : forall A B C P Q,
  insideAngle P A B C -> insideAngle Q A B C -> congruentAngles A B P Q B C ->
  congruentAngles P B C A B Q.
Proof.
intros A B C P Q HP HQ HCA.
destruct (inangle_distincts A B C Q HQ) as [HAB [HCB HQB]].
assert (HS : sumAngles A B P A B Q A B C).
  {
  apply (conga3_suma__suma Q B C A B Q A B C);
  [apply suma_sym, inangle__suma, HQ|CongA|apply conga_refl; auto..].
  }
apply (sams2_suma2__conga456 A B P _ _ _ _ _ _ A B C);
[apply inangle__sams, HP| |apply inangle__suma, HP|exact HS].
apply (conga2_sams__sams Q B C A B Q); [CongA|apply conga_refl; auto|].
apply sams_sym, inangle__sams, HQ.
Qed.

Lemma l13_2 : forall A B C D E,
  oppositeSides A B C D -> rightAngle B C A -> rightAngle B D A ->
  collinear C D E -> perpendicular A E C D ->
  congruentAngles B A C D A E /\ congruentAngles B A D C A E /\
  betweenNonStrict C E D.
Proof.
intros A B C D E HTS HPC HPD HColE HPerp.
assert (HTS0 := HTS).
assert (HCop : Coplanar A B C D) by (apply ts__coplanar; assumption).
assert (HTS' := ts_per_per_ts A B C D HTS HPC HPD).
destruct HTS as [HNC1 [HNC2 [T [HColT HBetT]]]].
destruct HTS' as [HNC3 [HNC4 [T' [HColT' HBetT']]]].
assert (HAB : A <> B) by (intro; subst B; apply HNC1; Col).
assert (HAC : A <> C) by (intro; subst C; apply HNC1; Col).
assert (HAD : A <> D) by (intro; subst D; apply HNC2; Col).
assert (HBC : B <> C) by (intro; subst C; apply HNC1; Col).
assert (HBD : B <> D) by (intro; subst D; apply HNC2; Col).
assert (HCD : C <> D) by (intro; subst D; apply HNC3; Col).
assert (HT'T : T' = T) by (apply (l6_21 A B C D); Col).
subst T'.
assert (HAT : A <> T) by (intro; subst; apply HNC3; Col).
assert (HInB : insideAngle B D A C).
  {
  repeat split; auto.
  exists T; split; [Between|right; apply bet_out; auto].
  }
destruct (inangle__lea_1 D A C B HInB) as [P [HInP HCongP]].
destruct HInP as [_ [_ [_ [E' [HBetE' [|HOut]]]]]];
[subst; exfalso; apply HNC3; Col|].
assert (HCong1 : congruentAngles B A C D A E')
  by (apply (l11_10 B A C D A P); Out).
assert (HOSC : sameSide C A B D)
  by (apply in_angle_one_side; [Col|Col|apply l11_24; assumption]).
assert (HE'D : E' <> D).
  {
  intro; subst; apply HNC1; apply conga_sym, eq_conga_out in HCong1; Col.
  }
assert (HE'C : E' <> C).
  {
  intro; subst; apply HNC2.
  assert (HO : onRay A B D)
    by (apply (conga_os__out C A B D); [apply conga_comm|]; assumption).
  apply out_col in HO; Col.
  }
assert (HAE' : A <> E') by (intro; subst; apply HNC3; Col).
assert (HCong2 : congruentAngles C A E' D A B).
  {
  apply conga_right_comm, conga_sym, (inangle2_conga__conga C A D B E');
  [apply l11_24, HInB| |apply conga_comm, HCong1].
  repeat split; auto.
  exists E'; split; [Between|right; apply out_trivial; auto].
  }
apply l8_2 in HPC; destruct HPC as [C' [HMC HAC']].
apply l8_2 in HPD; destruct HPD as [D' [HMD HAD']].
assert (HCongC : congruentAngles C A B C A C')
  by (apply cong3_conga; auto; repeat split; Cong).
assert (HCongD : congruentAngles D A B D A D')
  by (apply cong3_conga; auto; repeat split; Cong).
assert (HTSC : oppositeSides A C B C').
  {
  repeat split; [Col|intro; apply HNC1; ColR|].
  exists C; split; [Col|Between].
  }
assert (HTSD : oppositeSides A D B D').
  {
  repeat split; [Col|intro; apply HNC2; ColR|].
  exists D; split; [Col|Between].
  }
assert (HOSC' : sameSide A C B E').
  {
  apply invert_one_side, (out_out_one_side _ _ _ D); [assumption|].
  apply l6_6, bet_out; Between.
  }
assert (HOSD' : sameSide A D B E').
  {
  apply invert_one_side, (out_out_one_side _ _ _ C);
  [|apply l6_6, bet_out; Between].
  apply in_angle_one_side; Col.
  }
assert (HCong3 : congruentAngles E' A C' D' A E').
  {
  apply (l11_22 E' A C' C D' A E' D); split.
  - left; split;
    [apply (l9_8_2 _ _ B)|apply l9_2, (l9_8_2 _ _ B)]; assumption.
  - split.
    + apply (conga_trans _ _ _ B A D); apply conga_comm; assumption.
    + apply (conga_trans _ _ _ C A B);
      [apply conga_sym|apply conga_left_comm]; assumption.
  }
assert (HPerp' : perpendicular C' D' A E').
  {
  apply cong_conga_perp;
  [|apply (cong_transitivity _ _ A B); Cong
   |apply conga_left_comm; assumption].
  destruct (conga_cop__or_out_ts E' A C' D') as [HOut'|];
  [|apply conga_right_comm; assumption| |apply invert_two_sides; assumption].
  - apply (coplanar_pseudo_trans _ _ _ _ B C D); [Col|..]; assert_cols; Cop.
  - assert (HOS2 : sameSide A B C C').
      {
      apply (out_one_side_1 _ _ _ _ B); [Col|Col|].
      apply bet_out; [auto|apply midpoint_bet; assumption].
      }
    assert (HOS3 : sameSide A B D D').
      {
      apply (out_one_side_1 _ _ _ _ B); [Col|Col|].
      apply bet_out; [auto|apply midpoint_bet; assumption].
      }
    exfalso; apply (l9_9 A B C' D').
    + apply l9_2, (l9_8_2 _ _ D); [apply l9_2, (l9_8_2 _ _ C)|]; assumption.
    + apply out_one_side; [left; intro; apply HNC1; ColR|assumption].
  }
destruct (midpoint_existence C' D') as [R HR].
assert (HNC8 : ~ collinear C' D' B) by (intro; apply HNC4; assert_cols; ColR).
destruct (l13_1_aux C' D' B D C R) as [X [Y [HPXY [HPXY' [HCopX HCopY]]]]];
[assumption|apply l7_2; assumption|apply l7_2; assumption|assumption|].
assert (HCopA : Coplanar C' D' B A)
  by (apply (coplanar_pseudo_trans _ _ _ _ B C D); [Col|..];
      assert_cols; Cop).
assert (HCopE' : Coplanar C' D' B E')
  by (apply (coplanar_pseudo_trans _ _ _ _ B C D); [Col|..];
      assert_cols; Cop).
assert (HColR : collinear A E' R).
  {
  destruct (cong_perp_or_mid C' D' R A) as [|[_ HPR]];
  [intro; subst; apply HNC8; Col|assumption
  |apply (cong_transitivity _ _ A B); Cong|subst; Col|].
  apply (cop_perp2__col A E' R C' D');
  [assert_cols; Cop|Perp|apply l8_14_2_1a in HPR; Perp].
  }
assert (HPar : parallel A E' X Y).
  {
  apply (l12_9 A E' X Y C' D');
  [apply (coplanar_trans_1 B); [Col|Cop|Cop]..|Perp|].
  apply l8_14_2_1a in HPXY; assumption.
  }
apply perp_in_col in HPXY; destruct HPXY as [HColXY _].
assert (HXY : X <> Y)
  by (destruct (perp_distinct X Y D C HPXY') as [HXY _]; exact HXY).
assert (HC1 : collinear A E' X) by (apply (not_strict_par1 _ _ _ Y R); Col).
assert (HC2 : collinear A E' Y) by (apply (not_strict_par2 _ _ X _ R); Col).
assert (HPerp2 : perpendicular A E' C D)
  by (apply (perp_col4 X Y D C); Col; ColR).
assert (HAE : A <> E)
  by (destruct (perp_distinct A E C D HPerp) as [HAE _]; exact HAE).
assert (HE'E : E' = E).
  {
  apply (l6_21 C D A E); Col.
  apply (cop_perp2__col _ _ _ C D); [assert_cols; Cop|Perp..].
  }
subst E'.
split; [assumption|split; [apply conga_left_comm, conga_sym; assumption|]].
Between.
Qed.

Lemma perp2_sym : forall A B C D P,
  perpendicular2 A B C D P -> perpendicular2 C D A B P.
Proof.
intros A B C D P [X [Y [HC [HP1 HP2]]]].
exists X, Y; split; [exact HC|split; assumption].
Qed.

Lemma perp2_left_comm : forall A B C D P,
  perpendicular2 A B C D P -> perpendicular2 B A C D P.
Proof.
intros A B C D P [X [Y [HC [HP1 HP2]]]].
exists X, Y; split; [exact HC|split; [apply perp_right_comm, HP1|exact HP2]].
Qed.

Lemma perp2_right_comm : forall A B C D P,
  perpendicular2 A B C D P -> perpendicular2 A B D C P.
Proof.
intros A B C D P [X [Y [HC [HP1 HP2]]]].
exists X, Y; split; [exact HC|split; [exact HP1|apply perp_right_comm, HP2]].
Qed.

Lemma perp2_comm : forall A B C D P,
  perpendicular2 A B C D P -> perpendicular2 B A D C P.
Proof.
intros A B C D P HP; apply perp2_left_comm, perp2_right_comm, HP.
Qed.

(** 13.8 *)

Lemma l13_8 : forall O P Q U V,
  U <> O -> V <> O -> collinear O P Q -> collinear O U V ->
  rightAngle P U O -> rightAngle Q V O -> (onRay O P Q <-> onRay O U V).
Proof.
intros O P Q U V HUO HVO HC1 HC2 HP1 HP2.
assert (HPO : P <> O) by (intro; subst P; apply HUO, eq_sym, l8_8, HP1).
assert (HQO : Q <> O) by (intro; subst Q; apply HVO, eq_sym, l8_8, HP2).
destruct (symmetric_point_construction P O) as [P' HP'].
destruct (symmetric_point_construction U O) as [U' HU'].
assert (HP3 : rightAngle P' U' O)
  by (apply (midpoint_preserves_per P U O P' U' O O); Midpoint).
assert (HU'O : U' <> O) by (intro; treat_equalities; auto).
split; intro HOut.
- assert (HB : betweenNonStrict U' O V).
    {
    apply (per13_preserves_bet P' O Q U' V); [|ColR|Perp|Perp].
    apply between_symmetry, (bet_out__bet P); [Between|exact HOut].
    }
  apply (l6_2 U V U' O); Between.
- apply l6_4_2; split; [Col|intro HB].
  destruct (l6_4_1 U V O HOut) as [_ HNB].
  apply HNB, (per13_preserves_bet P O Q U V); [exact HB|Col|Perp|Perp].
Qed.

Lemma per2_col_eq : forall A P P' B,
  A <> P -> A <> P' -> rightAngle A P B -> rightAngle A P' B ->
  collinear P A P' -> P = P'.
Proof.
intros A P P' B HAP HAP' HP1 HP2 HC.
destruct (eq_dec_points P B) as [|HPB].
- subst B; destruct (l8_9 A P' P HP2) as [HE|HE]; [Col|contradiction|auto].
- destruct (eq_dec_points P' B) as [|HP'B].
  + subst B; destruct (l8_9 A P P' HP1) as [HE|HE]; [Col|contradiction|auto].
  + assert (HP3 : perpendicular A P P B) by (apply per_perp; assumption).
    assert (HP4 : perpendicular A P' P' B) by (apply per_perp; assumption).
    apply (l8_18_uniqueness P A B P P'); [|Col|apply perp_comm, HP3|Col|].
    * apply perp_not_col, perp_comm, HP3.
    * apply perp_left_comm, (perp_col A P' B P' P);
      [exact HAP|apply perp_right_comm, HP4|Col].
Qed.

Lemma par2_preserves_bet : forall A B C A' B' C',
  betweenNonStrict A B C -> collinear A' B' C' ->
  (A = A' \/ parallel A A' B B') -> (C = C' \/ parallel C C' B B') ->
  ~ collinear B B' A' -> ~ collinear B B' C' -> betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' HB HC HA HC' HNC1 HNC2.
assert (HOS : forall X X', X = X' \/ parallel X X' B B' ->
                ~ collinear B B' X' -> sameSide B B' X X').
  {
  intros X X' [|HPar] HNC; [subst; apply one_side_reflexivity; Col|].
  apply l12_6, (par_not_col_strict _ _ _ _ X'); [Par|Col|Col].
  }
assert (HOS1 := HOS A A' HA HNC1); assert (HOS2 := HOS C C' HC' HNC2).
assert (HTS : oppositeSides B B' A' C').
  {
  apply (l9_8_2 B B' A A' C'); [apply l9_2, (l9_8_2 B B' C C' A)|exact HOS1];
  [|exact HOS2].
  assert (HNC3 := one_side_not_col123 B B' A A' HOS1).
  assert (HNC4 := one_side_not_col123 B B' C C' HOS2).
  repeat split; [Col|Col|exists B; split; [Col|Between]].
  }
destruct HTS as [_ [_ [T [HT HBT]]]].
assert (HA'C' : A' <> C') by (intro; treat_equalities; apply HNC1; Col).
assert (HTB' : T = B') by (apply (l6_21 B B' A' C'); Col).
subst T; exact HBT.
Qed.

Lemma per2__par : forall O X X' Y Y',
  O <> X' -> O <> Y' -> collinear O X' Y' -> X <> X' -> Y <> Y' ->
  rightAngle O X' X -> rightAngle O Y' Y -> Coplanar O X' X Y ->
  parallel X X' Y Y'.
Proof.
intros O X X' Y Y' HOX' HOY' HC HXX' HYY' HP1 HP2 HCop.
apply (l12_9 _ _ _ _ O X'); [Cop..| |].
- apply perp_left_comm, perp_sym, per_perp; auto.
- apply perp_left_comm, perp_sym, (perp_col2 O Y'); [|auto|Col|Col].
  apply per_perp; auto.
Qed.

Lemma per23_preserves_bet : forall A B C B' C',
  betweenNonStrict A B C -> A <> C' -> collinear A B' C' ->
  rightAngle A B' B -> rightAngle A C' C -> betweenNonStrict A B' C'.
Proof.
intros A B C B' C' HB HAC' HC1 HP1 HP2.
destruct (eq_dec_points A B') as [|HAB']; [subst B'; Between|].
destruct (eq_dec_points B' C') as [|HB'C']; [subst; Between|].
assert (HC2 : collinear A B C) by (apply bet_col in HB; Col).
destruct (eq_dec_points B B') as [|HBB'].
  {
  subst B'; assert (HC3 : collinear A C' C) by ColR.
  destruct (l8_9 A C' C HP2 HC3) as [HE|HE]; [contradiction|subst C'; exact HB].
  }
assert (HNC : ~ collinear A B' B) by (apply per_not_col; auto).
apply (par2_preserves_bet A B C); [exact HB|Col|left; reflexivity| |Col|].
- destruct (eq_dec_points C C') as [|HCC']; [left; assumption|right].
  apply (per2__par A); Col; Cop.
- intro; apply HNC; ColR.
Qed.

Lemma per23_preserves_bet_inv : forall A B C B' C',
  betweenNonStrict A B' C' -> A <> B' -> collinear A B C ->
  rightAngle A B' B -> rightAngle A C' C -> betweenNonStrict A B C.
Proof.
intros A B C B' C' HB HAB' HC HP1 HP2.
assert (HAC' : A <> C') by (intro; treat_equalities; auto).
destruct (eq_dec_points B C) as [|HBC]; [subst; Between|].
destruct (eq_dec_points B B') as [|HBB'].
  {
  subst B'; assert (HC3 : collinear A C' C) by (apply bet_col in HB; ColR).
  destruct (l8_9 A C' C HP2 HC3) as [HE|HE]; [contradiction|subst C'; exact HB].
  }
assert (HNC : ~ collinear A B' B) by (apply per_not_col; auto).
apply (par2_preserves_bet A B' C'); [exact HB|Col|left; reflexivity| |Col|].
- destruct (eq_dec_points C C') as [|HCC']; [left; auto|right].
  apply par_comm, (per2__par A); try (apply bet_col in HB; Col); Cop.
- intro; apply HNC; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma per2_preserves_diff : forall O A B A' B',
  O <> A' -> O <> B' -> collinear O A' B' -> rightAngle O A' A ->
  rightAngle O B' B -> A' <> B' -> A <> B.
Proof.
intros O A B A' B' HOA' HOB' HC HP1 HP2 HA'B' HAB; subst B.
apply HA'B', (per2_col_eq O A' B' A); Col.
Qed.

Lemma per13_preserves_bet_inv : forall A B C A' C',
  betweenNonStrict A' B C' -> B <> A' -> B <> C' -> collinear A B C ->
  rightAngle B A' A -> rightAngle B C' C -> betweenNonStrict A B C.
Proof.
intros A B C A' C' HB HBA' HBC' HC HP1 HP2.
apply not_out_bet; [Col|intro HOut].
destruct (l6_4_1 A' C' B) as [_ HNB]; [|apply HNB, HB].
apply (l13_8 B A C A' C'); [auto|auto|Col|apply bet_col in HB; Col|Perp|Perp|].
exact HOut.
Qed.

(* Unused in GeoCoq. *)
Lemma per3_preserves_bet1 : forall O A B C A' B' C',
  collinear O A B -> betweenNonStrict A B C ->
  O <> A' -> O <> B' -> O <> C' ->
  rightAngle O A' A -> rightAngle O B' B -> rightAngle O C' C ->
  collinear A' B' C' -> collinear O A' B' -> betweenNonStrict A' B' C'.
Proof.
intros O A B C A' B' C' HC1 HB HOA' HOB' HOC' HP1 HP2 HP3 HC2 HC3.
destruct (eq_dec_points A' B') as [|HA'B']; [subst; Between|].
destruct (eq_dec_points B' C') as [|HB'C']; [subst; Between|].
assert (HC4 : collinear O B' C') by ColR.
assert (HAB : A <> B)
  by (intro; subst B; apply HA'B', (per2_col_eq O A' B' A); Col).
assert (HE : forall X X', O <> X' -> collinear O B' X' -> rightAngle O X' X ->
               collinear O B' X -> X = X').
  {
  intros X X' HOX' HX' HP HX.
  destruct (l8_9 O X' X HP) as [|]; [ColR|contradiction|auto].
  }
destruct (eq_dec_points B B') as [|HBB'].
- subst B'.
  assert (HAA' : A = A') by (apply HE; Col).
  assert (HCC' : C = C')
    by (apply HE; [auto|Col|auto|apply bet_col in HB; ColR]).
  subst; exact HB.
- assert (HNC : forall X, X <> B' -> collinear O B' X -> ~ collinear B B' X)
    by (intros X HX HOX HC; apply HBB', HE; [auto|Col|auto|ColR]).
  apply (par2_preserves_bet A B C); [exact HB|exact HC2| | |apply HNC..];
  [| |auto|Col|auto|Col].
  + destruct (eq_dec_points A A') as [|HAA']; [left; assumption|right].
    apply (per2__par O); Col; Cop.
  + destruct (eq_dec_points C C') as [|HCC']; [left; assumption|right].
    assert (HC5 : collinear O B C) by (apply bet_col in HB; ColR).
    apply (per2__par O); try ColR; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma per3_preserves_bet2 : forall O A B C A' B' C',
  collinear O A C -> A' <> C' -> betweenNonStrict A' B' C' ->
  O <> A' -> O <> B' -> O <> C' ->
  rightAngle O A' A -> rightAngle O B' B -> rightAngle O C' C ->
  collinear A B C -> collinear O A' C' -> betweenNonStrict A B C.
Proof.
intros O A B C A' B' C' HC1 HA'C' HB HOA' HOB' HOC' HP1 HP2 HP3 HC2 HC3.
assert (HAC : A <> C)
  by (intro; subst C; apply HA'C', (per2_col_eq O A' C' A); Col).
destruct (eq_dec_points A B) as [|HAB]; [subst; Between|].
destruct (eq_dec_points B C) as [|HBC]; [subst; Between|].
assert (HC4 : collinear O A B) by ColR.
assert (HC5 : collinear O B C) by ColR.
assert (HE : forall X X', O <> X' -> collinear O B' X' -> rightAngle O X' X ->
               collinear O B' X -> X = X').
  {
  intros X X' HOX' HX' HP HX.
  destruct (l8_9 O X' X HP) as [|]; [|contradiction|auto].
  apply bet_col in HB; ColR.
  }
assert (HCB : collinear O B' A' /\ collinear O B' C')
  by (apply bet_col in HB; split; ColR).
destruct HCB as [HCA' HCC'].
destruct (eq_dec_points B B') as [|HBB'].
- subst B'.
  assert (HAA' : A = A') by (apply HE; Col).
  assert (HCC'' : C = C') by (apply HE; Col).
  subst; exact HB.
- assert (HNC : forall X, X <> B -> collinear O B X -> ~ collinear B' B X).
    {
    intros X HX HOX HC; apply HBB'.
    destruct (l8_9 O B' B HP2) as [|]; [ColR|contradiction|auto].
    }
  apply (par2_preserves_bet A' B' C'); [exact HB|exact HC2| | |apply HNC..];
  [| |auto|Col|auto|Col].
  + destruct (eq_dec_points A A') as [|HAA']; [left; auto|right].
    apply par_comm, (per2__par O); Col; Cop.
  + destruct (eq_dec_points C C') as [|HCC'']; [left; auto|right].
    apply par_comm, (per2__par O); Col; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma symmetry_preserves_per : forall A P B A' P',
  rightAngle B P A -> midpoint B A A' -> midpoint B P P' ->
  rightAngle B P' A'.
Proof.
intros A P B A' P' HP HM1 HM2.
apply (midpoint_preserves_per B P A B P' A' B); Midpoint.
Qed.

Lemma per_lt : forall A B C,
  A <> B -> C <> B -> rightAngle A B C ->
  lessThan A B A C /\ lessThan C B A C.
Proof.
intros A B C HAB HCB HP.
destruct (l11_46 A B C) as [HL1 HL2]; [auto|auto|left; exact HP|].
split; apply lt_left_comm; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma cong_perp_conga : forall A B C P,
  congruent A B C B -> perpendicular A C B P ->
  congruentAngles A B P C B P /\ oppositeSides B P A C.
Proof.
intros A B C P HC HP.
destruct (perp_distinct A C B P HP) as [HAC HBP].
assert (HAB : A <> B) by (intro; treat_equalities; auto).
assert (HCB : C <> B) by (intro; treat_equalities; auto).
destruct (midpoint_existence A C) as [M HM].
assert (HAM : A <> M) by (intro; treat_equalities; auto).
assert (HCM : C <> M) by (intro; treat_equalities; auto).
destruct (cong_perp_or_mid A C M B HAC HM) as [|[HNC HPM]]; [Cong| |].
- subst M.
  assert (HPin : perpendicularAt B A C B P) by (apply l8_14_2_1b_bis; Col).
  destruct HPin as [_ [_ [_ [_ HR]]]].
  assert (HP1 : rightAngle A B P) by (apply HR; Col).
  assert (HP2 : rightAngle C B P) by (apply HR; Col).
  split; [apply l11_16; auto|].
  repeat split; [apply per_not_col; auto|apply per_not_col; auto|].
  exists B; split; [Col|Between].
- destruct (perp_inter_perp_in A C B P HP) as [T [HT1 [HT2 _]]].
  assert (HBT : B <> T) by (intro; subst; apply HNC; Col).
  assert (HTM : T = M).
    {
    apply (l8_18_uniqueness A C B); [Col|Col| |Col|].
    - apply perp_sym, (perp_col _ P); [auto|apply perp_sym, HP|Col].
    - apply perp_sym, (l8_14_2_1a M); assumption.
    }
  subst T.
  assert (HBM : B <> M) by (intro; subst; apply HNC; Col).
  assert (HCong : congruentAngles A B M C B M)
    by (apply cong3_conga; [auto|auto|repeat split; Cong]).
  split.
  + destruct (bet_dec M B P) as [HB|HNB].
    * apply conga_comm, (l11_13 M B A M B C); [apply conga_comm, HCong|..];
      auto.
    * assert (HO : onRay B M P) by (apply l6_4_2; split; Col).
      apply (l11_10 A B M C B M); [exact HCong|Out..].
  + repeat split; [intro; apply HNC; ColR|intro; apply HNC; ColR|].
    exists M; split; [Col|Between].
Qed.

Lemma cop4_perp_in2__col : forall A B A' B' X Y P,
  Coplanar X Y A A' -> Coplanar X Y A B' ->
  Coplanar X Y B A' -> Coplanar X Y B B' ->
  perpendicularAt P A B X Y -> perpendicularAt P A' B' X Y ->
  collinear A B A'.
Proof.
intros A B A' B' X Y P HC1 HC2 HC3 HC4 HP1 HP2.
destruct (perp_in_col A B X Y P HP1) as [HC5 _].
destruct (perp_in_col A' B' X Y P HP2) as [HC6 _].
destruct (eq_dec_points A' P) as [|HA'P]; [subst; Col|].
assert (HP3 : perpendicular P A' X Y)
  by (apply perp_left_comm, (perp_col _ B'); [auto|apply (l8_14_2_1a P)|Col];
      assumption).
destruct (eq_dec_points A P) as [|HAP].
- subst A; apply (cop_perp2__col P B A' X Y); [exact HC3| |exact HP3].
  apply (l8_14_2_1a P), HP1.
- cut (collinear P A A'); [intro; ColR|].
  apply (cop_perp2__col P A A' X Y); [exact HC1| |exact HP3].
  apply perp_left_comm, (perp_col _ B); [auto|apply (l8_14_2_1a P), HP1|Col].
Qed.

(* Unused in GeoCoq. *)
Lemma perp2_refl : forall A B P,
  A <> B -> perpendicular2 A B A B P.
Proof.
intros A B P HAB.
destruct (col_dec A B P) as [HC|HNC].
- destruct (not_col_exists A B HAB) as [X HX].
  destruct (l10_15 A B P X HC HX) as [Q [HQ _]].
  exists Q, P; split; [Col|split; Perp].
- destruct (l8_18_existence A B P HNC) as [Q [HQ HP]].
  exists P, Q; split; [Col|split; Perp].
Qed.

Lemma perp2_pseudo_trans : forall A B C D E F P,
  perpendicular2 A B C D P -> perpendicular2 C D E F P -> ~ collinear C D P ->
  perpendicular2 A B E F P.
Proof.
intros A B C D E F P [X [Y [HC1 [HP1 HP2]]]] [X' [Y' [HC2 [HP3 HP4]]]] HNC.
assert (HCop : forall U V, collinear P U V -> perpendicular U V C D ->
                 Coplanar P C D U).
  {
  intros U V HUV HUVP; destruct (eq_dec_points U P) as [|HUP]; [subst; Cop|].
  apply coplanar_perm_9, perp__coplanar, (perp_col _ V); Col.
  }
assert (HCX : Coplanar P C D X) by (apply (HCop X Y); Col).
assert (HCY : Coplanar P C D Y) by (apply (HCop Y X); Col; Perp).
assert (HCX' : Coplanar P C D X') by (apply (HCop X' Y'); Col).
assert (HCY' : Coplanar P C D Y') by (apply (HCop Y' X'); Col; Perp).
assert (HPar : parallel X Y X' Y')
  by (apply (l12_9 _ _ _ _ C D); Perp; apply (coplanar_trans_1 P); Col).
destruct HPar as [[_ HNI]|[HXY [_ [HC3 HC4]]]];
[exfalso; apply HNI; exists P; split; Col|].
exists X, Y; split; [exact HC1|split; [exact HP1|]].
apply (perp_col2 X' Y'); Col.
Qed.

Lemma col_cop_perp2__pars_bis : forall P A B C D,
  ~ collinear A B P -> collinear C D P -> Coplanar A B C D ->
  perpendicular2 A B C D P -> parallelNonReflexive A B C D.
Proof.
intros P A B C D HNC HC HCop [X [Y [HC1 [HP1 HP2]]]].
destruct (diff_col_ex3 X Y P) as [Q [_ [_ [HPQ HC2]]]]; [Col|].
apply (col_cop_perp2__pars P Q); [assumption..| |];
apply (perp_col0 X Y); Col.
Qed.

(* Unused in GeoCoq. *)
Lemma perp2_preserves_bet23 : forall O A B A' B',
  betweenNonStrict O A B -> collinear O A' B' -> ~ collinear O A A' ->
  perpendicular2 A A' B B' O -> betweenNonStrict O A' B'.
Proof.
intros O A B A' B' HB HC HNC [X [Y [HC1 [HP1 HP2]]]].
destruct (eq_dec_points A' B') as [|HA'B']; [subst; Between|].
assert (HXY : X <> Y) by (destruct (perp_distinct X Y A A' HP1); assumption).
assert (HOA : O <> A) by (intro; subst; apply HNC; Col).
assert (HC2 : collinear O A B) by (apply bet_col, HB).
apply (par2_preserves_bet O A B); [exact HB|Col|left; reflexivity| |Col|].
- destruct (eq_dec_points B B') as [|HBB']; [left; assumption|right].
  apply par_symmetry, (l12_9 _ _ _ _ X Y);
  [exists O; left; split; Col| | |exists O; left; split; Col|Perp|Perp].
  + destruct (col_dec B X Y) as [HC3|HNC3]; [exists A; left; split; ColR|].
    apply (coplanar_trans_1 B); [Col|exists O; right; right; split; Col|Cop].
  + destruct (col_dec A X Y) as [HC3|HNC3]; [exists B; left; split; ColR|].
    apply (coplanar_trans_1 A); [Col|Cop|exists O; right; right; split; Col].
- intro; apply HA'B', (l6_21 A A' O A'); Col; intro; subst; apply HNC; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma is_image_perp_in : forall A A' X Y,
  A <> A' -> X <> Y -> reflection A A' X Y ->
  exists P, perpendicularAt P A A' X Y.
Proof.
intros A A' X Y HAA' HXY [[_ [[P [HM HC]] [HP|HE]]]|[HE _]];
[|subst; contradiction|contradiction].
exists P; apply l8_12, perp_in_right_comm, (l8_14_2_1b_bis X Y A' A P);
[exact HP|Col|apply midpoint_col in HM; Col].
Qed.

Lemma perp2_perp_in : forall A B C D O,
  perpendicular2 A B C D O -> ~ collinear O A B /\ ~ collinear O C D ->
  exists P Q, collinear A B P /\ collinear C D Q /\ collinear O P Q /\
              perpendicularAt P O P A B /\ perpendicularAt Q O Q C D.
Proof.
intros A B C D O [X [Y [HC [HP1 HP2]]]] [HNC1 HNC2].
assert (HXY : X <> Y) by (destruct (perp_distinct X Y A B HP1); assumption).
assert (HR : forall U V, ~ collinear O U V -> perpendicular X Y U V ->
               exists R, collinear U V R /\ collinear X Y R /\
                         perpendicularAt R O R U V).
  {
  intros U V HNC HP.
  destruct (perp_inter_perp_in X Y U V HP) as [R [HR1 [HR2 _]]].
  assert (HOR : O <> R) by (intro; subst; apply HNC; Col).
  exists R; split; [Col|split; [Col|]].
  apply l8_14_2_1b_bis; [apply (perp_col2 X Y); Col|Col|Col].
  }
destruct (HR A B HNC1 HP1) as [P [HP3 [HP4 HP5]]].
destruct (HR C D HNC2 HP2) as [Q [HQ3 [HQ4 HQ5]]].
exists P, Q; split; [exact HP3|split; [exact HQ3|split; [|split; assumption]]].
apply (col3 X Y); Col.
Qed.

Lemma perp2_out_iff : forall O A B A' B',
  collinear O A B -> collinear O A' B' ->
  ~ collinear O A A' -> ~ collinear O B B' ->
  perpendicular2 A A' B B' O -> (onRay O A B <-> onRay O A' B').
Proof.
intros O A B A' B' HC1 HC2 HNC1 HNC2 HP.
destruct (perp2_perp_in A A' B B' O HP) as [P [Q [_ [_ [HC [HP1 HP2]]]]]];
[split; assumption|].
destruct (perp_in_distinct P O P A A' HP1) as [HOP _].
destruct (perp_in_distinct Q O Q B B' HP2) as [HOQ _].
rewrite (l13_8 O A B P Q), (l13_8 O A' B' P Q); [tauto|auto..];
apply l8_2; eauto using perp_in_per_1, perp_in_per_2.
Qed.

(* Unused in GeoCoq. *)
Lemma perp2_preserves_bet13 : forall O B C B' C',
  betweenNonStrict B O C -> collinear O B' C' -> ~ collinear O B B' ->
  perpendicular2 B C' C B' O -> betweenNonStrict B' O C'.
Proof.
intros O B C B' C' HB HC HNC HP.
destruct (eq_dec_points C' O) as [|HC'O]; [subst; Between|].
assert (HBO : B <> O) by (intro; subst; apply HNC; Col).
assert (HCO : C <> O).
  {
  intro; subst C; destruct HP as [X [Y [HC0 [HP1 HP2]]]].
  destruct (perp_inter_perp_in X Y B C' HP1) as [R [HR1 [HR2 HR3]]].
  assert (HPin : perpendicularAt O X Y O B') by (apply l8_14_2_1b_bis; Col).
  destruct HPin as [_ [_ [_ [_ HPer]]]]; destruct HR3 as [_ [_ [_ [_ HPer']]]].
  assert (HOR : O = R)
    by (apply (l8_7 C'); apply l8_2; [apply HPer|apply HPer']; Col).
  subst R; apply HNC; ColR.
  }
apply between_symmetry, (out_to_bet B O C); [Col| |exact HB].
apply (perp2_out_iff O B C C' B'); [ColR|Col|..|exact HP];
intro; apply HNC; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma perp_in_rewrite : forall A B C D P,
  perpendicularAt P A B C D ->
  perpendicularAt P A P P C \/ perpendicularAt P A P P D \/
  perpendicularAt P B P P C \/ perpendicularAt P B P P D.
Proof.
intros A B C D P HP.
assert (HP' := HP); destruct HP' as [HAB [HCD _]].
destruct (perp_in_col A B C D P HP) as [HC1 HC2].
assert (HR : forall U V, collinear A B U -> collinear C D V ->
                         U <> P -> V <> P -> perpendicularAt P U P P V).
  {
  intros U V HU HV HUP HVP; apply l8_14_2_1b_bis; [|Col|Col].
  apply (perp_col4 A B C D); Col; apply (l8_14_2_1a P), HP.
  }
destruct (eq_dec_points A P) as [|HAP]; destruct (eq_dec_points C P) as [|HCP];
subst.
- do 3 right; apply HR; Col.
- do 2 right; left; apply HR; Col.
- right; left; apply HR; Col.
- left; apply HR; Col.
Qed.

Lemma perp_out_acute : forall A B C C',
  onRay B A C' -> perpendicular A B C C' -> acute A B C.
Proof.
intros A B C C' HOut HP.
assert (HP2 : perpendicular B C' C C')
  by (apply (perp_col _ A); [assert_diffs; auto|Perp|Col]).
assert (HPer : rightAngle C C' B) by Perp.
destruct (l11_43 C' C B) as [HAc1 HAc2];
[assert_diffs; auto|assert_diffs; auto|left; exact HPer|].
apply (acute_out2__acute C' B C); [exact HOut| |exact HAc2].
apply out_trivial; assert_diffs; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma perp_bet_obtuse : forall A B C C',
  B <> C' -> perpendicular A B C C' -> betweenNonStrict A B C' ->
  obtuse A B C.
Proof.
intros A B C C' HBC' HP HB.
apply (acute_bet__obtuse C'); [Between|assert_diffs; auto|].
apply (perp_out_acute _ _ _ C'); [apply out_trivial; auto|].
apply perp_left_comm, (perp_col _ A); [auto|Perp|Col].
Qed.

End T13.

Section T13_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma perp_in2__col : forall A B A' B' X Y P,
  perpendicularAt P A B X Y -> perpendicularAt P A' B' X Y ->
  collinear A B A'.
Proof.
intros A B A' B' X Y P; apply cop4_perp_in2__col; apply all_coplanar.
Qed.

(* Unused in GeoCoq. *)
Lemma perp2_trans : forall A B C D E F P,
  perpendicular2 A B C D P -> perpendicular2 C D E F P ->
  perpendicular2 A B E F P.
Proof.
intros A B C D E F P [X [Y [HC1 [HP1 HP2]]]] [X' [Y' [HC2 [HP3 HP4]]]].
assert (HPar : parallel X Y X' Y') by (apply (l12_9_2D _ _ _ _ C D); Perp).
destruct HPar as [[_ HNI]|[HXY [_ [HC3 HC4]]]];
[exfalso; apply HNI; exists P; split; Col|].
exists X, Y; split; [exact HC1|split; [exact HP1|]].
apply (perp_col2 X' Y'); Col.
Qed.

(* Unused in GeoCoq. *)
Lemma perp2_par : forall A B C D O,
  perpendicular2 A B C D O -> parallel A B C D.
Proof.
intros A B C D O [X [Y [_ [HP1 HP2]]]].
apply (l12_9_2D _ _ _ _ X Y); Perp.
Qed.

End T13_2D.

#[global]
Hint Resolve perp2_sym perp2_comm perp2_left_comm perp2_right_comm : perp.