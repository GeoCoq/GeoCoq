Require Export GeoCoq.Main.Annexes.parallel.
Require Export GeoCoq.Main.Annexes.suma.

(** This development is inspired by The Foundations of Geometry and the
    Non-Euclidean Plane, by George E. Martin, chapters 21 and 22 *)

Section saccheri.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma sac_perm : forall A B C D, saccheri A B C D -> saccheri D C B A.
Proof.
intros A B C D [HPer1 [HPer2 [HCong HOS]]].
repeat split; Perp; Cong; Side.
Qed.

Lemma sac_distincts : forall A B C D,
  saccheri A B C D ->
  A <> B /\ B <> C /\ C <> D /\ A <> D /\ A <> C /\ B <> D.
Proof.
intros A B C D [HPer1 [HPer2 [HCong HOS]]].
assert (HNC1 : ~ collinear A D B) by (apply (one_side_not_col123 _ _ _ C), HOS).
assert (HNC2 : ~ collinear A D C)
  by (apply (one_side_not_col123 _ _ _ B); Side).
assert_diffs; repeat split; auto.
intro; subst C; apply HNC1.
assert (A = D) by (apply (l8_7 B A D); Perp); subst; Col.
Qed.

Lemma lam_perm : forall A B C D, lambert A B C D -> lambert A D C B.
Proof.
intros A B C D [HAB [HBC [HCD [HAD [HPer1 [HPer2 [HPer3 HCop]]]]]]].
repeat split; Perp; Cop.
Qed.

(** The two following lemmas come from Theorem 21.10 *)

Lemma sac__cong : forall A B C D, saccheri A B C D -> congruent A C B D.
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [_ [HCD [HAD _]]]].
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
destruct (l11_49 B A D C D A); Cong; CongA.
Qed.

Lemma sac__conga : forall A B C D,
  saccheri A B C D -> congruentAngles A B C B C D.
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
assert (HCong1 := sac__cong A B C D HSac).
destruct HSac as [HPer1 [HPer2 [HCong2 HOS]]].
destruct (l11_51 A B C D C B) as [_ [HCongA _]]; Cong; CongA.
Qed.

Lemma lam__pars1234 : forall A B C D,
  lambert A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D [HAB [HBC [HCD [HAD [HPer1 [HPer2 [HPer3 HCop]]]]]]].
assert (HNC : ~ collinear B A D) by (apply per_not_col; auto).
apply (col_cop_perp2__pars D A); Perp; Col.
Qed.

Lemma lam__pars1423 : forall A B C D,
  lambert A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HLam.
apply par_strict_right_comm, lam__pars1234, lam_perm, HLam.
Qed.

Lemma lam__par1234 : forall A B C D, lambert A B C D -> parallel A B C D.
Proof.
intros A B C D HLam.
apply par_strict_par, lam__pars1234, HLam.
Qed.

Lemma lam__par1423 : forall A B C D, lambert A B C D -> parallel A D B C.
Proof.
intros A B C D HLam.
apply par_strict_par, lam__pars1423, HLam.
Qed.

Lemma lam__os : forall A B C D, lambert A B C D -> sameSide A B C D.
Proof.
intros A B C D HLam; apply l12_6, lam__pars1234, HLam.
Qed.

Lemma per2_os__pars : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  parallelNonReflexive A B C D.
Proof.
intros A B C D HPer1 HPer2 HOS.
assert (HNC : ~ collinear A D B) by (apply (one_side_not_col123 _ _ _ C), HOS).
assert_diffs; apply (col_cop_perp2__pars D A); Perp; Col; Cop.
Qed.

Lemma per2_os__ncol123 : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  ~ collinear A B C.
Proof.
intros A B C D HPer1 HPer2 HOS.
apply (par_strict_not_col_1 _ _ _ D), per2_os__pars; assumption.
Qed.

Lemma per2_os__ncol234 : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  ~ collinear B C D.
Proof.
intros A B C D HPer1 HPer2 HOS.
apply (par_strict_not_col_2 A), per2_os__pars; assumption.
Qed.

Lemma sac__pars1234 : forall A B C D,
  saccheri A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D [HPer1 [HPer2 [HCong HOS]]].
apply per2_os__pars; assumption.
Qed.

Lemma sac__par1234 : forall A B C D, saccheri A B C D -> parallel A B C D.
Proof.
intros A B C D HSac.
left; apply sac__pars1234, HSac.
Qed.

(** The five following lemmas come from Theorem 21.8 *)

Lemma lt_os_per2__lta : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  lessThan A B C D ->
  lessThanAngles B C D A B C.
Proof.
intros A B C D HPer1 HPer2 HOS HLt.
apply lt_right_comm in HLt.
destruct HLt as [[E [HBet HCong]] HNCong].
assert (HEC : E <> C) by (intro; subst; auto).
assert (HNC1 : ~ collinear A D C)
  by (apply (one_side_not_col123 _ _ _ B); Side).
assert (HPars := per2_os__pars A B C D HPer1 HPer2 HOS).
assert (HNC2 := per2_os__ncol234 A B C D HPer1 HPer2 HOS).
assert (HNC3 : ~ collinear E C B) by (assert_diffs; intro; apply HNC2; ColR).
assert (HDE : D <> E)
  by (intro; treat_equalities; apply (par_strict_not_col_1 A A C D); Col).
assert (HDC : D <> C) by (intro; subst; apply HNC2; Col).
assert (HSac : saccheri A B E D).
  {
  repeat split; Cong; [apply (per_col _ _ C); Col|].
  apply (one_side_transitivity _ _ _ C); [assumption|].
  apply one_side_symmetry, invert_one_side, out_one_side; [right; Col|Out].
  }
apply (lta_trans _ _ _ B E D).
- destruct (l11_41 E C B D) as [_ HLtA]; Between.
  assert_diffs; apply (conga_preserves_lta E C B B E D); [|CongA|assumption].
  apply (l11_10 E C B B C E); [CongA|Out..].
- assert_diffs; apply (conga_preserves_lta A B E A B C);
  [apply sac__conga, HSac|CongA|].
  assert (HOS1 := l12_6 _ _ _ _ (sac__pars1234 _ _ _ _ HSac)).
  split.
  + apply inangle__lea, os2__inangle.
    * apply invert_one_side, one_side_transitivity with D;
      [apply l12_6, HPars|Side].
    * apply (one_side_transitivity _ _ _ D);
      [|apply invert_one_side, one_side_symmetry, out_one_side; Out; Col].
      destruct (par_one_or_two_sides A B D C) as [[HTS _]|[_ HOS2]]; Par.
      exfalso; apply (l9_9 _ _ _ _ HTS HOS).
  + intro HCongA; apply HNC3.
    assert (HOut : onRay B E C); [|apply out_col in HOut; Col].
    apply (conga_os__out A); [assumption|].
    apply one_side_symmetry, par_strict_one_side with D; Col.
Qed.

Lemma lt4321_os_per2__lta : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  lessThan D C B A ->
  lessThanAngles A B C B C D.
Proof.
intros A B C D HPer1 HPer2 HOS HLt.
apply lta_comm, lt_os_per2__lta; Perp; Side.
Qed.

Lemma lta_os_per2__lt : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  lessThanAngles B C D A B C ->
  lessThan A B C D.
Proof.
intros A B C D HPer1 HPer2 HOS HLtA.
destruct (or_lt_cong_gt A B C D) as [HLt|[HLt|HCong]]; [trivial|exfalso..].
- apply (not_and_lta B C D A B C); split; [trivial|].
  apply lt4321_os_per2__lta, lt_comm, HLt; trivial.
- destruct HLtA as [_ HNCongA]; apply HNCongA.
  apply conga_sym, sac__conga; repeat split; trivial.
Qed.

Lemma lta123234_os_per2__lt : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  lessThanAngles A B C B C D ->
  lessThan D C B A.
Proof.
intros A B C D HPer1 HPer2 HOS HLtA.
apply lta_os_per2__lt; Perp; Side.
apply lta_comm, HLtA.
Qed.

Lemma conga_per2_os__cong : forall A B C D,
  rightAngle B A D -> rightAngle A D C ->
  sameSide A D B C ->
  congruentAngles B C D A B C ->
  congruent A B C D.
Proof.
intros A B C D HPer1 HPer2 HOS HCongA.
destruct (or_lt_cong_gt A B C D) as [HLt|[HLt|HCong]]; [exfalso..|trivial].
- destruct (lt_os_per2__lta A B C D); auto.
- destruct (lt4321_os_per2__lta A B C D); [..|apply lt_comm, HLt|]; CongA.
Qed.

(** The two following lemmas constitute Theorem 21.11 *)

Lemma mid2_sac__perp_lower : forall A B C D M N,
  saccheri A B C D ->
  midpoint M B C -> midpoint N A D ->
  perpendicular A D M N.
Proof.
intros A B C D M N HSac HM HN.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HCongA := sac__conga A B C D HSac).
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
assert (HMB : M <> B) by (intro; treat_equalities; auto).
assert (HMC : M <> C) by (intro; treat_equalities; auto).
assert (HCongA' : congruentAngles M B A M C D)
  by (apply (l11_10 C B A B C D); [CongA|Out..]).
destruct (l11_49 M B A M C D) as [HCong' _]; Cong.
assert (HAN : A <> N) by (intro; treat_equalities; auto).
apply (l8_16_2 _ _ _ A); Col; [|exists D; split; auto].
apply one_side_not_col124 with B, l9_17 with C; Between.
Qed.

Lemma mid2_sac__perp_upper : forall A B C D M N,
  saccheri A B C D ->
  midpoint M B C -> midpoint N A D ->
  perpendicular B C M N.
Proof.
intros A B C D M N HSac HM HN.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
assert (HNA : N <> A) by (intro; treat_equalities; auto).
assert (HND : N <> D) by (intro; treat_equalities; auto).
assert (HBM : B <> M) by (intro; treat_equalities; auto).
assert (HCongA : congruentAngles N A B N D C)
  by (apply l11_16; auto; [apply (l8_3 D); Perp; Col|apply (l8_3 A); Col]).
destruct (l11_49 N A B N D C) as [HCong' _]; Cong.
apply perp_right_comm, (l8_16_2 _ _ _ B); Col; [|exists C; split; auto].
intro HCol; apply (one_side_not_col124 A D B N); [|Col].
apply l9_17 with C; [trivial|].
apply midpoint_bet, l7_20_bis; Col.
Qed.

Lemma sac__pars1423 : forall A B C D,
  saccheri A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HSac.
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence A D) as [N HN].
assert (HPerp1 := mid2_sac__perp_lower A B C D M N HSac HM HN).
assert (HPerp2 := mid2_sac__perp_upper A B C D M N HSac HM HN).
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
apply (col_cop_perp2__pars M N); Col; Cop.
apply one_side_not_col124 with B, l9_17 with C; Between.
Qed.

Lemma sac__par1423 : forall A B C D, saccheri A B C D -> parallel A D B C.
Proof.
intros A B C D HSac.
apply par_strict_par, sac__pars1423, HSac.
Qed.

(** The four following constitute Theorem 22.3 *)

Lemma mid2_sac__lam6521 : forall A B C D M N,
  saccheri A B C D ->
  midpoint M B C -> midpoint N A D ->
  lambert N M B A.
Proof.
intros A B C D M N HSac HM HN.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HPerp1 := mid2_sac__perp_lower A B C D M N HSac HM HN).
assert (HPerp2 := mid2_sac__perp_upper A B C D M N HSac HM HN).
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
assert_diffs; repeat split; auto.
- apply perp_per_1, (perp_col1 _ _ _ D); Perp; Col.
- apply (l8_3 D); Perp; Col.
- apply perp_per_1, (perp_col1 _ _ _ C); Perp; Col.
- apply coplanar_perm_5, col_cop__cop with C; Col.
  apply coplanar_perm_22, col_cop__cop with D; Col; Cop.
Qed.

Lemma mid2_sac__lam6534 : forall A B C D M N,
  saccheri A B C D ->
  midpoint M B C -> midpoint N A D ->
  lambert N M C D.
Proof.
intros A B C D M N HSac HM HN.
apply (mid2_sac__lam6521 _ _ B A); [apply sac_perm|apply l7_2..]; assumption.
Qed.

Lemma lam6521_mid2__sac : forall A B C D M N,
  lambert N M B A ->
  midpoint M B C -> midpoint N A D ->
  saccheri A B C D.
Proof.
intros A B C D M N HLam HM HN.
assert (HPars := lam__pars1423 N M B A HLam).
destruct HLam as [HNM [HMB [HBA [HNA [HPer1 [HPer2 [HPer3 HCop]]]]]]].
assert (HAD : A <> D) by (intro; treat_equalities; auto).
assert (HBC : B <> C) by (intro; treat_equalities; auto).
assert (HND : N <> D) by (intro; treat_equalities; auto).
assert (HMC : M <> C) by (intro; treat_equalities; auto).
assert (HPer4 : rightAngle D A B) by (apply (l8_3 N); Col).
assert (HRefl1 : reflectionStrict D A M N).
  {
  split; [exists N; Col|].
  left; apply (perp_col1 _ _ _ N); Col; Perp.
  }
assert (HRefl2 : reflectionStrict C B M N).
  {
  split; [exists M; Col|].
  left; apply (perp_col1 _ _ _ M); Col; Perp.
  }
assert (HRefl3 := l10_4_spec _ _ _ _ HRefl1).
assert (HRefl4 := l10_4_spec _ _ _ _ HRefl2).
repeat split; [Perp|..].
- apply (image_spec_preserves_per D A B _ _ _ M N); auto.
- apply cong_left_commutativity, (l10_10_spec M N); auto.
- apply (col_one_side _ N); Col.
  apply l12_6, (par_strict_col_par_strict _ _ _ M); Col; Par.
Qed.

Lemma lam6534_mid2__sac : forall A B C D M N,
  lambert N M C D ->
  midpoint M B C -> midpoint N A D ->
  saccheri A B C D.
Proof.
intros A B C D M N HLam HM HN.
apply sac_perm, (lam6521_mid2__sac _ _ _ _ M N); Midpoint.
Qed.

(** The six following lemmas constitute Theorem 22.5 *)

Lemma cong_lam__per : forall A B C D,
  lambert A B C D ->
  congruent A D B C ->
  rightAngle B C D.
Proof.
intros A B C D HLam HCong.
assert (HOS := lam__os A B C D HLam).
destruct HLam as [HAB [HBC [HCD [HAD [HPer1 [HPer2 [HPer3 HCop]]]]]]].
apply l8_2, (l11_17 A D C); auto.
apply sac__conga; repeat split; Perp; Cong; Side.
Qed.

Lemma lam_lt__acute : forall A B C D,
  lambert A B C D ->
  lessThan A D B C ->
  acute B C D.
Proof.
intros A B C D HLam HLt.
assert (HOS := lam__os A B C D HLam).
destruct HLam as [HAB [HBC [HCD [HAD [HPer1 [HPer2 [HPer3 HCop]]]]]]].
exists A, D, C; split; [assumption|].
apply lta_left_comm, lt_os_per2__lta; Perp; [Side|apply lt_right_comm, HLt].
Qed.

Lemma lam_lt__obtuse : forall A B C D,
  lambert A B C D ->
  lessThan B C A D ->
  obtuse B C D.
Proof.
intros A B C D HLam HLt.
assert (HOS := lam__os A B C D HLam).
destruct HLam as [HAB [HBC [HCD [HAD [HPer1 [HPer2 [HPer3 HCop]]]]]]].
exists A, D, C; split; [assumption|].
apply lta_left_comm, lt_os_per2__lta; Perp;
[apply invert_one_side, HOS|apply lt_right_comm, HLt].
Qed.

Lemma lam_per__cong : forall A B C D,
  lambert A B C D ->
  rightAngle B C D ->
  congruent A D B C.
Proof.
intros A B C D HLam HPer.
assert (HDiffs := HLam); destruct HDiffs as [_ [HBC [HCD _]]].
destruct (or_lt_cong_gt A D B C) as [HLt|[HGt|HCong]]; [exfalso..|trivial];
apply (nlta B C D).
- apply acute_per__lta; trivial; apply (lam_lt__acute A); trivial.
- apply obtuse_per__lta; trivial; apply (lam_lt__obtuse A); trivial.
Qed.

Lemma acute_lam__lt : forall A B C D,
  lambert A B C D ->
  acute B C D ->
  lessThan A D B C.
Proof.
intros A B C D HLam HAcute.
assert (HDiffs := HLam); destruct HDiffs as [_ [HBC [HCD _]]].
destruct (or_lt_cong_gt A D B C) as [HLt|[HGt|HCong]]; [trivial|exfalso..];
apply (nlta B C D).
- apply acute_obtuse__lta; trivial; apply (lam_lt__obtuse A); trivial.
- apply acute_per__lta; trivial; apply (cong_lam__per A); trivial.
Qed.

Lemma lam_obtuse__lt : forall A B C D,
  lambert A B C D ->
  obtuse B C D ->
  lessThan B C A D.
Proof.
intros A B C D HLam HObtuse.
assert (HDiffs := HLam); destruct HDiffs as [_ [HBC [HCD _]]].
destruct (or_lt_cong_gt A D B C) as [HLt|[HGt|HCong]];
[exfalso|trivial|exfalso]; apply (nlta B C D).
- apply acute_obtuse__lta; trivial; apply (lam_lt__acute A); trivial.
- apply obtuse_per__lta; trivial; apply (cong_lam__per A); trivial.
Qed.

(** The three following lemmas constitute Omar Khayyam's Theorem (22.6) *)

Lemma cong_sac__per : forall A B C D,
  saccheri A B C D ->
  congruent A D B C <-> rightAngle A B C.
Proof.
intros A B C D HSac.
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence A D) as [N HN].
assert (HLam := mid2_sac__lam6521 A B C D M N HSac HM HN).
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert_diffs; split.
- intro HCong; apply (per_col _ _ M); Col.
  apply l8_2, (cong_lam__per N); auto.
  apply cong_commutativity, (cong_cong_half_1 _ _ D _ _ C); auto.
- intro HPer; apply cong_mid2__cong with N M; trivial.
  apply cong_commutativity, lam_per__cong; [assumption|].
  apply l8_2, per_col with C; Col.
Qed.

Lemma lt_sac__acute : forall A B C D,
  saccheri A B C D ->
  lessThan A D B C <-> acute A B C.
Proof.
intros A B C D HSac.
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence A D) as [N HN].
assert (HLam := mid2_sac__lam6521 A B C D M N HSac HM HN).
assert (HCongA : congruentAngles A B C M B A).
  {
  destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
  assert_diffs; apply conga_right_comm, out2__conga; [Out|].
  apply bet_out; Between.
  }
split.
- intro HLt; apply (acute_conga__acute M B A); CongA.
  apply (lam_lt__acute N); [assumption|].
  apply lt_comm, lt_mid2__lt12 with D C; trivial.
- intro HAcute; apply lt_mid2__lt13 with N M; trivial.
  apply lt_comm, acute_lam__lt; [assumption|].
  apply (acute_conga__acute A B C); trivial.
Qed.

Lemma lt_sac__obtuse : forall A B C D,
  saccheri A B C D ->
  lessThan B C A D <-> obtuse A B C.
Proof.
intros A B C D HSac.
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence A D) as [N HN].
assert (HLam := mid2_sac__lam6521 A B C D M N HSac HM HN).
assert (HCongA : congruentAngles A B C M B A).
  {
  destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
  assert_diffs; apply conga_right_comm, out2__conga; [Out|].
  apply bet_out; Between.
  }
split.
- intro HLt; apply (conga_obtuse__obtuse M B A); CongA.
  apply (lam_lt__obtuse N); [assumption|].
  apply lt_comm, lt_mid2__lt12 with C D; trivial.
- intro HObtuse; apply lt_mid2__lt13 with M N; trivial.
  apply lt_comm, lam_obtuse__lt; [assumption|].
  apply (conga_obtuse__obtuse A B C); trivial.
Qed.

Lemma t22_7_neq : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  rightAngle P Q A -> ~ congruent P Q A B ->
  Q <> D.
Proof.
intros A B C D P Q HSac HP HQ HPerQ HNCong HQD; subst Q.
assert (HPars := sac__pars1234 A B C D HSac).
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
assert (HCol : collinear C P D)
  by ((apply cop_per2__col with A; Perp);
      apply coplanar_perm_3, col_cop__cop with B; Col; Cop).
destruct (eq_dec_points P C) as [|HPC]; [subst; apply HNCong; Cong|].
apply (par_strict_not_col_2 A B C D HPars); ColR.
Qed.

Lemma t22_7_aux : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q -> Q <> D ->
  rightAngle P Q A ->
  B <> P /\ P <> C /\ P <> Q /\
  congruentAngles A B P A B C /\ congruentAngles D C P A B C /\
  rightAngle B A Q /\ rightAngle A Q P /\ sameSide A Q B P /\
  rightAngle C D Q /\ rightAngle D Q P /\ sameSide D Q C P.
Proof.
intros A B C D P Q HSac HP HQ HAQ HQD HPerQ.
assert (HPars := sac__pars1423 A B C D HSac).
assert (HCongA := sac__conga A B C D HSac).
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
assert (HBP : B <> P)
  by (intro; subst P; apply HAQ, (l8_7 B); trivial; apply per_col with D; Col).
assert (HPC : P <> C)
  by (intro; subst P; apply HQD, (l8_7 C); apply per_col with A; Perp; Col).
assert (HPQ : P <> Q) by (intro; apply HPars; exists P; subst; split; Col).
do 3 (split; [assumption|]).
split; [apply out2__conga; Out|].
split; [apply (l11_10 D C B A B C); [CongA|Out..]|].
repeat split.
- apply (per_col _ _ D); Col.
- Perp.
- apply (col_one_side _ D); Col; apply (l9_17 _ _ C); Between.
- apply (per_col _ _ A); Col; Perp.
- apply (l8_3 A); Col; Perp.
- apply (col_one_side _ A); Col; apply (l9_17 _ _ B); Between; Side.
Qed.

Lemma t22_7__per : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q -> Q <> D ->
  rightAngle P Q A ->
  congruent P Q A B ->
  rightAngle A B C.
Proof.
intros A B C D P Q HSac HP HQ HAQ HQD HPerQ HCong.
destruct (t22_7_aux A B C D P Q) as [HBP [HPC [HPQ [HCongA1 [HCongA2
  [HPer1 [HPer2 [HOS1 [HPer3 [HPer4 HOS2]]]]]]]]]]; [assumption..|].
assert (HSac1 : saccheri A B P Q) by (repeat split; Cong).
assert (HSac2 : saccheri D C P Q).
  {
  destruct HSac as [_ [_ [HCong' _]]].
  repeat split; [assumption..| |assumption].
  apply (cong_transitivity _ _ A B); Cong.
  }
apply (bet_suma__per _ _ _ B P C); [auto|].
apply (conga3_suma__suma B P Q Q P C B P C); [SumA|..|CongA].
- apply (conga_trans _ _ _ A B P); [apply conga_sym, sac__conga, HSac1|CongA].
- apply (conga_trans _ _ _ P C D); [apply sac__conga, sac_perm, HSac2|].
  apply conga_left_comm, HCongA2.
Qed.

Lemma t22_7__acute : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q ->
  rightAngle P Q A ->
  lessThan P Q A B ->
  acute A B C.
Proof.
intros A B C D P Q HSac HP HQ HAQ HPerQ HLt.
assert (HQD : Q <> D)
  by (destruct HLt as [_ HNCong]; apply (t22_7_neq A B C D P Q); assumption).
destruct (t22_7_aux A B C D P Q) as [HBP [HPC [HPQ [HCongA1 [HCongA2
  [HPer1 [HPer2 [HOS1 [HPer3 [HPer4 HOS2]]]]]]]]]]; [assumption..|].
assert (HLtA1 : lessThanAngles A B C B P Q)
  by (apply (conga_preserves_lta A B P B P Q); CongA;
      apply lt4321_os_per2__lta; Le).
assert (HLtA2 : lessThanAngles A B C C P Q).
  {
  apply (conga_preserves_lta D C P C P Q); CongA.
  apply lt4321_os_per2__lta; [assumption..|].
  destruct HSac as [_ [_ [HCong _]]].
  apply (cong2_lt__lt P Q A B); Cong.
  }
destruct (angle_partition B P Q) as [HAcute|[HPer|HObtuse]].
- apply acute_lea_acute with B P Q; Lea.
- exists B, P, Q; auto.
- apply acute_lea_acute with C P Q; Lea.
  apply (bet_obtuse__acute B); auto.
Qed.

Lemma t22_7__obtuse : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q ->
  rightAngle P Q A ->
  lessThan A B P Q ->
  obtuse A B C.
Proof.
intros A B C D P Q HSac HP HQ HAQ HPerQ HLt.
assert (HQD : Q <> D)
  by (destruct HLt as [_ HNCong]; apply (t22_7_neq A B C D P Q); Cong).
destruct (t22_7_aux A B C D P Q) as [HBP [HPC [HPQ [HCongA1 [HCongA2
  [HPer1 [HPer2 [HOS1 [HPer3 [HPer4 HOS2]]]]]]]]]]; [assumption..|].
assert (HLtA1 : lessThanAngles B P Q A B C)
  by (apply (conga_preserves_lta B P Q A B P); CongA;
      apply lt_os_per2__lta; assumption).
assert (HLtA2 : lessThanAngles C P Q A B C).
  {
  apply (conga_preserves_lta Q P C P C D); CongA.
  apply lt4321_os_per2__lta; [Perp|Perp|Side|].
  destruct HSac as [_ [_ [HCong _]]].
  apply (cong2_lt__lt A B P Q); Cong.
  }
destruct (angle_partition B P Q) as [HAcute|[HPer|HObtuse]].
- apply lea_obtuse_obtuse with C P Q; [|unfold greaterEqualAngles; Lea].
  apply (acute_bet__obtuse B); auto.
- exists B, P, Q; auto.
- apply lea_obtuse_obtuse with B P Q; [|unfold greaterEqualAngles]; Lea.
Qed.

Lemma t22_7__cong : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q ->
  rightAngle P Q A -> rightAngle A B C ->
  congruent P Q A B.
Proof.
intros A B C D P Q HSac HP HQ HAQ HPerQ HPer.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (cong_dec P Q A B) as [|HNCong]; [assumption|exfalso].
apply (nlta A B C).
destruct (le_cases P Q A B) as [HLe|HLe].
- apply acute_per__lta; auto.
  apply (t22_7__acute _ _ _ D P Q); auto; split; auto.
- apply obtuse_per__lta; auto.
  apply (t22_7__obtuse _ _ _ D P Q); auto; split; Cong.
Qed.

Lemma t22_7__lt5612 : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q -> Q <> D ->
  rightAngle P Q A -> acute A B C ->
  lessThan P Q A B.
Proof.
intros A B C D P Q HSac HP HQ HAQ HQD HPerQ HAcute.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (cong_dec P Q A B) as [HCong|HNCong].
- exfalso; apply (nlta A B C), acute_per__lta; auto.
  apply (t22_7__per _ _ _ D P Q); auto.
- split; [|assumption].
  destruct (le_cases P Q A B) as [|HLe]; [assumption|exfalso].
  apply (nlta A B C), acute_obtuse__lta; [assumption|].
  apply (t22_7__obtuse _ _ _ D P Q); auto; split; Cong.
Qed.

Lemma t22_7__lt1256 : forall A B C D P Q,
  saccheri A B C D ->
  betweenNonStrict B P C -> betweenNonStrict A Q D ->
  A <> Q -> Q <> D ->
  rightAngle P Q A -> obtuse A B C ->
  lessThan A B P Q.
Proof.
intros A B C D P Q HSac HP HQ HAQ HQD HPerQ HObtuse.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (cong_dec P Q A B) as [HCong|HNCong].
- exfalso; apply (nlta A B C), obtuse_per__lta; auto.
  apply (t22_7__per _ _ _ D P Q); auto.
- split; [|Cong].
  destruct (le_cases P Q A B) as [HLe|]; [exfalso|assumption].
  apply (nlta A B C), acute_obtuse__lta; [|assumption].
  apply (t22_7__acute _ _ _ D P Q); auto; split; auto.
Qed.

Lemma t22_8_aux : forall A B C D R S J,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R ->
  onRay S R J -> congruent S J A B ->
  C <> R /\ saccheri A B J S /\ saccheri D C J S /\ sameSide S J C B /\
  Coplanar A B C J.
Proof.
intros A B C D R S J HSac HR HS HDS HPer HJ1 HJ2.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HPars := sac__pars1423 A B C D HSac).
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
destruct (out_distinct S R J HJ1) as [HRS HJS].
assert (HAS : A <> S) by (intro; treat_equalities; auto).
assert (HPer3 : rightAngle B A S) by (apply per_col with D; Col).
assert (HPer4 : rightAngle D S J)
  by (apply (l8_3 A); [apply per_col with R|..]; Col).
assert (HPer5 : rightAngle C D S) by (apply per_col with A; Perp; Col).
assert (HNC : ~ collinear A S R) by (apply per_not_col; auto).
assert (HOS1 : sameSide A S B J).
  {
  apply one_side_transitivity with R.
  - apply col_one_side with D; Col.
    apply par_strict_one_side with C; Col.
  - apply invert_one_side, out_one_side; Col.
  }
assert (HSac : saccheri D C J S).
  {
  repeat split; [auto..|apply cong_transitivity with A B; Cong|].
  apply one_side_transitivity with R.
  - apply col_one_side with A; Col.
    apply par_strict_one_side with B; Par; Col.
  - apply per_not_col in HPer4; auto.
    apply invert_one_side, out_one_side; Col.
  }
assert (HNC1 : ~ collinear C J S)
  by (apply (par_strict_not_col_2 D), sac__pars1234, HSac).
assert (HCR : C <> R) by (intro; subst; apply HNC1; Col).
split; [assumption|split].
- repeat split; [assumption|apply per_col with R; Col|Cong|assumption].
- split; [assumption|split].
  + apply out_one_side_1 with R; [Col..|Out].
  + apply coplanar_trans_1 with S; [apply per_not_col; Perp| |Cop].
    apply coplanar_perm_22, col_cop__cop with D; Col; Cop.
Qed.

Lemma t22_8__per : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R ->
  congruent R S A B ->
  rightAngle A B C.
Proof.
intros A B C D R S HSac HR HS HDS HPer HCong.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HBR : B <> R) by (intro; treat_equalities; auto).
assert (HRS : R <> S) by (intro; treat_equalities; auto).
destruct (t22_8_aux A B C D R S R) as [_ [HSac' _]]; [assumption..|Out|Cong|].
destruct HSac as [_ [HPer2 [HCong' _]]].
apply (per_col _ _ R); Col.
apply (t22_7__per _ _ _ S C D); Perp; Cong.
Qed.

Lemma t22_8__acute : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R ->
  lessThan A B R S ->
  acute A B C.
Proof.
intros A B C D R S HSac HR HS HDS HPer HLt.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HCongA := sac__conga A B C D HSac).
assert (HJ := HLt); apply lt_right_comm in HJ.
destruct HJ as [[J [HBet HCong]] _].
assert (HJR : J <> R) by (intro; subst J; destruct HLt; Cong).
assert (HSJ : S <> J) by (intro; treat_equalities; auto).
destruct (t22_8_aux A B C D R S J) as [HCR [HSac1 [HSac2 [HOS HCop]]]];
[assumption..|Out|Cong|].
assert (HCongA1 := sac__conga A B J S HSac1).
assert (HCongA2 := sac__conga D C J S HSac2).
assert (HPars1 := sac__pars1234 A B J S HSac1).
assert (HPars2 := sac__pars1423 D C J S HSac2).
assert (HNC1 : ~ collinear B J S) by (apply (par_strict_not_col_2 A), HPars1).
assert (HTS1 : oppositeSides C J D R).
  {
  apply (l9_8_2 _ _ S); [|apply l12_6; Par].
  apply par_strict_not_col_2 in HPars2.
  apply invert_two_sides, bet__ts; Col.
  }
assert (HTS2 : oppositeSides J B C S).
  {
  assert (HTS : oppositeSides J B R S) by (apply l9_2, bet__ts; Col).
  apply (l9_8_2 _ _ R); [assumption|].
  apply two_sides_not_col in HTS.
  apply invert_one_side, out_one_side; [Col|Out].
  }
assert (HNC2 : ~ collinear J B C) by (apply two_sides_not_col with S, HTS2).
apply (acute_lea_acute _ _ _ B C D); [|Lea].
apply (acute_chara _ _ _ R); [assumption..|].
apply (sams_lta2_suma2__lta A B J J B C _ _ _ D C J J C R); [..|SumA].
- assert_diffs; apply (conga_preserves_lta S J B S J C); [CongA..|].
  split; [apply inangle__lea; Side|].
  intro HCongA3; apply HNC2, out_col, (conga_os__out S); Side.
- assert_diffs; apply (conga_preserves_lta C B J J C R); [CongA..|].
  apply l11_41; Col.
- apply os_ts__sams; [assumption|].
  apply par_strict_all_one_side with S; Col.
  apply sac__pars1234, HSac2.
- assert_diffs; exists C; repeat (split; CongA); [|Cop].
  assert (HPars3 := sac__pars1423 A B J S HSac1).
  apply l9_9, (l9_8_2 _ _ S); [|Side].
  apply l9_2, (l9_8_2 _ _ R).
  + apply l9_2, invert_two_sides, bet__ts; Col.
  + apply out_one_side; [Col|Out].
Qed.

Lemma t22_8__obtuse : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R ->
  lessThan R S A B ->
  obtuse A B C.
Proof.
intros A B C D R S HSac HR HS HDS HPer HLt.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD _]]]].
assert (HCongA := sac__conga A B C D HSac).
assert (HPars := sac__pars1423 A B C D HSac).
destruct (l5_5_1 S R A B) as [I [HBet HCong]]; [Le|].
assert (HRI : R <> I) by (intro; subst I; destruct HLt; Cong).
assert (HRS : R <> S) by (intro; apply HPars; exists R; subst; split; Col).
assert (HSI : S <> I) by (intro; treat_equalities; auto).
destruct (t22_8_aux A B C D R S I) as [HCR [HSac1 [HSac2 [HOS HCop]]]];
[assumption..|Out|Cong|].
assert (HCongA1 := sac__conga A B I S HSac1).
assert (HCongA2 := sac__conga D C I S HSac2).
assert (HPars1 := sac__pars1234 A B I S HSac1).
assert (HPars2 := sac__pars1423 D C I S HSac2).
assert (HOS1 : sameSide C R S D).
  {
  apply one_side_symmetry, col_one_side with B; Col.
  apply par_strict_all_one_side with A; Par; Col.
  }
assert (HNC1 := one_side_not_col123 C R S D HOS1).
assert (HNC2 : ~ collinear B C I) by (assert_diffs; intro; apply HNC1; ColR).
assert (HTS : oppositeSides C R I D).
  {
  apply l9_2, (l9_8_2 _ _ S); Side.
  apply invert_two_sides, bet__ts; Col.
  }
apply (lea_obtuse_obtuse _ _ _ B C D); [|apply conga__lea; CongA].
apply (obtuse_chara _ _ _ R); [assumption..|].
apply (sams_lta2_suma2__lta456 I C R _ _ _ D C I I B C _ _ _ A B I).
- apply lta_left_comm, l11_41; Col.
- assert (HOS2 : sameSide R S C B) by (apply out_one_side; Out; Col).
  assert_diffs; apply (conga_preserves_lta S I C S I B); [CongA..|].
  split.
  + exists C; split; [|CongA].
    apply os2__inangle; [Side|].
    apply one_side_transitivity with R.
    * apply par_strict_not_col_2 in HPars1.
      apply out_one_side; Out; Col.
    * apply invert_one_side, out_one_side; Out; Col.
  + intro HCongA3; apply HNC2.
    apply conga_os__out in HCongA3; [Col|Side].
- apply os_ts__sams; [assumption|].
  apply one_side_transitivity with S; Side.
  apply two_sides_not_col in HTS.
  apply out_one_side; Out; Col.
- SumA.
- assert_diffs; exists A; repeat (split; CongA); [|Cop].
  assert (HOS2 : sameSide B C A S)
    by (apply par_strict_all_one_side with D; Par; Col).
  apply l9_9, l9_2, (l9_8_2 _ _ S); Side.
  repeat split; Col;
  [intro; apply (one_side_not_col124 B C A S); Col|exists R; split; Col].
Qed.

Lemma t22_8__cong : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R -> rightAngle A B C ->
  congruent R S A B.
Proof.
intros A B C D R S HSac HR HS HDS HPer HPerB.
destruct (cong_dec R S A B) as [|HNCong]; [assumption|exfalso].
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
apply (nlta A B C).
destruct (le_cases R S A B) as [HLe|HLe].
- apply obtuse_per__lta; auto.
  apply (t22_8__obtuse _ _ _ D R S); auto; split; auto.
- apply acute_per__lta; auto.
  apply (t22_8__acute _ _ _ D R S); auto; split; Cong.
Qed.

Lemma t22_8__lt1256 : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R -> acute A B C ->
  lessThan A B R S.
Proof.
intros A B C D R S HSac HR HS HDS HPer HAcute.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (cong_dec R S A B) as [HCong|HNCong].
- exfalso; apply (nlta A B C), acute_per__lta; auto.
  apply (t22_8__per _ _ _ D R S); auto.
- destruct (le_cases R S A B) as [HLe|]; [exfalso|split; Cong].
  apply (nlta A B C), acute_obtuse__lta; [assumption|].
  apply (t22_8__obtuse _ _ _ D R S); auto; split; auto.
Qed.

Lemma t22_8__lt5612 : forall A B C D R S,
  saccheri A B C D ->
  betweenNonStrict B C R -> betweenNonStrict A D S ->
  D <> S ->
  rightAngle A S R -> obtuse A B C ->
  lessThan R S A B.
Proof.
intros A B C D R S HSac HR HS HDS HPer HObtuse.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (cong_dec R S A B) as [HCong|HNCong].
- exfalso; apply (nlta A B C), obtuse_per__lta; auto.
  apply (t22_8__per _ _ _ D R S); auto.
- destruct (le_cases R S A B) as [|HLe]; [split; auto|exfalso].
  apply (nlta A B C), acute_obtuse__lta; [|assumption].
  apply (t22_8__acute _ _ _ D R S); auto; split; Cong.
Qed.

Lemma lam2__eq : forall N M P Q R,
  lambert N M P Q -> lambert N M R Q -> betweenNonStrict M P R ->
  P = R.
Proof.
intros N M P Q R HLamP HLamR HR.
assert (HPars := lam__pars1234 N M P Q HLamP).
destruct HLamP as [HNM [HMP [HPQ [HNQ [HPer1 [HPer2 [HPer3 HCop1]]]]]]].
destruct HLamR as [_ [HMR [HRQ [_ [_ [HPer4 [HPer5 HCop2]]]]]]].
apply (l6_21 M P Q P); Col.
- apply (par_strict_not_col_2 N), HPars.
- apply col_permutation_2, cop_per2__col with N; Perp.
  apply coplanar_perm_5, col_cop__cop with M; Col; Cop.
Qed.

Lemma lam__ex_mid2_sac : forall N M P Q,
  lambert N M P Q ->
  exists P' Q', midpoint M P' P /\ midpoint N Q' Q /\ saccheri Q' P' P Q /\
                congruent Q' P' P Q /\ congruentAngles Q' P' P P' P Q.
Proof.
intros N M P Q HLam.
destruct (symmetric_point_construction P M) as [P' HP']; apply l7_2 in HP'.
destruct (symmetric_point_construction Q N) as [Q' HQ']; apply l7_2 in HQ'.
assert (HSac := lam6534_mid2__sac Q' P' P Q M N HLam HP' HQ').
exists P', Q'; do 3 (split; [assumption|]).
split; [destruct HSac as [_ [_ [HCong _]]]; assumption|apply sac__conga, HSac].
Qed.

Lemma t22_9_aux : forall N M P Q R S,
  lambert N M P Q -> lambert N M R S ->
  betweenNonStrict M P R -> betweenNonStrict N Q S ->
  (rightAngle S R M <-> rightAngle Q P M) /\ (acute S R M <-> acute Q P M).
Proof.
intros N M P Q R S HLamP HLamR HR HS.
destruct (eq_dec_points Q S) as [|HQS];
[subst S; replace R with P by (apply (lam2__eq N M P Q R); assumption); tauto|].
destruct (lam__ex_mid2_sac N M P Q HLamP)
  as [P' [Q' [HP' [HQ' [HSacP [HCongP HCongaQ]]]]]].
destruct (lam__ex_mid2_sac N M R S HLamR)
  as [R' [S' [HR' [HS' [HSacR [HCongR HCongaR]]]]]].
destruct HLamP as [HNM [HMP [HPQ [HNQ [HPer1 [HPer2 [HPer3 HCop1]]]]]]].
destruct HLamR as [_ [HMR [HRS [HNS [_ [HPer4 [HPer5 HCop2]]]]]]].
assert (HBet1 : betweenNonStrict P' P R)
  by (apply (outer_transitivity_between2 _ M); Between).
assert (HBet2 : betweenNonStrict Q' Q S)
  by (apply (outer_transitivity_between2 _ N); Between).
assert (HBet3 : betweenNonStrict R' P R)
  by (apply (between_exchange2 _ M); Between).
assert (HBet4 : betweenNonStrict S' Q S)
  by (apply (between_exchange2 _ N); Between).
assert (HPer6 : rightAngle Q' S R)
  by (assert_diffs; apply (l8_3 N); auto; ColR).
assert (HPer7 : rightAngle S' Q P)
  by (assert_diffs; apply (l8_3 N); auto; ColR).
assert (HS'Q : S' <> Q) by (intro; treat_equalities; auto).
split; split; [intro HPerR|intro HPerP|intro HAcuteR|intro HAcuteP].
- assert_diffs; apply (per_col _ _ P'); Col.
  apply (l11_17 Q' P' P); CongA.
  apply (t22_8__per _ _ _ Q R S); auto.
  apply cong_symmetry, (cong_transitivity _ _ S' R'); auto.
  apply (cong_transitivity _ _ P Q); auto.
  apply (t22_7__cong _ _ R S); Perp.
  apply (l11_17 S R R'); CongA.
  apply (per_col _ _ M); Col.
- assert_diffs; apply (per_col _ _ R'); Col.
  apply (l11_17 S' R' R); CongA.
  apply (t22_7__per _ _ _ S P Q); Perp.
  apply cong_symmetry, (cong_transitivity _ _ Q' P'); auto.
  apply (cong_transitivity _ _ R S); auto.
  apply (t22_8__cong _ _ P Q); auto.
  apply (l11_17 Q P P'); CongA.
  apply (per_col _ _ M); Col.
- assert_diffs; apply (acute_conga__acute Q' P' P);
  [|apply (l11_10 Q' P' P Q P P'); [CongA|Out..]].
  apply (t22_8__acute _ _ _ Q R S); auto.
  apply (cong2_lt__lt P Q S' R'); Cong.
  apply (t22_7__lt5612 _ _ R S); Perp.
  apply (acute_conga__acute S R M); [assumption|].
  apply (l11_10 S R R' S' R' R); [CongA|Out..].
- assert_diffs; apply (acute_conga__acute S' R' R);
  [|apply (l11_10 S' R' R S R R'); [CongA|Out..]].
  apply (t22_7__acute _ _ _ S P Q); Perp.
  apply (cong2_lt__lt Q' P' R S); Cong.
  apply (t22_8__lt1256 _ _ P Q); auto.
  apply (acute_conga__acute Q P M); [assumption|].
  apply (l11_10 Q P P' Q' P' P); [CongA|Out..].
Qed.

Lemma t22_9__per : forall N M P Q R S,
  lambert N M P Q -> lambert N M R S ->
  betweenNonStrict M P R -> betweenNonStrict N Q S ->
  (rightAngle S R M <-> rightAngle Q P M).
Proof.
intros N M P Q R S HLamP HLamR HR HS.
apply (t22_9_aux N); assumption.
Qed.

Lemma t22_9__acute : forall N M P Q R S,
  lambert N M P Q -> lambert N M R S ->
  betweenNonStrict M P R -> betweenNonStrict N Q S ->
  (acute S R M <-> acute Q P M).
Proof.
intros N M P Q R S HLamP HLamR HR HS.
apply (t22_9_aux N); assumption.
Qed.

Lemma t22_9__obtuse : forall N M P Q R S,
  lambert N M P Q -> lambert N M R S ->
  betweenNonStrict M P R -> betweenNonStrict N Q S ->
  (obtuse S R M <-> obtuse Q P M).
Proof.
intros N M P Q R S HLamP HLamR HR HS.
destruct (t22_9_aux N M P Q R S HLamP HLamR HR HS)
  as [[HPer1 HPer2] [HAcute1 HAcute2]].
destruct HLamP as [_ [HMP [HPQ _]]].
destruct HLamR as [_ [HMR [HRS _]]].
split; intro HObtuse.
- destruct (angle_partition Q P M) as [HAcute|[HPer|HObtuse']]; auto;
  exfalso; apply (nlta S R M).
  + apply acute_obtuse__lta; auto.
  + apply obtuse_per__lta; auto.
- destruct (angle_partition S R M) as [HAcute|[HPer|HObtuse']]; auto;
  exfalso; apply (nlta Q P M).
  + apply acute_obtuse__lta; auto.
  + apply obtuse_per__lta; auto.
Qed.

(** The two following lemmas come from Theorem 22.4 *)

Lemma cong2_lam2__cong_conga : forall N M P Q N' M' P' Q',
  lambert N M P Q -> lambert N' M' P' Q' ->
  congruent N Q N' Q' -> congruent P Q P' Q' ->
  congruent N M N' M' /\ congruentAngles M P Q M' P' Q'.
Proof.
intros N M P Q N' M' P' Q' HLam HLam' HCong1 HCong2.
assert (HPars1 := lam__pars1423 N M P Q HLam).
assert (HPars2 := lam__pars1234 N M P Q HLam).
assert (HPars1' := lam__pars1423 N' M' P' Q' HLam').
assert (HPars2' := lam__pars1234 N' M' P' Q' HLam').
destruct HLam as [HNM [HMP [HPQ [HNQ [HPer1 [HPer2 [HPer3 HCop]]]]]]].
destruct HLam'
  as [HN'M' [HM'P' [HP'Q' [HN'Q' [HPer1' [HPer2' [HPer3' HCop']]]]]]].
assert (HNC1 : ~ collinear N M P) by (apply per_not_col; auto).
assert (HNC2 : ~ collinear M N Q) by (apply per_not_col; auto).
assert (HNC3 : ~ collinear M' N' Q') by (apply per_not_col; auto).
assert (HNP : N <> P) by (intro; subst; apply HNC1; Col).
assert (HCongA0 : congruentAngles N Q P N' Q' P') by (apply l11_16; auto).
destruct (l11_49 N Q P N' Q' P') as [HCong3 [HCongA1 HCongA2]]; Cong.
assert (HCongA3 : congruentAngles M N P M' N' P')
  by (apply (l11_22b _ _ _ Q _ _ _ Q'); repeat (split; CongA); Side).
destruct (l11_50_2 P N M P' N' M') as [HCong4 [HCong5 HCong6]];
[Col|CongA..|Cong|].
split; [assumption|].
apply (l11_22a _ _ _ N _ _ _ N'); repeat (split; Side; CongA).
Qed.

Lemma cong2_sac2__cong : forall A B C D A' B' C' D',
  saccheri A B C D -> saccheri A' B' C' D' ->
  congruent A B A' B' -> congruent A D A' D' ->
  congruent B C B' C'.
Proof.
intros A B C D A' B' C' D' HSac HSac' HCongB HCongL.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
destruct (sac_distincts A' B' C' D' HSac')
  as [HA'B' [HB'C' [HC'D' [HA'D' [HA'C' HB'D']]]]].
destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
destruct HSac' as [HPer1' [HPer2' [HCong' HOS']]].
destruct (l11_49 B A D B' A' D') as [HCongD [HCongA1 HCongA2]]; Cong; CongA.
destruct (l11_49 B D C B' D' C') as [HCongC _]; Cong.
- apply (l11_22b _ _ _ A _ _ _ A'); repeat (split; CongA); Side.
- apply (cong_transitivity _ _ A B); Cong.
  apply (cong_transitivity _ _ A' B'); Cong.
Qed.

Lemma sac__perp1214 : forall A B C D,
  saccheri A B C D -> perpendicular A B A D.
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [_ [_ [HAD _]]]].
destruct HSac as [HPer _].
apply perp_left_comm, per_perp; auto.
Qed.

Lemma sac__perp3414 : forall A B C D,
  saccheri A B C D -> perpendicular C D A D.
Proof.
intros A B C D HSac.
apply perp_comm, (sac__perp1214 _ _ B), sac_perm, HSac.
Qed.

Lemma cop_sac2__sac : forall A B C D E F,
  saccheri A B C D -> saccheri A B E F ->
  D <> F -> Coplanar A B D F ->
  saccheri D C E F.
Proof.
intros A B C D E F HSac1 HSac2 HDF HCop.
assert (HPerp1 := sac__perp1214 _ _ _ _ HSac1).
assert (HPerp2 := sac__perp1214 _ _ _ _ HSac2).
assert (HPerp3 := sac__perp3414 _ _ _ _ HSac1).
assert (HPerp4 := sac__perp3414 _ _ _ _ HSac2).
assert (HCol : collinear A D F) by (apply cop_perp2__col with A B; Perp).
destruct (sac_distincts _ _ _ _ HSac1) as [HAB [HBC [HCD [HAD _]]]].
destruct (sac_distincts _ _ _ _ HSac2) as [_ [HBE [HEF [HAF _]]]].
destruct HSac1 as [HPer1 [HPer2 [HCong1 HOS1]]].
destruct HSac2 as [HPer3 [HPer4 [HCong2 HOS2]]].
repeat split.
- apply perp_per_1, perp_col0 with D A; Col; Perp.
- apply perp_per_1, perp_sym, perp_col0 with F A; Col; Perp.
- apply cong_transitivity with A B; Cong.
- apply one_side_transitivity with B.
  + apply col_one_side with A; Col; Side.
  + apply invert_one_side, col_one_side with A; Col; Side.
Qed.

(** This comes from Martin's proof in Theorem 22.10 *)

Lemma three_hypotheses_aux : forall A B C D M N A' B' C' D' M' N',
  saccheri A B C D -> saccheri A' B' C' D' ->
  midpoint M B C -> midpoint M' B' C' -> midpoint N A D -> midpoint N' A' D' ->
  lessEqual M N M' N' ->
  (rightAngle A B C <-> rightAngle A' B' C') /\
  (acute A B C <-> acute A' B' C').
Proof.
intros A B C D M N A' B' C' D' M' N' HSac HSac' HM HM' HN HN' Hle.
assert (HLam1 := mid2_sac__lam6534 A B C D M N HSac HM HN).
assert (HLam1' := mid2_sac__lam6534 A' B' C' D' M' N' HSac' HM' HN').
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
destruct (sac_distincts A' B' C' D' HSac') as [HA'B' [HB'C' [HC'D' [HA'D' _]]]].
assert (HPars1 : parallelNonReflexive N D M C) by (apply lam__pars1423, HLam1).
assert (HPars2 : parallelNonReflexive N M C D) by (apply lam__pars1234, HLam1).
assert (Hdup := HLam1);
destruct Hdup as [HNM [HMC [_ [HND [HPerN [HPerD [HPerM HCopL]]]]]]].
assert (HNCol1 : ~ collinear C D A)
  by (apply (par_strict_not_col_3 _ B), sac__pars1234, HSac).
assert (HNA : N <> A) by (intro; treat_equalities; auto).
assert (HN'D' : N' <> D') by (intro; treat_equalities; auto).
destruct (segment_construction_3 N D N' D') as [H [HOutH HCongH]]; [auto..|].
assert (HNH : N <> H) by (destruct HOutH as [_ [HHN _]]; auto).
assert (HColADH : collinear A D H) by (apply out_col in HOutH; ColR).
destruct (l10_15 A D H C) as [G0 [HPerpG0 HOSG0]]; [Col..|].
assert (HHG0 : H <> G0)
  by (destruct (perp_distinct _ _ _ _ HPerpG0) as [_ HG0H]; auto).
destruct (segment_construction_3 H G0 C' D') as [G [HOutG HCongG]]; [auto..|].
assert (HHG : H <> G) by (destruct HOutG as [_ [HGH _]]; auto).
assert (HOSG : sameSide N D C G).
  {
  apply invert_one_side, (col_one_side _ A); Col.
  apply invert_one_side, (one_side_transitivity _ _ _ G0); [assumption|].
  apply (l9_19 _ _ _ _ H); [Col..|split; [assumption|]].
  apply one_side_not_col124 with C; assumption.
  }
assert (HPerpG : perpendicular A D H G)
  by (apply (perp_col1 _ _ _ G0); Perp; Col).
clear dependent G0.
assert (HNCol2 : ~ collinear M N H)
  by (apply per_not_col; auto; apply (per_col _ _ D); auto; ColR).
assert (HCop : Coplanar A D M G).
  {
  apply coplanar_trans_1 with C; Col.
  - apply coplanar_perm_12, col_cop__cop with B; Col; Cop.
  - apply coplanar_perm_5, col_cop__cop with N; Col; Cop.
  }
assert (HNCol3 : ~ collinear M N G).
  {
  apply (one_side_not_col123 _ _ _ H), l12_6.
  apply (par_not_col_strict _ _ _ _ H); Col.
  apply (l12_9 _ _ _ _ A D); Cop; [|Perp].
  apply perp_right_comm, (perp_col1 _ _ _ N); Col; Perp.
  }
assert (HAH : A <> H)
  by (intro; subst H; destruct (l6_4_1 D A N HOutH) as [_ HNBet];
      apply HNBet; Between).
assert (HColHAN : collinear H A N) by ColR.
destruct (l8_18_existence M N G) as [L [HColL HPerpL]]; [assumption|].
assert (HNCol4 : ~ collinear M A D)
  by (apply sac__pars1423 in HSac; apply (par_not_col B C); Par; Col).
assert (HLam2 : lambert N L G H).
  {
  assert (HPer1 : rightAngle N H G).
    {
    apply (l8_3 A); Col.
    apply perp_per_1, perp_comm, (perp_col _ D); Col.
    }
  assert (HNCol5 : ~ collinear N H G) by (apply per_not_col; auto).
  assert (HPer2 : rightAngle A N M).
    {
    apply perp_per_1, perp_left_comm, (perp_col _ D); Col.
    apply (mid2_sac__perp_lower _ B C); auto.
    }
  assert (HPer3 : rightAngle L N H)
    by (apply (l8_3 M); Col; apply (per_col _ _ A); Col; Perp).
  assert (HNL : N <> L).
    {
    intro; subst L; assert_diffs.
    assert (HCol : collinear G H N); [|apply HNCol5; Col].
    apply cop_per2__col with M; [|Perp..|apply (l8_3 A); Col].
    apply coplanar_pseudo_trans with A D M; Cop; Col.
    }
  repeat split; auto.
  - intro; subst; apply HNCol3; assumption.
  - apply perp_per_1, perp_left_comm, (perp_col _ M); Col; Perp.
  - apply coplanar_pseudo_trans with A D M; [Col|Cop| |Cop..].
    exists N; left; split; Col.
  }
assert (HBetL : betweenNonStrict N M L).
  {
  destruct (cong2_lam2__cong_conga N' M' C' D' N L G H) as [HCongL _]; Cong.
  apply l6_13_1; [|apply (l5_6 M N M' N'); Cong].
  apply (col_one_side_out _ D); Col.
  apply (one_side_transitivity _ _ _ G).
  - apply (one_side_transitivity _ _ _ C); [apply l12_6|]; assumption.
  - apply (col_one_side _ H); [ColR..|].
    apply one_side_symmetry, l12_6, lam__pars1423, HLam2.
  }
assert (HNCol5 : ~ collinear N M C) by (apply per_not_col; auto).
assert (HNCol6 : ~ collinear N D M)
  by (apply (par_strict_not_col_1 _ _ _ C); auto).
assert (HCop2 : Coplanar M C D A)
  by (apply pars__coplanar, par_strict_col_par_strict with N; Col; Par).
assert (HK : exists K, collinear K M C /\ betweenNonStrict G K H).
  {
  destruct HLam2 as [_ [HLG [_ [_ [_ [_ [HPer4 _]]]]]]].
  destruct (eq_dec_points L M) as [|HLM].
  - subst L; exists G; split; [|Between].
    apply col_permutation_5, cop_per2__col with N; Perp.
    apply coplanar_pseudo_trans with A D M; Col; Cop.
  - assert (HNCol7 : ~ collinear L M C) by (intro; apply HNCol5; ColR).
    assert (Hts : oppositeSides M C G H);
    [|destruct Hts as [_ [_ [K [HK1 HK2]]]]; exists K; split; Col].
    apply (l9_8_2 _ _ L).
    + apply l9_2, (l9_8_2 _ _ N); [repeat split; Col; exists M; Col|].
      apply l12_6, (par_strict_col_par_strict _ _ _ D); Par; ColR.
    + apply l12_6, (par_not_col_strict _ _ _ _ L); Col.
      apply (l12_9 _ _ _ _ M N); Perp; [Cop..|].
      apply coplanar_pseudo_trans with A D M; Col; Cop.
  }
destruct HK as [K [HColK HBetK]].
assert (HNCol7 : ~ collinear H M C) by (apply (par_not_col N D); Col).
assert (HKH : K <> H) by (intro; subst K; auto).
assert (HNCol8 : ~ collinear N C D) by (apply (par_strict_not_col_2 M); Par).
assert (HPars3 : parallelNonReflexive M N H K).
  {
  apply par_strict_col_par_strict with G; Col.
  apply par_strict_comm, par_strict_symmetry.
  apply par_strict_col_par_strict with L; Col.
  apply par_strict_symmetry, lam__pars1234, HLam2.
  }
assert (HNCol9 : ~ collinear N H K) by (apply (par_strict_not_col_2 M); auto).
assert (HMout : onRay M C K).
  {
  apply (col_one_side_out _ N); Col.
  apply (one_side_transitivity _ _ _ D); [apply l12_6; Par|].
  apply (one_side_transitivity _ _ _ H);
  [apply invert_one_side, out_one_side; Col|apply l12_6; auto].
  }
assert (HLam3 : lambert N M K H).
  {
  destruct HLam2 as [HNL [_ [_ [_ [HPer2 [HPer3 _]]]]]].
  assert (HMK : M <> K) by (destruct HMout as [_ [HKM _]]; auto).
  repeat split; auto.
  - apply (l8_3 L); Col.
  - apply (per_col _ _ G); Col.
  - apply (per_col _ _ C); Col.
  - apply coplanar_perm_7, pars__coplanar; assumption.
  }
assert (HConga2 : congruentAngles A' B' C' H G L).
  {
  apply (conga_trans _ _ _ M' C' D').
  - apply (l11_10 A' B' C' B' C' D'); [apply sac__conga, HSac'|Out..].
  - apply conga_right_comm, (cong2_lam2__cong_conga N' _ _ _ N); Cong.
  }
assert (HBets : (betweenNonStrict M C K -> betweenNonStrict N D H) /\
                (betweenNonStrict M K C -> betweenNonStrict N H D)).
  {
  destruct (eq_dec_points D H) as [|HDH]; [subst; split; intro; Between|].
  assert (HPar : parallel C D K H).
    {
    apply (l12_9 _ _ _ _ N D); [|Cop..|Perp|].
    - apply os__coplanar, par_strict_all_one_side with M; Par; Col.
    - apply perp_comm, (perp_col _ G); Col.
      apply (perp_col1 _ _ _ A); Perp; Col.
    }
  assert (HPars4 : parallelNonReflexive C D K H).
    {
    destruct HPar as [|[_ [_ [HCol1 HCol2]]]]; [assumption|exfalso].
    apply HDH, (l8_18_uniqueness C D N); [Col|Col|Perp|ColR|].
    apply (perp_col _ H); auto; [|ColR].
    assert (HCH : C <> H) by (intro; subst; apply HNCol1; Col).
    assert (HColGKH : collinear G K H) by Col.
    apply (perp_col4 H G A D); [assumption|assumption|ColR|Col|Col|Col|Perp].
    }
  split; intro HBet; apply between_symmetry, not_out_bet; Col; intro HOut.
  - assert (HOut' : onRay C K M);
    [|destruct (l6_4_1 K M C HOut') as [_ HNBet]; Between].
    apply (col_one_side_out _ D); Col.
    apply (one_side_transitivity _ _ _ N); [|Side].
    apply (one_side_transitivity _ _ _ H);
    [Side|apply invert_one_side, out_one_side; Col].
  - assert (HOut' : onRay K C M);
    [|destruct (l6_4_1 C M K HOut') as [_ HNBet]; Between].
    apply (col_one_side_out _ H); Col.
    apply (one_side_transitivity _ _ _ N); [|Side].
    apply (one_side_transitivity _ _ _ D);
    [Side|apply invert_one_side, out_one_side; Col].
  }
destruct HBets as [HBet1 HBet2].
assert (HIff1 : (rightAngle D C M <-> rightAngle H K M) /\
                (acute D C M <-> acute H K M)).
  {
  destruct HMout as [_ [_ [HMCK|HMKC]]];
  [destruct (t22_9_aux N M C D K H HLam1 HLam3 HMCK (HBet1 HMCK))
  |destruct (t22_9_aux N M K H C D HLam3 HLam1 HMKC (HBet2 HMKC))]; tauto.
  }
destruct (t22_9_aux N H K M G L (lam_perm _ _ _ _ HLam3)
                    (lam_perm _ _ _ _ HLam2)) as [HPer2 HAcute2]; [Between..|].
destruct HIff1 as [HPer1 HAcute1].
assert (HConga1 : congruentAngles A B C D C M)
  by (assert (HConga := sac__conga A B C D HSac);
      apply (l11_10 A B C D C B); [CongA|Out..]).
split; split; intro HAng.
- apply (l11_17 H G L); [|CongA].
  apply l8_2, HPer2, l8_2, HPer1, (l11_17 A B C); assumption.
- apply (l11_17 D C M); [|CongA].
  apply HPer1, l8_2, HPer2, l8_2, (l11_17 A' B' C'); assumption.
- apply (acute_conga__acute H G L); [|CongA].
  apply acute_sym, HAcute2, acute_sym, HAcute1, (acute_conga__acute A B C);
  assumption.
- apply (acute_conga__acute D C M); [|CongA].
  apply HAcute1, acute_sym, HAcute2, acute_sym, (acute_conga__acute A' B' C');
  assumption.
Qed.

Lemma sac2__three_hypotheses : forall A B C D A' B' C' D',
  saccheri A B C D -> saccheri A' B' C' D' ->
  (rightAngle A B C <-> rightAngle A' B' C') /\
  (acute A B C <-> acute A' B' C').
Proof.
intros A B C D A' B' C' D' HSac HSac'.
destruct (midpoint_existence B C) as [M HM].
destruct (midpoint_existence B' C') as [M' HM'].
destruct (midpoint_existence A D) as [N HN].
destruct (midpoint_existence A' D') as [N' HN'].
destruct (le_cases M N M' N') as [HLe|HLe].
- apply (three_hypotheses_aux A B C D M N A' B' C' D' M' N'); assumption.
- destruct (three_hypotheses_aux A' B' C' D' M' N' A B C D M N)
    as [HIff1 HIff2]; [assumption..|].
  split; symmetry; assumption.
Qed.

(** Saccheri's three hypotheses *)

Definition hypothesis_of_right_saccheri_quadrilaterals :=
  forall A B C D, saccheri A B C D -> rightAngle A B C.

Definition hypothesis_of_acute_saccheri_quadrilaterals :=
  forall A B C D, saccheri A B C D -> acute A B C.

Definition hypothesis_of_obtuse_saccheri_quadrilaterals :=
  forall A B C D, saccheri A B C D -> obtuse A B C.

Lemma per_sac__rah : forall A B C D,
  saccheri A B C D -> rightAngle A B C ->
  hypothesis_of_right_saccheri_quadrilaterals.
Proof.
intros A B C D HSac HPer A' B' C' D' HSac'.
destruct (sac2__three_hypotheses A B C D A' B' C' D' HSac HSac') as [HIff _].
apply HIff, HPer.
Qed.

Lemma acute_sac__aah : forall A B C D,
  saccheri A B C D -> acute A B C ->
  hypothesis_of_acute_saccheri_quadrilaterals.
Proof.
intros A B C D HSac HAcute A' B' C' D' HSac'.
destruct (sac2__three_hypotheses A B C D A' B' C' D' HSac HSac') as [_ HIff].
apply HIff, HAcute.
Qed.

Lemma obtuse_sac__oah : forall A B C D,
  saccheri A B C D -> obtuse A B C ->
  hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
intros A B C D HSac HObtuse A' B' C' D' HSac'.
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (sac_distincts A' B' C' D' HSac') as [HA'B' [HB'C' _]].
destruct (sac2__three_hypotheses A B C D A' B' C' D' HSac HSac')
  as [HIff1 HIff2].
destruct (angle_partition A' B' C') as [HAcute|[HPer|HObtuse']];
[exfalso; apply (nlta A B C)..|assumption].
- apply acute_obtuse__lta; [apply HIff2, HAcute|assumption].
- apply obtuse_per__lta; auto; apply HIff1, HPer.
Qed.

Lemma per__ex_saccheri : forall A B D,
  rightAngle B A D -> A <> B -> A <> D ->
  exists C, saccheri A B C D.
Proof.
intros A B D HPer HAB HAD.
assert (HNC : ~ collinear B A D) by (apply per_not_col; auto).
destruct (l10_15 A D D B) as [C0 [HPerp HOS]]; Col.
assert (HNC1 : ~ collinear A D C0)
  by (apply (one_side_not_col123 _ _ _ B); Side).
assert (HDC0 : D <> C0) by (intro; subst; apply HNC1; Col).
destruct (segment_construction_3 D C0 A B) as [C [HOut HCong]]; auto.
exists C; repeat split; Cong.
- apply (per_col _ _ C0); Col; Perp.
- apply invert_one_side, (out_out_one_side _ _ _ C0); Side.
Qed.

Lemma ex_saccheri : exists A B C D, saccheri A B C D.
Proof.
destruct lower_dim_ex as [A [D [E HNC]]].
assert (HNC1 : ~ collinear A D E) by (unfold collinear; assumption).
destruct (l10_15 A D A E) as [B [HPerp HOS]]; Col.
assert (HNC2 : ~ collinear A D B)
  by (apply (one_side_not_col123 _ _ _ E); Side).
destruct (per__ex_saccheri A B D) as [C HSac];
[Perp|intro; subst; apply HNC2; Col..|].
exists A, B, C, D; assumption.
Qed.

Lemma ex_lambert : exists A B C D, lambert A B C D.
Proof.
destruct ex_saccheri as [D [C [C' [D' HSac]]]].
destruct (midpoint_existence D D') as [A HA].
destruct (midpoint_existence C C') as [B HB].
exists A, B, C, D.
apply mid2_sac__lam6521 with C' D'; assumption.
Qed.

Lemma saccheri_s_three_hypotheses :
  hypothesis_of_acute_saccheri_quadrilaterals \/
  hypothesis_of_right_saccheri_quadrilaterals \/
  hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
destruct ex_saccheri as [A [B [C [D HSac]]]].
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
destruct (angle_partition A B C) as [HAcute|[HPer|HObtuse]].
- left; apply (acute_sac__aah A B C D); assumption.
- right; left; apply (per_sac__rah A B C D); assumption.
- right; right; apply (obtuse_sac__oah A B C D); assumption.
Qed.

Lemma not_aah :
  hypothesis_of_right_saccheri_quadrilaterals \/
  hypothesis_of_obtuse_saccheri_quadrilaterals ->
  ~ hypothesis_of_acute_saccheri_quadrilaterals.
Proof.
intros HUn aah.
destruct ex_saccheri as [A [B [C [D HSac]]]].
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
assert (HAcute : acute A B C) by (apply (aah _ _ _ D), HSac).
apply (nlta A B C).
destruct HUn as [rah|oah].
- apply acute_per__lta; auto; apply (rah _ _ _ D), HSac.
- apply acute_obtuse__lta; auto; apply (oah _ _ _ D), HSac.
Qed.

Lemma not_rah :
  hypothesis_of_acute_saccheri_quadrilaterals \/
  hypothesis_of_obtuse_saccheri_quadrilaterals ->
  ~ hypothesis_of_right_saccheri_quadrilaterals.
Proof.
intros HUn rah.
destruct ex_saccheri as [A [B [C [D HSac]]]].
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
assert (HPer : rightAngle A B C) by (apply (rah _ _ _ D), HSac).
apply (nlta A B C).
destruct HUn as [aah|oah].
- apply acute_per__lta; auto; apply (aah _ _ _ D), HSac.
- apply obtuse_per__lta; auto; apply (oah _ _ _ D), HSac.
Qed.

Lemma not_oah :
  hypothesis_of_acute_saccheri_quadrilaterals \/
  hypothesis_of_right_saccheri_quadrilaterals ->
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
intros HUn oah.
destruct ex_saccheri as [A [B [C [D HSac]]]].
destruct (sac_distincts A B C D HSac) as [HAB [HBC _]].
assert (HObtuse : obtuse A B C) by (apply (oah _ _ _ D), HSac).
apply (nlta A B C).
destruct HUn as [aah|rah].
- apply acute_obtuse__lta; auto; apply (aah _ _ _ D), HSac.
- apply obtuse_per__lta; auto; apply (rah _ _ _ D), HSac.
Qed.

Lemma lam__ex_sac : forall A B C D,
  lambert A B C D ->
  exists C' D', saccheri D C C' D' /\ congruentAngles B C D D C C'.
Proof.
intros A B C D HLam.
destruct (symmetric_point_construction C B) as [C' HC'].
destruct (symmetric_point_construction D A) as [D' HD'].
exists C', D'; split; [apply (lam6521_mid2__sac _ _ _ _ B A); assumption|].
destruct HLam as [HAB [HBC [HCD _]]].
assert (HBC' : B <> C') by (intro; treat_equalities; auto).
apply conga_left_comm, out2__conga; [Out|apply l6_6, bet_out; Between].
Qed.

Lemma lam_per__rah : forall A B C D,
  lambert A B C D ->
  (rightAngle B C D <-> hypothesis_of_right_saccheri_quadrilaterals).
Proof.
intros A B C D HLam.
destruct (lam__ex_sac A B C D HLam) as [C' [D' [HSac HCongA]]].
split.
- intro HPer; apply (per_sac__rah D C C' D' HSac), (l11_17 B C D); assumption.
- intro rah; apply (l11_17 D C C'); [apply (rah _ _ _ D'), HSac|CongA].
Qed.

Lemma lam_acute__aah : forall A B C D,
  lambert A B C D ->
  (acute B C D <-> hypothesis_of_acute_saccheri_quadrilaterals).
Proof.
intros A B C D HLam.
destruct (lam__ex_sac A B C D HLam) as [C' [D' [HSac HCongA]]].
split.
- intro HAcute; apply (acute_sac__aah D C C' D' HSac).
  apply (acute_conga__acute B C D); assumption.
- intro aah; apply (acute_conga__acute D C C'); [|CongA].
  apply (aah _ _ _ D'), HSac.
Qed.

Lemma lam_obtuse__oah : forall A B C D,
  lambert A B C D ->
  (obtuse B C D <-> hypothesis_of_obtuse_saccheri_quadrilaterals).
Proof.
intros A B C D HLam.
destruct (lam__ex_sac A B C D HLam) as [C' [D' [HSac HCongA]]].
split.
- intro HObtuse; apply (obtuse_sac__oah D C C' D' HSac).
  apply (conga_obtuse__obtuse B C D); assumption.
- intro oah; apply (conga_obtuse__obtuse D C C'); [|CongA].
  apply (oah _ _ _ D'), HSac.
Qed.

Lemma t22_11__per : forall A B C D,
  saccheri A B C D ->
  (congruentAngles A B D B D C <-> rightAngle A B C).
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
split.
- intro HCongA; apply (cong_sac__per _ _ _ D); [assumption|].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  destruct (l11_49 A B D C D B) as [HCong' _]; Cong; CongA.
- intro HPer; apply <- (cong_sac__per A B C D) in HPer; [|assumption].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  destruct (l11_51 A B D C D B) as [_ [HCongA _]]; Cong; CongA.
Qed.

Lemma t22_11__acute : forall A B C D,
  saccheri A B C D ->
  (lessThanAngles A B D B D C <-> acute A B C).
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
split.
- intro HLtA; apply (lt_sac__acute _ _ _ D); [assumption|].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  apply lt_right_comm, (t18_18 D _ _ B); Cong.
  apply lta_left_comm, HLtA.
- intro HAcute; apply <- (lt_sac__acute A B C D) in HAcute; [|assumption].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  apply lta_left_comm, t18_19; Cong.
  apply lt_right_comm, HAcute.
Qed.

Lemma t22_11__obtuse : forall A B C D,
  saccheri A B C D ->
  (lessThanAngles B D C A B D <-> obtuse A B C).
Proof.
intros A B C D HSac.
destruct (sac_distincts A B C D HSac) as [HAB [HBC [HCD [HAD [HAC HBD]]]]].
split.
- intro HLtA; apply (lt_sac__obtuse _ _ _ D); [assumption|].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  apply lt_right_comm, (t18_18 B _ _ D); Cong.
  apply lta_left_comm, HLtA.
- intro HObtuse; apply <- (lt_sac__obtuse A B C D) in HObtuse; [|assumption].
  destruct HSac as [HPer1 [HPer2 [HCong HOS]]].
  apply lta_left_comm, t18_19; Cong.
  apply lt_right_comm, HObtuse.
Qed.

Lemma t22_12_aux : forall A B C,
  A <> B -> B <> C -> rightAngle A B C ->
  exists D, saccheri B A D C /\ rightAngle B C D /\
            congruentAngles B C D A B C /\
            sumAnglesLessThanStraightAngle B C A A C D /\
            sumAngles B C A A C D B C D.
Proof.
intros A B C HAB HBC HPer.
destruct (per__ex_saccheri B A C) as [D HSac]; auto.
exists D; split; [assumption|].
assert (HPars1 := sac__pars1423 B A D C HSac).
assert (HPars2 := sac__pars1234 B A D C HSac).
assert (HTS : oppositeSides C A B D) by (apply l9_31; Side).
destruct (sac_distincts B A D C HSac) as [_ [HAD [HDC [_ [HBD HAC]]]]].
destruct HSac as [_ [HPer2 _]].
split; [assumption|split; [apply l11_16; Perp|]].
split; [apply os_ts__sams; Side|].
exists D; repeat (split; CongA); Side; Cop.
Qed.

Lemma t22_12__rah : forall A B C,
  A <> B -> B <> C -> rightAngle A B C ->
  (sumAngles B C A C A B A B C <->
   hypothesis_of_right_saccheri_quadrilaterals).
Proof.
intros A B C HAB HBC HPer.
destruct (t22_12_aux A B C HAB HBC HPer)
  as [D [HSac [HPer2 [HCongA [HSams HSuma1]]]]].
split.
- intro HSuma2; apply (per_sac__rah B A D C); [assumption|].
  apply (t22_11__per _ _ _ C); [assumption|].
  apply conga_left_comm.
  apply (sams2_suma2__conga456 B C A _ _ _ _ _ _ A B C);
  [apply sams123231; assert_diffs; auto|assumption..|].
  assert_diffs; apply (conga3_suma__suma B C A A C D B C D); CongA.
- intro rah.
  apply (conga3_suma__suma B C A A C D B C D);
  [assumption|assert_diffs; CongA| |assumption].
  apply conga_sym, conga_left_comm, t22_11__per; [assumption|].
  apply (rah _ _ _ C), HSac.
Qed.

Lemma t22_12__aah : forall A B C P Q R,
  rightAngle A B C -> sumAngles B C A C A B P Q R ->
  (acute P Q R <-> hypothesis_of_acute_saccheri_quadrilaterals).
Proof.
intros A B C P Q R HPer HSuma.
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HBC : B <> C) by (assert_diffs; auto).
destruct (t22_12_aux A B C HAB HBC HPer)
  as [D [HSac [HPer2 [HCongA [HSams HSuma1]]]]].
split.
- intro HAcute; apply (acute_sac__aah B A D C); [assumption|].
  apply (t22_11__acute _ _ _ C); [assumption|].
  assert_diffs; apply lta_left_comm.
  apply (sams_lea_lta789_suma2__lta456 B C A _ _ _ P Q R B C A _ _ _ B C D);
  Lea; SumA.
- intro aah; exists B, C, D; split; [assumption|].
  apply (sams_lea_lta456_suma2__lta B C A C A B _ _ _ B C A A C D);
  [assert_diffs; Lea| |assumption..].
  apply lta_left_comm, t22_11__acute; [assumption|].
  apply (aah _ _ _ C), HSac.
Qed.

Lemma t22_12__oah : forall A B C P Q R,
  rightAngle A B C -> sumAngles B C A C A B P Q R ->
  (obtuse P Q R <-> hypothesis_of_obtuse_saccheri_quadrilaterals).
Proof.
intros A B C P Q R HPer HSuma.
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HBC : B <> C) by (assert_diffs; auto).
destruct (t22_12_aux A B C HAB HBC HPer)
  as [D [HSac [HPer2 [HCongA [HSams HSuma1]]]]].
split.
- intro HObtuse; apply (obtuse_sac__oah B A D C); [assumption|].
  apply (t22_11__obtuse _ _ _ C); [assumption|].
  assert_diffs; apply lta_right_comm.
  apply (sams_lea_lta789_suma2__lta456 B C A _ _ _ B C D B C A _ _ _ P Q R);
  Lea; SumA.
- intro oah; exists B, C, D; split; [assumption|].
  apply (sams_lea_lta456_suma2__lta B C A A C D _ _ _ B C A C A B);
  [assert_diffs; Lea| |apply sams123231; assert_diffs; auto|assumption..].
  apply lta_right_comm, t22_11__obtuse; [assumption|].
  apply (oah _ _ _ C), HSac.
Qed.

Lemma ncol__acute2 : forall A B C,
  ~ collinear A B C ->
  (acute A B C /\ acute A C B) \/ (acute B A C /\ acute B C A) \/
  (acute C A B /\ acute C B A).
Proof.
intros A B C HNC.
assert (HAB : A <> B) by (intro; subst; apply HNC; Col).
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
destruct (angle_partition A B C) as [HAcuteB|HNAcuteB].
- destruct (angle_partition A C B) as [HAcuteC|HNAcuteC].
  + left; split; assumption.
  + right; right; apply l11_43; auto.
- right; left; apply l11_43; auto.
Qed.

Lemma t22_14_aux : forall A B C,
  ~ collinear A B C -> acute A B C -> acute A C B ->
  exists A', betweenNonStrict B A' C /\ rightAngle B A' A /\
             rightAngle C A' A /\ congruentAngles B A' A C A' A /\
             congruentAngles A B C A B A' /\
             congruentAngles B C A A' C A /\ oppositeSides A A' B C.
Proof.
intros A B C HNC HAcuteB HAcuteC.
destruct (l8_18_existence B C A) as [A' [HCol HPerp]]; Col.
exists A'.
assert (HOut1 : onRay B A' C) by (apply (acute_col_perp__out A); auto).
assert (HOut2 : onRay C A' B) by (apply (acute_col_perp__out A); Col; Perp).
assert (HBet : betweenNonStrict B A' C)
  by (apply out2__bet; [|apply l6_6]; auto).
destruct (out_distinct B A' C HOut1) as [HA'B HCB].
destruct (out_distinct C A' B HOut2) as [HA'C _].
assert (HAB : A <> B) by (intro; subst; apply HNC; Col).
assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
assert (HAA' : A <> A') by (intro; subst; apply HNC; Col).
assert (HPer1 : rightAngle B A' A)
  by (apply perp_per_1, perp_left_comm, (perp_col _ C); Col).
assert (HPer2 : rightAngle C A' A) by (apply (l8_3 B); Col).
do 4 (split; [CongA|]).
split; [|split]; [apply out2__conga; Out..|].
assert (HNC1 : ~ collinear B A' A) by (apply per_not_col; auto).
apply invert_two_sides, bet__ts; Col.
Qed.

Lemma t22_14__bet_aux : forall A B C P Q R,
  hypothesis_of_right_saccheri_quadrilaterals ->
  ~ collinear A B C -> sumAnglesTriangleCongruent A B C P Q R ->
  acute A B C -> acute A C B ->
  betweenNonStrict P Q R.
Proof.
intros A B C P Q R rah HNC HTri HAcuteB HAcuteC.
apply trisuma_perm_312 in HTri.
destruct HTri as [D [E [F [HSuma1 HSuma2]]]].
destruct (t22_14_aux A B C)
  as [A' [HBet [HPer1 [HPer2 [HCongA1 [HCongA2 [HCongA3 HTS]]]]]]];
[assumption..|].
destruct (ts_distincts A A' B C HTS) as [HAA' [HAB [HAC [HA'B [HA'C HBC]]]]].
apply (bet_conga__bet B A' C); [assumption|].
apply (suma2__conga D E F B C A); [|assumption].
apply (suma_assoc B A' A C A A' _ _ _ _ _ _ _ _ _ A A' C); [..|SumA].
- apply (conga2_sams__sams C A' A A' A C); CongA; SumA.
- apply (conga2_sams__sams A' A C A C A'); CongA; SumA.
- apply suma_sym, (suma_assoc _ _ _ A' A B A B C _ _ _ C A B); auto.
  + apply os_ts__sams; Side.
    apply out_one_side; [Col|Out].
  + apply (conga2_sams__sams A' A B A B A'); CongA; SumA.
  + SumA.
  + apply (conga3_suma__suma A' A B A B A' B A' A); CongA.
    apply t22_12__rah; auto.
- apply (conga3_suma__suma A' A C A C A' C A' A); CongA.
  apply t22_12__rah; auto.
Qed.

(** Under the Right angle hypothesis,
    the sum of the three angles of a triangle is equal to 180
 *)

Lemma t22_14__bet :
  hypothesis_of_right_saccheri_quadrilaterals ->
  forall A B C P Q R,
  sumAnglesTriangleCongruent A B C P Q R -> betweenNonStrict P Q R.
Proof.
intros rah A B C P Q R HTri.
destruct (col_dec A B C) as [HCol|HNC];
[apply (col_trisuma__bet A B C); assumption|].
destruct (ncol__acute2 A B C HNC)
  as [[HAcute1 HAcute2]|[[HAcute1 HAcute2]|[HAcute1 HAcute2]]].
- apply (t22_14__bet_aux A B C); assumption.
- apply (t22_14__bet_aux B A C); Col.
  apply trisuma_perm_213, HTri.
- apply (t22_14__bet_aux C A B); Col.
  apply trisuma_perm_312, HTri.
Qed.

Lemma t22_14__sams_nbet_aux : forall A B C D E F P Q R,
  hypothesis_of_acute_saccheri_quadrilaterals ->
  ~ collinear A B C ->
  sumAngles C A B A B C D E F -> sumAngles D E F B C A P Q R ->
  acute A B C -> acute A C B ->
  sumAnglesLessThanStraightAngle D E F B C A /\ ~ betweenNonStrict P Q R.
Proof.
intros A B C D E F P Q R aah HNC HSuma1 HSuma2 HAcuteB HAcuteC.
destruct (t22_14_aux A B C)
  as [A' [HBet [HPer1 [HPer2 [HCongA1 [HCongA2 [HCongA3 HTS]]]]]]];
[assumption..|].
destruct (ts_distincts A A' B C HTS) as [HAA' [HAB [HAC [HA'B [HA'C HBC]]]]].
destruct (ex_suma B A' A C A A') as [G [H [I HSuma3]]]; auto.
assert (HLtA1 : lessThanAngles D E F G H I).
  {
  destruct (ex_suma A' A B A B C) as [V [W [X HSuma4]]]; auto.
  assert_diffs;
  apply (sams_lea_lta456_suma2__lta C A A' V W X _ _ _ C A A' B A' A);
  [Lea|..|SumA].
  - apply acute_per__lta; auto.
    apply (t22_12__aah B A' A); auto.
    apply (conga3_suma__suma A' A B A B C V W X); CongA.
  - apply (conga2_sams__sams C A A' A A' C); SumA; CongA.
  - apply (suma_assoc _ _ _ A' A B A B C _ _ _ C A B); auto.
    + apply os_ts__sams; Side.
      apply out_one_side; [Col|Out].
    + apply (conga2_sams__sams A' A B A B A'); SumA; CongA.
    + exists B; repeat (split; CongA); Side.
      exists C; left; split; Col.
  }
destruct (ex_suma C A A' B C A) as [J [K [L HSuma4]]]; auto.
assert (HLtA2 : lessThanAngles J K L A A' C).
  {
  assert_diffs; apply acute_per__lta; Perp.
  apply (t22_12__aah C A' A); auto.
  apply (conga3_suma__suma C A A' B C A J K L); CongA.
  }
assert (HSams : sumAnglesLessThanStraightAngle G H I B C A).
  {
  apply (sams_assoc B A' A C A A' _ _ _ _ _ _ J K L); auto.
  - apply (conga2_sams__sams C A' A A' A C); SumA; CongA.
  - apply (conga2_sams__sams A' A C A C A'); SumA; CongA.
  - assert_diffs; apply (sams_chara _ _ _ _ _ _ C); Lea.
  }
destruct (ex_suma G H I B C A) as [S [T [U HSuma5]]]; [assert_diffs; auto..|].
assert (HLtA3 : lessThanAngles S T U B A' C).
  {
  assert_diffs;
  apply (sams_lea_lta456_suma2__lta B A' A J K L _ _ _ B A' A A A' C);
  [Lea..|SumA| |SumA].
  apply (suma_assoc _ _ _ C A A' B C A _ _ _ G H I); auto;
  [apply (conga2_sams__sams C A' A A' A C)
  |apply (conga2_sams__sams A' A C A C A')]; SumA; CongA.
  }
split.
- apply (sams_lea2__sams _ _ _ _ _ _ G H I B C A); Lea.
- intro HBet'; apply (nlta P Q R).
  assert_diffs; apply (conga_preserves_lta P Q R B A' C); CongA.
  apply (lta_trans _ _ _ S T U); [|assumption].
  apply (sams_lea_lta123_suma2__lta D E F B C A _ _ _ G H I B C A); Lea.
Qed.

(** Under the Acute angle hypothesis,
    the sum of the three angles of a triangle is less than 180
 *)

Lemma t22_14__sams_nbet :
  hypothesis_of_acute_saccheri_quadrilaterals ->
  forall A B C D E F P Q R, ~ collinear A B C ->
  sumAngles C A B A B C D E F -> sumAngles D E F B C A P Q R ->
  sumAnglesLessThanStraightAngle D E F B C A /\ ~ betweenNonStrict P Q R.
Proof.
intros aah A B C D E F P Q R HNC HSuma1 HSuma2.
destruct (ncol__acute2 A B C HNC)
  as [[HAcute1 HAcute2]|[[HAcute1 HAcute2]|[HAcute1 HAcute2]]].
- apply (t22_14__sams_nbet_aux A B C); assumption.
- assert_diffs; destruct (t22_14__sams_nbet_aux B A C D E F P Q R)
    as [HSams HNBet]; Col; SumA.
- assert_diffs; destruct (ex_suma B C A C A B) as [G [H [I HSuma3]]]; auto.
  destruct (t22_14__sams_nbet_aux C A B G H I P Q R) as [HSams HNBet];
  Col; [apply (suma_assoc B C A C A B _ _ _ _ _ _ _ _ _ D E F); SumA|].
  split; [|assumption].
  apply sams_sym, (sams_assoc _ _ _ C A B A B C G H I); SumA.
Qed.

Lemma t22_14__nsams_aux : forall A B C D E F,
  hypothesis_of_obtuse_saccheri_quadrilaterals ->
  ~ collinear A B C ->
  sumAngles C A B A B C D E F -> acute A B C -> acute A C B ->
  ~ sumAnglesLessThanStraightAngle D E F B C A.
Proof.
intros A B C D E F oah HNC HSuma1 HAcuteB HAcuteC HSams.
destruct (t22_14_aux A B C)
  as [A' [HBet [HPer1 [HPer2 [HCongA1 [HCongA2 [HCongA3 HTS]]]]]]];
[assumption..|].
destruct (ts_distincts A A' B C HTS) as [HAA' [HAB [HAC [HA'B [HA'C HBC]]]]].
destruct (ex_suma D E F B C A) as [P [Q [R HSuma2]]]; [assert_diffs; auto..|].
apply (lea__nlta P Q R B A' C); [apply l11_31_2; assert_diffs; auto|].
destruct (ex_suma B A' A C A A') as [G [H [I HSuma3]]]; auto.
assert (HLtA1 : lessThanAngles G H I D E F).
  {
  destruct (ex_suma A' A B A B C) as [V [W [X HSuma4]]]; auto.
  assert (HSams1 : sumAnglesLessThanStraightAngle C A A' A' A B)
    by (apply os_ts__sams; Side; apply out_one_side; [Col|Out]).
  assert (HSams2 : sumAnglesLessThanStraightAngle A' A B A B C)
    by (apply (conga2_sams__sams A' A B A B A'); SumA; CongA).
  assert (HSuma5 : sumAngles C A A' A' A B C A B)
    by (exists B; repeat (split; CongA); Side; Cop).
  assert_diffs;
  apply (sams_lea_lta456_suma2__lta C A A' B A' A _ _ _ C A A' V W X); Lea.
  - apply obtuse_per__lta; auto.
    apply (t22_12__oah B A' A); auto.
    apply (conga3_suma__suma A' A B A B C V W X); CongA.
  - apply (sams_assoc _ _ _ A' A B A B C C A B); SumA.
  - SumA.
  - apply (suma_assoc _ _ _ A' A B A B C _ _ _ C A B); auto.
  }
destruct (ex_suma C A A' B C A) as [J [K [L HSuma4]]]; auto.
assert (HLtA2 : lessThanAngles A A' C J K L).
  {
  assert_diffs; apply obtuse_per__lta; Perp.
  apply (t22_12__oah C A' A); auto.
  apply (conga3_suma__suma C A A' B C A J K L); CongA.
  }
destruct (ex_suma B A' A J K L) as [S [T [U HSuma5]]]; [assert_diffs; auto..|].
apply (lta_trans _ _ _ S T U).
- assert_diffs;
  apply (sams_lea_lta456_suma2__lta B A' A A A' C _ _ _ B A' A J K L); Lea;
  [|exists C; repeat (split; CongA); Side; Cop].
  apply (sams_assoc _ _ _ C A A' B C A G H I); auto.
  + apply (conga2_sams__sams C A' A C A A'); SumA; CongA.
  + apply (conga2_sams__sams C A A' A' C A); SumA; CongA.
  + apply (sams_lea2__sams _ _ _ _ _ _ D E F B C A); Lea.
- assert_diffs;
  apply (sams_lea_lta123_suma2__lta G H I B C A _ _ _ D E F B C A); Lea.
  apply (suma_assoc B A' A C A A' _ _ _ _ _ _ _ _ _ J K L); auto.
  + apply (conga2_sams__sams C A' A C A A'); SumA; CongA.
  + apply (conga2_sams__sams C A A' A' C A); SumA; CongA.
Qed.

(** Under the Obtuse angle hypothesis,
    the sum of the three angles of a triangle is greater than 180
 *)

Lemma t22_14__nsams :
  hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D E F, ~ collinear A B C ->
  sumAngles C A B A B C D E F ->
  ~ sumAnglesLessThanStraightAngle D E F B C A.
Proof.
intros oah A B C D E F HNC HSuma1.
destruct (ncol__acute2 A B C HNC)
  as [[HAcute1 HAcute2]|[[HAcute1 HAcute2]|[HAcute1 HAcute2]]].
- apply (t22_14__nsams_aux A B C); assumption.
- assert_diffs; intro HSams; apply (t22_14__nsams_aux B A C D E F); Col; SumA.
- assert_diffs; destruct (ex_suma B C A C A B) as [G [H [I HSuma3]]]; auto.
  intro HSams; apply (t22_14__nsams_aux C A B G H I); Col.
  apply (sams_assoc B C A C A B _ _ _ _ _ _ D E F); SumA.
Qed.

(** If the sum of the angles of a non-degenerate triangle is equal to 180,
    then the Right angle hypothesis holds
 *)

Lemma t22_14__rah : forall A B C P Q R,
  ~ collinear A B C ->
  sumAnglesTriangleCongruent A B C P Q R -> betweenNonStrict P Q R ->
  hypothesis_of_right_saccheri_quadrilaterals.
Proof.
intros A B C P Q R HNC HTri HBet.
apply trisuma_perm_312 in HTri.
destruct HTri as [D [E [F [HSuma1 HSuma2]]]].
destruct saccheri_s_three_hypotheses as [aah|[rah|oah]];
[exfalso|assumption|exfalso].
- destruct (t22_14__sams_nbet aah A B C D E F P Q R) as [_ HNBet]; auto.
- apply (t22_14__nsams oah A B C D E F); [assumption..|].
  destruct HSuma2 as [G [HCongA1 [HNOS [HCop HCongA2]]]].
  assert_diffs; apply (sams_chara _ _ _ _ _ _ G); Lea.
  apply (bet_conga__bet P Q R); CongA.
Qed.

(** If the sum of the angles of a triangle is less than 180,
    then the Acute angle hypothesis holds
 *)

Lemma t22_14__aah : forall A B C D E F P Q R,
  sumAngles C A B A B C D E F -> sumAngles D E F B C A P Q R ->
  sumAnglesLessThanStraightAngle D E F B C A ->
  ~ betweenNonStrict P Q R ->
  hypothesis_of_acute_saccheri_quadrilaterals.
Proof.
intros A B C D E F P Q R HSuma1 HSuma2 HSams HNBet.
destruct saccheri_s_three_hypotheses as [aah|[rah|oah]]; [assumption|exfalso..].
- apply HNBet, (t22_14__bet rah A B C), trisuma_perm_231.
  exists D, E, F; split; assumption.
- destruct (col_dec A B C) as [HCol|HNC].
  + apply HNBet, (col_trisuma__bet C A B); [Col|].
    exists D, E, F; split; assumption.
  + apply (t22_14__nsams oah A B C D E F); assumption.
Qed.

(** If the sum of the angles of a triangle is greater than 180,
    then the Obtuse angle hypothesis holds
 *)

Lemma t22_14__oah : forall A B C D E F,
  sumAngles C A B A B C D E F ->
  ~ sumAnglesLessThanStraightAngle D E F B C A ->
  hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
intros A B C D E F HSuma1 HNSams.
destruct (col_dec A B C) as [HCol|HNC].
- assert_diffs; exfalso; apply HNSams.
  destruct (bet_dec A B C) as [HBet|HNBet]; [apply out546__sams; Out|].
  apply (conga2_sams__sams C A B B C A); [|CongA|SumA].
  apply (out546_suma__conga _ _ _ A B C); [assumption|].
  apply not_bet_out; auto.
- destruct (ex_suma D E F B C A) as [P [Q [R HSuma2]]]; [assert_diffs; auto..|].
  destruct saccheri_s_three_hypotheses as [aah|[rah|oah]];
  [exfalso; apply HNSams..|assumption].
  + apply t22_14__sams_nbet with P Q R; assumption.
  + apply bet_suma__sams with P Q R; [assumption|].
    apply (t22_14__bet rah C A B).
    exists D, E, F; split; assumption.
Qed.

(** If C is on the circle of diameter AB,
    then we have the angles equation A + B = C *)

Lemma cong_mid__suma : forall A B C M,
  ~ collinear A B C ->
  midpoint M A B -> congruent M A M C ->
  sumAngles C A B A B C A C B.
Proof.
intros A B C M HNC HM HCong.
assert (HTS : oppositeSides M C A B)
  by (assert_diffs; apply bet__ts; Between; intro; apply HNC; ColR).
assert (HCongA1 : congruentAngles A B C M C B).
  {
  assert_diffs; apply (l11_10 M B C M C B); Out.
  apply l11_44_1_a; auto; apply (cong_transitivity _ _ M A); Cong.
  }
assert (HCongA2 : congruentAngles B A C M C A).
  {
  assert_diffs; apply (l11_10 M A C M C A); Out.
  apply l11_44_1_a; Cong.
  }
assert_diffs; apply (conga3_suma__suma A C M M C B A C B); CongA.
exists B; repeat (split; CongA); Side; Cop.
Qed.

(** The three following lemmas link Saccheri's three hypotheses
    with triangles ABC having C on the circle of diameter AB;
    the first one states the equivalence between the Right angle hypothesis
    and Thales' theorem
 *)

Lemma t22_17__rah : forall A B C M,
  ~ collinear A B C ->
  midpoint M A B -> congruent M A M C ->
  (rightAngle A C B <-> hypothesis_of_right_saccheri_quadrilaterals).
Proof.
intros A B C M HNC HM HCong.
assert (HSuma1 := cong_mid__suma A B C M HNC HM HCong).
destruct (ex_suma A C B B C A) as [P [Q [R HSuma2]]]; [assert_diffs; auto..|].
split; [intro HPer|intro rah].
- apply (t22_14__rah C A B P Q R); Col.
  + exists A, C, B; auto.
  + apply (per2_suma__bet A C B B C A); Perp.
- apply (bet_suma__per _ _ _ P Q R); SumA.
  apply (t22_14__bet rah C A B).
  exists A, C, B; auto.
Qed.

Lemma t22_17__oah : forall A B C M,
  ~ collinear A B C ->
  midpoint M A B -> congruent M A M C ->
  (obtuse A C B <-> hypothesis_of_obtuse_saccheri_quadrilaterals).
Proof.
intros A B C M HNC HM HCong.
assert (HSuma1 := cong_mid__suma A B C M HNC HM HCong).
split; [intro HObtuse|intro oah].
- apply (t22_14__oah A B C B C A); Col; SumA.
  apply obtuse__nsams, obtuse_sym, HObtuse.
- apply obtuse_sym, nsams__obtuse; [assert_diffs; auto..|].
  apply (t22_14__nsams oah A B C); Col; SumA.
Qed.

Lemma t22_17__aah : forall A B C M,
  ~ collinear A B C ->
  midpoint M A B -> congruent M A M C ->
  (acute A C B <-> hypothesis_of_acute_saccheri_quadrilaterals).
Proof.
intros A B C M HNC HM HCong.
assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
split; [intro HAcute|intro aah].
- destruct saccheri_s_three_hypotheses as [aah|[rah|oah]];
  [assumption|exfalso; apply (nlta A C B)..].
  + apply acute_per__lta; auto; rewrite (t22_17__rah _ _ _ M); auto.
  + apply acute_obtuse__lta; auto; rewrite (t22_17__oah _ _ _ M); auto.
- destruct (angle_partition A C B) as [HAcute|[HPer|HObtuse]];
  [assumption|exfalso..].
  + apply not_aah; [left; apply (t22_17__rah A B C M); auto|assumption].
  + apply not_aah; [right; apply (t22_17__oah A B C M); auto|assumption].
Qed.

Lemma t22_20 : ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D E F,
  sumAngles A B C B C A D E F -> sumAnglesLessThanStraightAngle D E F C A B.
Proof.
intros noah A B C D E F HSuma.
destruct (sams_dec D E F C A B) as [|HNSams]; [assumption|exfalso].
apply noah, (t22_14__oah B C A D E F); assumption.
Qed.

Lemma absolute_exterior_angle_theorem :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D E F B',
  betweenNonStrict B A B' -> A <> B' -> sumAngles A B C B C A D E F ->
  lessEqualAngles D E F C A B'.
Proof.
intros noah A B C D E F B' HBet HAB' HSuma.
assert (HSams := t22_20 noah A B C D E F HSuma).
assert_diffs; apply sams_chara with B; SumA.
Qed.

End saccheri.

#[global]
Hint Resolve sac__pars1423 sac__pars1234 sac__par1423 sac__par1234
             lam__pars1234 lam__pars1423 lam__par1234 lam__par1423 : par.

Ltac assert_diffs_new_sac :=
  match goal with
  | H : saccheri ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp6 A B B C C D A D A C B D;
      assert (T := sac_distincts A B C D H);
      decompose [and] T; clear T
  end.

(** The case for saccheri is added to the step of assert_diffs of Ch12, so
    that the assert_diffs of Ch12 and of the later files use it. *)
Ltac assert_diffs_step_ch12 ::=
  first [assert_diffs_step_ch11|assert_diffs_new_ch12|assert_diffs_new_sac].