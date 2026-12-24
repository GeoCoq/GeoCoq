Require Export GeoCoq.Main.Highschool.circumcenter.

Section Orthocenter.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(**
Orthocenter

#
<applet name="ggbApplet" code="geogebra.GeoGebraApplet" archive="geogebra.jar"
	codebase="http://jars.geogebra.org/webstart/4.2/unsigned/"
	width="1669" height="873">
	<param name="ggbBase64" value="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" />
	<param name="java_arguments" value="-Xmx1024m -Djnlp.packEnabled=true" />
	<param name="cache_archive" value="geogebra.jar, geogebra_main.jar, geogebra_gui.jar, geogebra_cas.jar, geogebra_algos.jar, geogebra_export.jar, geogebra_javascript.jar, jlatexmath.jar, jlm_greek.jar, jlm_cyrillic.jar, geogebra_properties.jar" />
	<param name="cache_version" value="4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0" />
	<param name="showResetIcon" value="false" />
	<param name="enableRightClick" value="true" />
	<param name="errorDialogsActive" value="true" />
	<param name="enableLabelDrags" value="false" />
	<param name="showMenuBar" value="true" />
	<param name="showToolBar" value="false" />
	<param name="showToolBarHelp" value="false" />
	<param name="showAlgebraInput" value="false" />
	<param name="useBrowserForJS" value="true" />
	<param name="allowRescaling" value="true" />
C'est une appliquette Java créée avec GeoGebra ( www.geogebra.org) - Il semble que Java ne soit pas installé sur votre ordinateur, merci d'aller sur www.java.com
</applet>
#

**)

(*
Definition orthocenter H A B C :=
 ~ collinear A B C /\
 exists A1, exists B1, perpendicular A A1 B C /\ perpendicular B B1 A C /\
                       collinear H A A1 /\ collinear H B B1.
*)

Definition orthocenter H A B C :=
  ~ collinear A B C /\ perpendicular A H B C /\ perpendicular B H A C /\
  perpendicular C H A B.

Lemma is_orthocenter_coplanar : forall A B C H,
  orthocenter H A B C -> Coplanar H A B C.
Proof.
intros A B C H [HNCol [HPerp]].
apply coplanar_perm_6, perp__coplanar, HPerp.
Qed.

(* Unused in GeoCoq. *)
Lemma construct_intersection : forall A B C X1 X2 X3,
  ~ collinear A B C ->
  parallel A C B X1 -> parallel A B C X2 -> parallel B C A X3 ->
  exists E, collinear E A X3 /\ collinear E B X1.
Proof.
intros A B C X1 X2 X3 HNCol HPar1 HPar2 HPar3.
apply cop_npar__inter_exists; [CopR|].
intro HPar; apply HNCol.
assert (HPar' : parallel B C A C)
  by (apply par_trans with A X3; [assumption|apply par_trans with B X1; Par]).
assert (HCol : collinear C B A) by (apply (par_id C B A); Par).
Col.
Qed.

(* Unused in GeoCoq. *)
Lemma not_col_par_col_diff : forall A B C D E,
  ~ collinear A B C -> parallel A B C D -> collinear C D E -> A <> E.
Proof.
intros A B C D E HNCol HPar HCol HAE; subst E.
apply HNCol, not_strict_par1 with D A; Col.
Qed.

(** D, E and F are the symmetric points of A, B and C with respect to the
    midpoints of the opposite sides, so that A, B and C are the midpoints of
    E F, D F and D E. *)

Lemma construct_triangle : forall A B C,
  ~ collinear A B C -> exists D E F,
  collinear B D F /\ collinear A E F /\ collinear C D E /\
  parallel A B C D /\ parallel A C B D /\ parallel B C A E /\
  parallel A B C E /\ parallel A C B F /\ parallel B C A F /\
  D <> E /\ D <> F /\ E <> F.
Proof.
intros A B C HNCol.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (midpoint_existence B C) as [Ma HMa].
destruct (midpoint_existence A C) as [Mb HMb].
destruct (midpoint_existence A B) as [Mc HMc].
destruct (symmetric_point_construction A Ma) as [D HD].
destruct (symmetric_point_construction B Mb) as [E HE].
destruct (symmetric_point_construction C Mc) as [F HF].
assert (HPlg1 : parallelogram A B D C)
  by (apply mid_plg with Ma; [right|..]; assumption).
assert (HPlg2 : parallelogram B A E C)
  by (apply mid_plg with Mb; [right|..]; Midpoint).
assert (HPlg3 : parallelogram C A F B)
  by (apply mid_plg with Mc; [right|..]; Midpoint).
assert (HBD : B <> D)
  by (intro; subst D; apply HAC, (symmetric_point_uniqueness B Ma); Midpoint).
assert (HAE : A <> E)
  by (intro; subst E; apply HBC, (symmetric_point_uniqueness A Mb); Midpoint).
assert (HAF : A <> F)
  by (intro; subst F; apply HBC, (symmetric_point_uniqueness A Mc); Midpoint).
assert (HMB : midpoint B D F).
  {
  apply eqv_mid, eqv_trans with C A; [|left; assumption].
  apply eqv_comm, eqv_sym, eqv_permut; left; assumption.
  }
assert (HMA : midpoint A E F).
  {
  apply eqv_mid, eqv_trans with C B;
  [apply eqv_comm, eqv_sym, eqv_permut; left; assumption|].
  apply eqv_permut; left; assumption.
  }
assert (HMC : midpoint C D E).
  {
  apply eqv_mid, eqv_trans with B A; [|left; assumption].
  apply eqv_sym, eqv_comm; left; assumption.
  }
exists D, E, F.
repeat split;
[apply midpoint_col in HMB; Col|apply midpoint_col in HMA; Col
|apply midpoint_col in HMC; Col
|apply par_right_comm, plg_par_1; auto|apply plg_par_2; auto
|apply plg_par_2; auto|apply par_comm, plg_par_1; auto
|apply par_comm, plg_par_1; auto|apply par_left_comm, plg_par_2; auto| | |].
- intro; subst E; apply l7_3 in HMC; subst D.
  apply HAB, (symmetric_point_uniqueness C Ma); Midpoint.
- intro; subst F; apply l7_3 in HMB; auto.
- intro; subst F; apply l7_3 in HMA; auto.
Qed.

Lemma diff_not_col_col_par4_mid : forall A B C D E,
  D <> E -> ~ collinear A B C -> collinear C D E -> parallel A B C D ->
  parallel A B C E -> parallel A E B C -> parallel A C B D ->
  midpoint C D E.
Proof.
intros A B C D E HDE HNCol HCol HPar1 HPar2 HPar3 HPar4.
assert (HPlg1 : parallelogramNdg A B C E)
  by (apply parallel_2_plg; [Col|Par|Par]).
assert (HPlg2 : parallelogramNdg C A B D)
  by (apply parallel_2_plg; [Col|Par|Par]).
destruct (plg_cong A B C E) as [HCong1 _]; [apply HPlg1|].
destruct (plg_cong C A B D) as [HCong2 _]; [apply HPlg2|].
apply cong_col_mid; [assumption|Col|CongR].
Qed.

Lemma altitude_is_perp_bisect : forall A B C O A1 E F,
  A <> O -> E <> F -> perpendicular A A1 B C -> collinear O A1 A ->
  collinear A E F -> parallel B C A E -> midpoint A E F ->
  perpendicularBisector A O E F.
Proof.
intros A B C O A1 E F HAO HEF HPerp HCol1 HCol2 HPar HMid.
apply perp_mid_perp_bisect; [assumption|].
assert (HAE : A <> E) by (intro; treat_equalities; auto).
apply perp_sym, cop_par_perp__perp with B C.
- apply par_col_par with A; [auto|Par|Col].
- apply perp_col1 with A1; [auto|Perp|Col].
- Cop.
Qed.

(** The altitudes of A B C are the perpendicular bisectors of the triangle
    D E F of construct_triangle, hence they meet at its circumcenter. *)

Lemma altitude_intersect : forall A A1 B B1 C C1 O,
  ~ collinear A B C ->
  perpendicular A A1 B C -> perpendicular B B1 A C -> perpendicular C C1 A B ->
  collinear O A A1 -> collinear O B B1 ->
  collinear O C C1.
Proof.
intros A A1 B B1 C C1 O HNCol HPerp1 HPerp2 HPerp3 HCol1 HCol2.
destruct (construct_triangle A B C HNCol) as [D [E [F [HC1 [HC2 [HC3
  [HP1 [HP2 [HP3 [HP4 [HP5 [HP6 [HDE [HDF HEF]]]]]]]]]]]]]].
assert (HMA : midpoint A E F)
  by (apply diff_not_col_col_par4_mid with B C; [auto|Col|Col|Par..]).
assert (HMB : midpoint B D F)
  by (apply diff_not_col_col_par4_mid with A C; [auto|Col|Col|Par..]).
assert (HMC : midpoint C D E)
  by (apply diff_not_col_col_par4_mid with A B; [auto|Col|Col|Par..]).
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (perp_distinct B B1 A C HPerp2) as [HBB1 _].
destruct (eq_dec_points A O) as [|HAO].
- subst O; apply col_permutation_4, (cop_perp2__col C A C1 A B);
  [Cop|apply perp_right_comm, perp_col1 with B1; [auto|Perp|Col]|assumption].
- destruct (eq_dec_points B O) as [|HBO].
  + subst O; apply col_permutation_4, (cop_perp2__col C B C1 A B);
    [Cop|apply perp_col1 with A1; [auto|Perp|Col]|assumption].
  + destruct (eq_dec_points C O) as [|HCO]; [subst; Col|].
    assert (HPB1 : perpendicularBisector A O E F)
      by (apply altitude_is_perp_bisect with B C A1;
          [auto..|Col|Col|Par|assumption]).
    assert (HPB2 : perpendicularBisector B O D F)
      by (apply altitude_is_perp_bisect with A C B1;
          [auto..|Col|Col|Par|assumption]).
    assert (HPerp4 : perpendicular O C D E).
      {
      apply circumcenter_intersect with F A B;
      [auto..|Midpoint|Midpoint|assumption| |].
      - apply perp_bisect_sym_1; assumption.
      - apply perp_bisect_sym_1; assumption.
      }
    assert (HPerp5 : perpendicular C1 C D E).
      {
      apply perp_sym, cop_par_perp__perp with A B; [|Perp|Cop].
      apply par_symmetry, par_col_par_2 with C; [auto|Col|Par].
      }
    apply col_permutation_2, cop_perp2__col with D E; [|Perp|Perp].
    apply coplanar_pseudo_trans with A B C; Cop.
    apply coplanar_perm_2, col_cop__cop with B1; Col; Cop.
Qed.

Lemma is_orthocenter_perm : forall A B C G,
  orthocenter G A B C ->
  orthocenter G A B C /\ orthocenter G A C B /\
  orthocenter G B A C /\ orthocenter G B C A /\
  orthocenter G C A B /\ orthocenter G C B A.
Proof.
intros A B C G [HNCol [HP1 [HP2 HP3]]].
repeat split; Col; Perp.
Qed.

(* Unused in GeoCoq. *)
Lemma is_orthocenter_cases : forall A B C G,
  orthocenter G A B C \/ orthocenter G A C B \/ orthocenter G B A C \/
  orthocenter G B C A \/ orthocenter G C A B \/ orthocenter G C B A ->
  orthocenter G A B C.
Proof.
intros A B C G [HG|[HG|[HG|[HG|[HG|HG]]]]];
apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma is_orthocenter_perm_1 : forall A B C G,
  orthocenter G A B C -> orthocenter G A C B.
Proof.
intros A B C G HG; apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma is_orthocenter_perm_2 : forall A B C G,
  orthocenter G A B C -> orthocenter G B A C.
Proof.
intros A B C G HG; apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma is_orthocenter_perm_3 : forall A B C G,
  orthocenter G A B C -> orthocenter G B C A.
Proof.
intros A B C G HG; apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma is_orthocenter_perm_4 : forall A B C G,
  orthocenter G A B C -> orthocenter G C A B.
Proof.
intros A B C G HG; apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma is_orthocenter_perm_5 : forall A B C G,
  orthocenter G A B C -> orthocenter G C B A.
Proof.
intros A B C G HG; apply is_orthocenter_perm in HG; tauto.
Qed.

Lemma orthocenter_per : forall A B C H,
  rightAngle A B C -> orthocenter H A B C ->
  H = B.
Proof.
intros A B C H HPer [HNCol [HPA [HPB HPC]]].
assert (HAB : A <> B) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
assert (HPerp : perpendicular A B B C) by (apply per_perp; auto).
assert (HCol1 : collinear A B H)
  by (apply (par_id A B H), l12_9 with B C; Cop; Perp).
assert (HCol2 : collinear B C H).
  {
  assert (HCol : collinear C B H)
    by (apply (par_id C B H), l12_9 with A B; Cop; Perp).
  Col.
  }
apply l6_21 with A B C B; Col.
Qed.

Lemma orthocenter_col : forall A B C H,
  collinear H B C -> orthocenter H A B C ->
  H = B \/ H = C.
Proof.
intros A B C H HCol [HNCol [HPA [HPB HPC]]].
destruct (eq_dec_points B H) as [|HBH]; [left; auto|right].
assert (HPerp : perpendicular A H B H) by (apply perp_col1 with C; Col).
assert (HCol1 : collinear A C H)
  by (apply (par_id A C H), l12_9 with B H; Cop; Perp).
assert (HAC : A <> C) by (intro; subst; Col).
apply l6_21 with B C A C; Col.
Qed.

Lemma third_altitude : forall A B C H,
  ~ collinear A B C -> perpendicular A H B C -> perpendicular B H A C ->
  C <> H -> perpendicular C H A B.
Proof.
intros A B C H HNCol HPerp1 HPerp2 HCH.
assert (HAB : A <> B) by (intro; subst; Col).
destruct (perp_exists C A B HAB) as [H' HPerp3].
assert (HCol : collinear H C H')
  by (apply (altitude_intersect A H B H C H' H); Col).
apply (perp_col4 C H' A B C H A B); Col.
Qed.

Lemma perp_axes__perp : forall O A A' X Y Z H,
  perpendicular O A O A' -> collinear O A X -> collinear O A Y ->
  collinear O A' Z -> collinear O A' H -> O <> Y -> O <> Z -> X <> Y ->
  perpendicular X H Y Z -> perpendicular Y H X Z.
Proof.
intros O A A' X Y Z H HPerp HCol1 HCol2 HCol3 HCol4 HOY HOZ HXY HPerp1.
destruct (eq_dec_points Z H) as [|HZH]; [subst; Perp|].
assert (HNC : ~ collinear O A A')
  by (apply perp_not_col, perp_col4 with O A O A'; Col; assert_diffs; auto).
apply perp_right_comm, (third_altitude Z X Y H).
- intro; apply HNC; assert_diffs; ColR.
- apply perp_col4 with O A' O A; Col; Perp; ColR.
- Perp.
- apply (perp_col2__neq O A A' Y H); auto.
Qed.

End Orthocenter.

#[global]
Hint Resolve
     is_orthocenter_perm_1
     is_orthocenter_perm_2
     is_orthocenter_perm_3
     is_orthocenter_perm_4
     is_orthocenter_perm_5 : Orthocenter.

#[global]
Hint Resolve is_orthocenter_coplanar : cop.