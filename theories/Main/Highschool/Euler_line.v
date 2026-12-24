Require Export GeoCoq.Main.Annexes.midpoint_theorems.
Require Export GeoCoq.Main.Highschool.circumcenter.
Require Export GeoCoq.Main.Highschool.orthocenter.
Require Export GeoCoq.Main.Highschool.midpoint_thales.
Require Export GeoCoq.Main.Highschool.concyclic.
Require Export GeoCoq.Main.Highschool.gravityCenter.

Import concyclic.

Ltac assert_cops_new_euler :=
  match goal with
  | H : orthocenter ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply is_orthocenter_coplanar, H)
  | H : centroid ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply is_gravity_center_coplanar, H)
  end.

Ltac assert_cops_step ::=
  first [assert_cops_step_ch10|assert_cops_new_circumcenter
        |assert_cops_new_euler].

Section Euler_line.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(**
<applet name="ggbApplet" code="geogebra.GeoGebraApplet" archive="geogebra.jar"
        codebase="http://www.geogebra.org/webstart/4.0/unsigned/"
        width="796" height="466">
        <param name="ggbBase64" value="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" />
        <param name="image" value="http://www.geogebra.org/webstart/loading.gif" />
        <param name="boxborder" value="false" />
        <param name="centerimage" value="true" />
        <param name="java_arguments" value="-Xmx512m -Djnlp.packEnabled=true" />
        <param name="cache_archive" value="geogebra.jar, geogebra_main.jar, geogebra_gui.jar, geogebra_cas.jar, geogebra_algos.jar, geogebra_export.jar, geogebra_javascript.jar, jlatexmath.jar, jlm_greek.jar, jlm_cyrillic.jar, geogebra_properties.jar" />
        <param name="cache_version" value="4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0, 4.0.19.0" />
        <param name="showResetIcon" value="false" />
        <param name="showAnimationButton" value="true" />
        <param name="enableRightClick" value="false" />
        <param name="errorDialogsActive" value="true" />
        <param name="enableLabelDrags" value="false" />
        <param name="showMenuBar" value="false" />
        <param name="showToolBar" value="false" />
        <param name="showToolBarHelp" value="false" />
        <param name="showAlgebraInput" value="false" />
        <param name="useBrowserForJS" value="true" />
        <param name="allowRescaling" value="true" />
C'est une appliquette Java créée avec GeoGebra ( www.geogebra.org) - Il semble que Java ne soit pas installé sur votre ordinateur, merci d'aller sur www.java.com
</applet>
*)

(* Unused in GeoCoq. *)
Lemma concyclic_not_col_or_eq_aux : forall A B C D,
  concyclic A B C D -> A = B \/ A = C \/ B = C \/ ~ collinear A B C.
Proof.
intros A B C D [_ [O [P [HA [HB [HC _]]]]]].
destruct (eq_dec_points A B); [left; assumption|].
destruct (eq_dec_points A C); [right; left; assumption|].
destruct (eq_dec_points B C); [right; right; left; assumption|].
right; right; right; apply (circles.onc3__ncol O P); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma concyclic_not_col_or_eq : forall A B C A',
  concyclic A B C A' ->
  A' = C \/ A' = B \/ A = B \/ A = C \/ A = A' \/
  (~ collinear A B A' /\ ~ collinear A C A').
Proof.
intros A B C A' [_ [O [P [HA [HB [HC HA']]]]]].
destruct (eq_dec_points A' C); [left; assumption|].
destruct (eq_dec_points A' B); [right; left; assumption|].
destruct (eq_dec_points A B); [right; right; left; assumption|].
destruct (eq_dec_points A C); [right; right; right; left; assumption|].
destruct (eq_dec_points A A'); [right; right; right; right; left; assumption|].
right; right; right; right; right.
split; apply (circles.onc3__ncol O P); auto.
Qed.

(** With the definition of orthocenter, the triangle cannot have a right
    angle: if it is at B, then H = B, but B H is perpendicular to A C. *)

(* Unused in GeoCoq. *)
Lemma Euler_line_special_case : forall A B C G H O,
  rightAngle A B C -> centroid G A B C -> orthocenter H A B C ->
  circumcenter O A B C ->
  collinear G H O.
Proof.
intros A B C G H O HPer HG HH HO.
assert (HHB := orthocenter_per A B C H HPer HH).
destruct HH as [_ [_ [HPerp _]]].
destruct (perp_distinct B H A C HPerp) as [HBH _].
exfalso; apply HBH; symmetry; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma gravity_center_change_triangle : forall A B C G I B' C',
  centroid G A B C -> midpoint I B C -> midpoint I B' C' ->
  ~ collinear A B' C' ->
  centroid G A B' C'.
Proof.
intros A B C G I B' C' HG HI HI' HNCol.
destruct (midpoint_existence A G) as [G' HG'].
apply (is_gravity_center_third_reci A B' C' G I G');
[assumption|assumption|apply (is_gravity_center_third A B C)|]; assumption.
Qed.

(** If A' is the point of the circumcircle diametrically opposite to A and I
    the midpoint of B C, then B H C A' is a parallelogram, hence I is the
    midpoint of H A' and G, which is on the median A I, is the centroid of
    A H A' when this triangle is not flat. *)

Lemma euler_aux : forall A A' H O I G G',
  midpoint O A A' -> midpoint I H A' -> midpoint G' A G -> midpoint G I G' ->
  collinear G H O.
Proof.
intros A A' H O I G G' HO HI HG' HG.
destruct (col_dec A H A') as [HCol|HNCol].
- assert (HAIG : collinear A I G).
    {
    destruct (eq_dec_points G G') as [|HGG']; [subst; treat_equalities; Col|].
    apply midpoint_col in HG'; apply midpoint_col in HG; ColR.
    }
  assert (HCol1 := midpoint_col A O A' HO).
  assert (HCol2 := midpoint_col H I A' HI).
  destruct (eq_dec_points A I) as [|HAI].
  + subst I.
    assert (HGG' : G = G')
      by (apply between_equality with A; destruct HG; destruct HG'; Between).
    subst G'; treat_equalities.
    destruct (eq_dec_points A A') as [|HAA']; [treat_equalities; Col|ColR].
  + destruct (eq_dec_points H A') as [|HHA']; [treat_equalities; ColR|].
    destruct (eq_dec_points A A') as [|HAA']; [treat_equalities; ColR|ColR].
- assert (HC := is_gravity_center_third_reci A H A' G I G' HI HG' HG HNCol).
  apply is_gravity_center_perm_1 in HC.
  assert (HCol := is_gravity_center_col A A' H G O HC HO); Col.
Qed.

Lemma Euler_line : forall A B C G H O,
  ~ collinear A B C -> centroid G A B C -> orthocenter H A B C ->
  circumcenter O A B C ->
  collinear G H O.
Proof.
intros A B C G H O HNCol HG HH HO.
destruct (symmetric_point_construction A O) as [A' HA'].
destruct (midpoint_existence B C) as [I HI].
destruct (midpoint_existence A G) as [G' HG'].
apply (euler_aux A A' H O I G G');
[assumption| |assumption|apply (is_gravity_center_third A B C); assumption].
assert (Hdup := HH); destruct Hdup as [_ [HPerpA [HPerpB HPerpC]]].
destruct (perp_distinct B H A C HPerpB) as [HBH _].
destruct (perp_distinct C H A B HPerpC) as [HCH _].
destruct (circumcenter_cong O A B C HO) as [HCong1 [HCong2 HCong3]].
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
assert (HAO : A <> O) by (intro; treat_equalities; auto).
assert (HAA' : A <> A') by (intro; treat_equalities; auto).
assert (HBA' : B <> A').
  {
  intro; subst A'; apply HCH; symmetry.
  apply (orthocenter_per A C B H); [|apply is_orthocenter_perm_1, HH].
  apply (midpoint_thales O A B C); [Col|assumption|CongR].
  }
assert (HCA' : C <> A').
  {
  intro; subst A'; apply HBH; symmetry.
  apply (orthocenter_per A B C H); [|assumption].
  apply (midpoint_thales O A C B); [Col|assumption|CongR].
  }
assert (HNCol1 : ~ collinear A A' B)
  by (apply (circles.onc3__ncol O A); unfold onCircle; Cong; CongR).
assert (HNCol2 : ~ collinear A A' C)
  by (apply (circles.onc3__ncol O A); unfold onCircle; Cong; CongR).
assert (HPerB : rightAngle A B A')
  by (apply (midpoint_thales O A A' B); [assumption..|CongR]).
assert (HPerC : rightAngle A C A')
  by (apply (midpoint_thales O A A' C); [assumption..|CongR]).
assert (HCop1 := is_orthocenter_coplanar A B C H HH).
destruct HO as [_ [_ HCop2]].
assert (HCop3 : Coplanar B C A A')
  by (apply col_cop__cop with O; [Cop|auto|apply midpoint_col in HA'; Col]).
assert (HPar1 : parallel B H C A').
  {
  apply (l12_9 B H C A' A C); [CopR..|Perp|].
  assert (HP := per_perp A C A' HAC HCA' HPerC); Perp.
  }
assert (HPar2 : parallel C H B A').
  {
  apply (l12_9 C H B A' A B); [CopR..|Perp|].
  assert (HP := per_perp A B A' HAB HBA' HPerB); Perp.
  }
assert (HNCol3 : ~ collinear B H C)
  by (intro; destruct (orthocenter_col A B C H); Col).
destruct (par_2_plg B H C A') as [_ [M [HM1 HM2]]];
[assumption|assumption|Par|].
assert (HMI : M = I) by (apply (l7_17 B C); assumption).
subst; assumption.
Qed.

End Euler_line.