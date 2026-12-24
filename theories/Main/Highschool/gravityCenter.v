Require Export GeoCoq.Main.Annexes.midpoint_theorems.
Require Export GeoCoq.Main.Highschool.varignon.

Section GravityCenter.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(**
Center of gravity

#
<applet name="ggbApplet" code="geogebra.GeoGebraApplet" archive="geogebra.jar"
	codebase="http://jars.geogebra.org/webstart/4.2/unsigned/"
	width="917" height="865">
	<param name="ggbBase64" value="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" />
	<param name="java_arguments" value="-Xmx1024m -Djnlp.packEnabled=true" />
	<param name="cache_archive" value="geogebra.jar, geogebra_main.jar, geogebra_gui.jar, geogebra_cas.jar, geogebra_algos.jar, geogebra_export.jar, geogebra_javascript.jar, jlatexmath.jar, jlm_greek.jar, jlm_cyrillic.jar, geogebra_properties.jar" />
	<param name="cache_version" value="4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0, 4.2.47.0" />
	<param name="showResetIcon" value="false" />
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
#

**)

Lemma intersection_two_medians_exist : forall A B C I J,
  ~ collinear A B C -> midpoint I B C -> midpoint J A C ->
  exists G, collinear G A I /\ collinear G B J.
Proof.
intros A B C I J HNCol [HBet1 _] [HBet2 _].
destruct (inner_pasch A B C J I HBet2 HBet1) as [G [HBet3 HBet4]].
exists G; split; Col.
Qed.

Lemma intersection_two_medians_exist_unique : forall A B C I J,
  ~ collinear A B C -> midpoint I B C -> midpoint J A C ->
  exists! G, collinear G A I /\ collinear G B J.
Proof.
intros A B C I J HNCol HI HJ.
destruct (intersection_two_medians_exist A B C I J HNCol HI HJ)
  as [G [HCol1 HCol2]].
exists G; split; [split; assumption|intros G' [HCol1' HCol2']].
assert (HBC : B <> C) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HIB : I <> B) by (intro; treat_equalities; auto).
assert (HJB : J <> B)
  by (intro; subst; apply HNCol; apply midpoint_col in HJ; Col).
assert (HCol3 := midpoint_col B I C HI).
apply (l6_21 A I B J); [intro; apply HNCol; ColR|auto|Col..].
Qed.

Definition centroid G A B C :=
  ~ collinear A B C /\
  exists I J, midpoint I B C /\ midpoint J A C /\
              collinear G A I /\ collinear G B J.

Lemma is_gravity_center_coplanar : forall A B C G,
  centroid G A B C -> Coplanar G A B C.
Proof.
intros A B C G [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]].
exists I; left; split; [Col|apply midpoint_col in HI; Col].
Qed.

Lemma is_gravity_center_exist_unique : forall A B C,
  ~ collinear A B C -> exists! G, centroid G A B C.
Proof.
intros A B C HNCol.
destruct (midpoint_existence B C) as [I HI].
destruct (midpoint_existence A C) as [J HJ].
destruct (intersection_two_medians_exist_unique A B C I J HNCol HI HJ)
  as [G [[HCol1 HCol2] HU]].
exists G; split.
- split; [assumption|exists I, J; split; [|split; [|split]]; assumption].
- intros G' [_ [I' [J' [HI' [HJ' [HCol1' HCol2']]]]]].
  assert (HII' : I = I') by (apply (l7_17 B C); assumption).
  assert (HJJ' : J = J') by (apply (l7_17 A C); assumption).
  subst; apply HU; split; assumption.
Qed.

Ltac intersection_medians G A B C I J H1 H2 H3 :=
  let T := fresh in
  assert (T := intersection_two_medians_exist A B C I J H1 H2 H3);
  ex_and T G.

Tactic Notation "Name" ident(G) "the" "intersection" "of" "the" "medians"
  "(" ident(A) ident(I) ")" "which" "is" "a" "median" "since" ident(H2)
  "and" "(" ident(B) ident(J) ")" "which" "is" "a" "median" "since" ident(H3)
  "of" "the" "non-flat" "triangle" ident(A) ident(B) ident(C) ident(H1) :=
  intersection_medians G A B C I J H1 H2 H3.

Lemma is_gravity_center_diff_1 : forall A B C G,
  centroid G A B C -> G <> A.
Proof.
intros A B C G [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]] HGA; subst G.
assert (HAC : A <> C) by (intro; subst; Col).
assert (HJA : J <> A) by (intro; treat_equalities; auto).
apply HNCol; apply midpoint_col in HJ; ColR.
Qed.

Lemma is_gravity_center_diff_2 : forall A B C G,
  centroid G A B C -> G <> B.
Proof.
intros A B C G [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]] HGB; subst G.
assert (HBC : B <> C) by (intro; subst; Col).
assert (HIB : I <> B) by (intro; treat_equalities; auto).
apply HNCol; apply midpoint_col in HI; ColR.
Qed.

Lemma is_gravity_center_diff_3 : forall A B C G,
  centroid G A B C -> G <> C.
Proof.
intros A B C G [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]] HGC; subst G.
assert (HBC : B <> C) by (intro; subst; Col).
assert (HIC : I <> C) by (intro; treat_equalities; auto).
apply HNCol; apply midpoint_col in HI; ColR.
Qed.

(** We don't have ratio so we express that AG=2/3 AA' using midpoints. If M is
    the midpoint of B G, then the midpoint of A' G' is also the midpoint of
    B' M (varignon_mid for B C A G), hence on the medians from A and B. *)

Lemma is_gravity_center_third : forall A B C G G' A',
  centroid G A B C -> midpoint G' A G -> midpoint A' B C ->
  midpoint G A' G'.
Proof.
intros A B C G G' A' HG HG' HA'.
destruct HG as [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]].
assert (HIA' : I = A') by (apply (l7_17 B C); assumption); subst I.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
assert (HJA : J <> A) by (intro; treat_equalities; auto).
assert (HJB : J <> B)
  by (intro; subst; apply HNCol; apply midpoint_col in HJ; Col).
assert (HAA' : A <> A')
  by (intro; subst; apply HNCol; apply midpoint_col in HA'; Col).
assert (HCol3 := midpoint_col B A' C HA').
assert (HCol4 := midpoint_col A J C HJ).
assert (HNCol1 : ~ collinear A A' B) by (intro; apply HNCol; ColR).
assert (HGA : G <> A) by (intro; subst; apply HNCol; ColR).
assert (HGB : G <> B) by (intro; subst; apply HNCol1; Col).
destruct (midpoint_existence B G) as [M HM].
destruct (varignon_mid B C A G A' J G' M) as [N [HN1 HN2]];
[assumption|Midpoint|assumption|assumption|].
assert (HNG : N = G).
  {
  assert (HCol5 := midpoint_col A G' G HG').
  assert (HCol6 := midpoint_col B M G HM).
  assert (HCol7 := midpoint_col A' N G' HN1).
  assert (HCol8 := midpoint_col J N M HN2).
  assert (HG'A : G' <> A) by (intro; treat_equalities; auto).
  assert (HMB : M <> B) by (intro; treat_equalities; auto).
  apply (l6_21 A A' B J); [assumption|auto| |Col| |Col].
  - destruct (eq_dec_points A' G'); [treat_equalities; Col|ColR].
  - destruct (eq_dec_points J M); [treat_equalities; Col|ColR].
  }
subst; assumption.
Qed.

Lemma is_gravity_center_col : forall A B C G I,
  centroid G A B C -> midpoint I A B ->
  collinear G I C.
Proof.
intros A B C G I HG HI.
assert (Hdup := HG); destruct Hdup as [_ [A' [J [HA' _]]]].
destruct (midpoint_existence A G) as [G' HG'].
destruct (midpoint_existence C G) as [M HM].
assert (HMid := is_gravity_center_third A B C G G' A' HG HG' HA').
destruct (varignon_mid A B C G I A' M G') as [N [HN1 HN2]];
[assumption..|].
assert (HNG : N = G) by (apply (l7_17 A' G'); assumption); subst N.
destruct (eq_dec_points G M); [treat_equalities; Col|].
apply midpoint_col in HN1; apply midpoint_col in HM; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma three_medians_intersect : forall A B C I J K,
  ~ collinear A B C ->
  midpoint I B C -> midpoint J A C -> midpoint K A B ->
  exists G, collinear G A I /\ collinear G B J /\ collinear G C K.
Proof.
intros A B C I J K HNCol HI HJ HK.
destruct (intersection_two_medians_exist A B C I J HNCol HI HJ)
  as [G [HCol1 HCol2]].
assert (HG : centroid G A B C) by (split; [|exists I, J]; auto).
exists G; split; [assumption|split; [assumption|]].
assert (HCol3 := is_gravity_center_col A B C G K HG HK); Col.
Qed.

(** If M is the midpoint of B G, the midpoint of A' A'', which is G, is also
    the midpoint of B' M (varignon_mid for A C B G), hence G is on the median
    from B. *)

Lemma is_gravity_center_third_reci : forall A B C G A' A'',
  midpoint A' B C -> midpoint A'' A G -> midpoint G A' A'' ->
  ~ collinear A B C ->
  centroid G A B C.
Proof.
intros A B C G A' A'' HA' HA'' HG HNCol.
destruct (midpoint_existence A C) as [B' HB'].
destruct (midpoint_existence B G) as [M HM].
destruct (varignon_mid A C B G B' A' M A'') as [N [HN1 HN2]];
[assumption|Midpoint|assumption|assumption|].
assert (HNG : N = G) by (apply (l7_17 A' A''); assumption); subst N.
split; [assumption|exists A', B'; split; [assumption|split; [assumption|]]].
split.
- assert (HGA'' : G <> A'')
    by (intro; treat_equalities; apply HNCol; apply midpoint_col in HA'; Col).
  apply midpoint_col in HA''; apply midpoint_col in HG; ColR.
- destruct (eq_dec_points G M); [treat_equalities; Col|].
  apply midpoint_col in HN1; apply midpoint_col in HM; ColR.
Qed.

Lemma is_gravity_center_perm : forall A B C G,
  centroid G A B C ->
  centroid G A B C /\ centroid G A C B /\
  centroid G B A C /\ centroid G B C A /\
  centroid G C A B /\ centroid G C B A.
Proof.
intros A B C G HG.
destruct (midpoint_existence A B) as [K HK].
assert (HCol3 := is_gravity_center_col A B C G K HG HK).
destruct HG as [HNCol [I [J [HI [HJ [HCol1 HCol2]]]]]].
repeat split; try (intro; apply HNCol; Col);
[exists I, J|exists I, K|exists J, I|exists J, K|exists K, I|exists K, J];
(split; [Midpoint|split; [Midpoint|split; Col]]).
Qed.

Lemma is_gravity_center_perm_1 : forall A B C G,
  centroid G A B C -> centroid G A C B.
Proof.
intros A B C G HG; apply is_gravity_center_perm in HG; tauto.
Qed.

Lemma is_gravity_center_perm_2 : forall A B C G,
  centroid G A B C -> centroid G B A C.
Proof.
intros A B C G HG; apply is_gravity_center_perm in HG; tauto.
Qed.

Lemma is_gravity_center_perm_3 : forall A B C G,
  centroid G A B C -> centroid G B C A.
Proof.
intros A B C G HG; apply is_gravity_center_perm in HG; tauto.
Qed.

Lemma is_gravity_center_perm_4 : forall A B C G,
  centroid G A B C -> centroid G C A B.
Proof.
intros A B C G HG; apply is_gravity_center_perm in HG; tauto.
Qed.

Lemma is_gravity_center_perm_5 : forall A B C G,
  centroid G A B C -> centroid G C B A.
Proof.
intros A B C G HG; apply is_gravity_center_perm in HG; tauto.
Qed.

Lemma is_gravity_center_cases : forall A B C G,
  centroid G A B C \/ centroid G A C B \/ centroid G B A C \/
  centroid G B C A \/ centroid G C A B \/ centroid G C B A ->
  centroid G A B C.
Proof.
intros A B C G [HG|[HG|[HG|[HG|[HG|HG]]]]];
apply is_gravity_center_perm in HG; tauto.
Qed.

End GravityCenter.
(* If we prove it with "Context `{Tn:Tarski_neutral}." we do not
   get the warning "the hint: eapply @is_gravity_center_perm_1 will only be used
   by eauto". There must be a bug with the handling of bases of hints. *)
#[global]
Hint Resolve is_gravity_center_coplanar : cop.

#[global]
Hint Resolve
     is_gravity_center_perm_1
     is_gravity_center_perm_2
     is_gravity_center_perm_3
     is_gravity_center_perm_4
     is_gravity_center_perm_5 : gravitycenter.

Ltac permutation_intro_in_goal :=
 match goal with
 | |- parallel ?A ?B ?C ?D => apply Par_cases
 | |- parallelNonReflexive ?A ?B ?C ?D => apply Par_strict_cases
 | |- perpendicular ?A ?B ?C ?D => apply Perp_cases
 | |- perpendicularAt ?X ?A ?B ?C ?D => apply Perp_in_cases
 | |- rightAngle ?A ?B ?C => apply Per_cases
 | |- midpoint ?A ?B ?C => apply Mid_cases
 | |- ~ collinear ?A ?B ?C => apply NCol_cases
 | |- collinear ?A ?B ?C => apply Col_cases
 | |- betweenNonStrict ?A ?B ?C => apply Bet_cases
 | |- congruent ?A ?B ?C ?D => apply Cong_cases
 | |- centroid ?G ?A ?B ?C => apply is_gravity_center_cases
 end.

Ltac Gravitycenter := auto with gravitycenter.

Ltac sfinish := spliter; repeat match goal with
 | |- betweenNonStrict ?A ?B ?C => Between; eBetween
 | |- collinear ?A ?B ?C => ColR
 | |- ~ collinear ?A ?B ?C => Col
 | |- ~ collinear ?A ?B ?C => intro;search_contradiction
 | |- parallel ?A ?B ?C ?D => Par
 | |- parallelNonReflexive ?A ?B ?C ?D => Par
 | |- perpendicular ?A ?B ?C ?D => Perp
 | |- perpendicularAt ?A ?B ?C ?D ?E => Perp
 | |- rightAngle ?A ?B ?C => Perp
 | |- congruent ?A ?B ?C ?D => Cong;CongR
 | |- centroid ?G ?A ?B ?C => Gravitycenter
 | |- midpoint ?A ?B ?C => Midpoint
 | |- ?A<>?B => assumption
 | |- ?A<>?B => apply swap_diff;assumption
 | |- ?A<>?B => intro;treat_equalities; solve [search_contradiction]
 | |- ?G1 /\ ?G2 => split
 | |- _ => try assumption
end.

Ltac perm_apply t :=
 permutation_intro_in_goal;
 try_or ltac:(apply t;solve [finish]).