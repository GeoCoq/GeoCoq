Require Export GeoCoq.Main.Highschool.midpoint_thales.
Require Export GeoCoq.Main.Highschool.exercises.

Section Circumcenter.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Definition circumcenter G A B C :=
  congruent A G B G /\ congruent B G C G /\ Coplanar G A B C.

Lemma is_circumcenter_coplanar : forall A B C G,
  circumcenter G A B C -> Coplanar G A B C.
Proof.
intros A B C G [_ [_ HCop]]; assumption.
Qed.

Lemma circumcenter_cong : forall G A B C,
  circumcenter G A B C ->
  congruent A G B G /\ congruent B G C G /\ congruent C G A G.
Proof.
intros G A B C [HCong1 [HCong2 _]].
repeat split; [assumption|assumption|].
apply cong_transitivity with B G; Cong.
Qed.

Lemma is_circumcenter_perm : forall A B C G,
  circumcenter G A B C ->
  circumcenter G A B C /\ circumcenter G A C B /\
  circumcenter G B A C /\ circumcenter G B C A /\
  circumcenter G C A B /\ circumcenter G C B A.
Proof.
intros A B C G HG.
destruct (circumcenter_cong G A B C HG) as [HCong1 [HCong2 HCong3]].
destruct HG as [_ [_ HCop]].
repeat split; Cong; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma is_circumcenter_cases : forall A B C G,
  circumcenter G A B C \/ circumcenter G A C B \/
  circumcenter G B A C \/ circumcenter G B C A \/
  circumcenter G C A B \/ circumcenter G C B A ->
  circumcenter G A B C.
Proof.
intros A B C G [HG|[HG|[HG|[HG|[HG|HG]]]]];
apply is_circumcenter_perm in HG; tauto.
Qed.

Lemma is_circumcenter_perm_1 : forall A B C G,
  circumcenter G A B C -> circumcenter G A C B.
Proof.
intros A B C G HG; apply is_circumcenter_perm in HG; tauto.
Qed.

Lemma is_circumcenter_perm_2 : forall A B C G,
  circumcenter G A B C -> circumcenter G B A C.
Proof.
intros A B C G HG; apply is_circumcenter_perm in HG; tauto.
Qed.

Lemma is_circumcenter_perm_3 : forall A B C G,
  circumcenter G A B C -> circumcenter G B C A.
Proof.
intros A B C G HG; apply is_circumcenter_perm in HG; tauto.
Qed.

Lemma is_circumcenter_perm_4 : forall A B C G,
  circumcenter G A B C -> circumcenter G C A B.
Proof.
intros A B C G HG; apply is_circumcenter_perm in HG; tauto.
Qed.

Lemma is_circumcenter_perm_5 : forall A B C G,
  circumcenter G A B C -> circumcenter G C B A.
Proof.
intros A B C G HG; apply is_circumcenter_perm in HG; tauto.
Qed.

End Circumcenter.

#[global]
Hint Resolve
     is_circumcenter_perm_1
     is_circumcenter_perm_2
     is_circumcenter_perm_3
     is_circumcenter_perm_4
     is_circumcenter_perm_5 : Circumcenter.

#[global]
Hint Resolve is_circumcenter_coplanar : cop.

Ltac assert_cops_new_circumcenter :=
  match goal with
  | H : circumcenter ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply is_circumcenter_coplanar, H)
  end.

Ltac assert_cops_step ::=
  first [assert_cops_step_ch10|assert_cops_new_circumcenter].

Section Circumcenter2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(**
#
<script type="text/javascript" language="javascript" src="
http://www.geogebra.org/web/4.2/web/web.nocache.js"></script><article class="geogebraweb" data-param-width="800" data-param-height="600" 
data-param-showResetIcon="false" data-param-enableLabelDrags="false" data-param-showMenuBar="false" data-param-showToolBar="false" data-param-showAlgebraInput="false" enableLabelDrags="true" data-param-ggbbase64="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"></article>
#
**)

(* Unused in GeoCoq. *)
Lemma circumcenter_perp : forall A B C A' G,
  A <> B -> B <> C -> A <> C -> G <> A' ->
  circumcenter G A B C -> midpoint A' B C ->
  perpendicularBisector G A' B C.
Proof.
intros A B C A' G HAB HBC HAC HGA' [HCong1 [HCong2 HCop]] [HBet HCong].
apply cong_cop_perp_bisect; [assumption|assumption|Cop|Cong|Cong].
Qed.

Lemma exists_circumcenter : forall A B C,
  ~ collinear A B C -> exists G, circumcenter G A B C.
Proof.
intros A B C HNCol.
assert (HP : triangle_circumscription_principle).
  {
  apply inter_dec_plus_par_perp_perp_imply_triangle_circumscription;
  [unfold decidability_of_intersection; apply inter_dec|].
  unfold perpendicular_transversal_postulate; intros.
  apply cop_par_perp__perp with A0 B0; assumption.
  }
destruct (HP A B C HNCol) as [G [HCong1 [HCong2 HCop]]].
exists G; repeat split; [CongR|CongR|Cop].
Qed.

(* Unused in GeoCoq. *)
Lemma circumcenter_perp_all : forall A B C A' B' C' G,
  A <> B -> B <> C -> A <> C -> G <> A' -> G <> B' -> G <> C' ->
  circumcenter G A B C ->
  midpoint A' B C -> midpoint B' A C -> midpoint C' A B ->
  perpendicularBisector G A' B C /\ perpendicularBisector G B' A C /\
  perpendicularBisector G C' A B.
Proof.
intros A B C A' B' C' G HAB HBC HAC HGA' HGB' HGC' HG HA' HB' HC'.
destruct (circumcenter_cong G A B C HG) as [HCong1 [HCong2 HCong3]].
split; [|split]; apply cong_mid_perp_bisect; Cong.
Qed.

Lemma circumcenter_intersect : forall A B C A' B' C' G,
  A <> B -> G <> A' -> G <> B' -> G <> C' ->
  midpoint A' B C -> midpoint B' A C -> midpoint C' A B ->
  perpendicularBisector G A' B C -> perpendicularBisector G B' A C ->
  perpendicular G C' A B.
Proof.
intros A B C A' B' C' G HAB HGA' HGB' HGC' HA' HB' HC' HPB1 HPB2.
destruct (eq_dec_points B C) as [|HBC]; [treat_equalities; finish|].
destruct (eq_dec_points A C) as [|HAC]; [treat_equalities; finish|].
destruct (perp_bisect_cong2 G A' B C HPB1) as [HCong1 _].
destruct (perp_bisect_cong2 G B' A C HPB2) as [HCong2 _].
assert (HC'A : C' <> A) by (apply midpoint_distinct_1 with B; Midpoint).
apply perp_col1 with C'; Col.
apply perp_right_comm, per_perp; [auto|auto|].
exists B; split; [assumption|CongR].
Qed.

(** Two distinct points P and Q, both equidistant from A, B and C, would lie
    on the perpendicular bisectors of A B and A C: B and C would both be the
    image of A by the reflection about P Q. *)

(* Unused in GeoCoq. *)
Lemma is_circumcenter_uniqueness : forall A B C O O',
  A <> B -> B <> C -> A <> C ->
  circumcenter O A B C -> circumcenter O' A B C ->
  O = O'.
Proof.
intros A B C O O' HAB HBC HAC [HO1 [HO2 HCop1]] [HO'1 [HO'2 HCop2]].
assert (Hmain : forall P Q, P <> Q -> Coplanar P Q A B -> Coplanar P Q A C ->
                  congruent A P B P -> congruent B P C P ->
                  congruent A Q B Q -> congruent B Q C Q -> False).
  {
  intros P Q HPQ HCopB HCopC HP1 HP2 HQ1 HQ2.
  destruct (cong_cop_perp_bisect P Q A B) as [HRB _]; auto.
  destruct (cong_cop_perp_bisect P Q A C) as [HRC _];
  [auto|auto|assumption|apply cong_transitivity with B P; Cong
  |apply cong_transitivity with B Q; Cong|].
  apply HBC, (l10_2_uniqueness_spec P Q A); apply l10_4_spec; assumption.
  }
destruct (col_dec A B C) as [HCol|HNCol].
- exfalso; destruct (l10_2_existence A B O) as [O'' HO''].
  assert (Hc : forall X, collinear A B X -> congruent O X O'' X)
    by (intros; apply (is_image_col_cong A B); [auto|apply l10_4|]; assumption).
  destruct (eq_dec_points O O'') as [|HNE].
  + subst O''; apply l10_8 in HO''.
    destruct (l7_20 O A B) as [|HM1]; [ColR|Cong|contradiction|].
    destruct (l7_20 O A C) as [|HM2];
    [ColR|apply cong_transitivity with B O; Cong|contradiction|].
    apply HBC, (symmetric_point_uniqueness A O); assumption.
  + assert (HCop : Coplanar O O'' A B)
      by (apply reflect__coplanar in HO''; Cop).
    assert (HA := Hc A); assert (HB := Hc B); assert (HC := Hc C).
    assert (HCongA : congruent O A O'' A) by (apply HA; Col).
    assert (HCongB : congruent O B O'' B) by (apply HB; Col).
    assert (HCongC : congruent O C O'' C) by (apply HC; Col).
    apply (Hmain O O''); [assumption|assumption| |assumption|assumption|CongR
                         |CongR].
    apply col_cop__cop with B; Col; Cop.
- destruct (eq_dec_points O O') as [|HNE]; [assumption|exfalso].
  apply (Hmain O O'); try assumption;
  apply coplanar_pseudo_trans with A B C; Cop.
Qed.

End Circumcenter2.

Section Circumcenter3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma midpoint_thales_reci_circum : forall A B C O,
  rightAngle A C B -> midpoint O A B ->
  circumcenter O A B C.
Proof.
intros A B C O HPer HO.
assert (HCong := midpoint_thales_reci A B C O HPer HO); spliter.
split; finish.
Qed.

(* Unused in GeoCoq. *)
Lemma circumcenter_per : forall A B C O,
  A <> B -> B <> C -> rightAngle A B C -> circumcenter O A B C ->
  midpoint O A C.
Proof.
intros A B C O HAB HBC HPer HO.
destruct (midpoint_existence A C) as [O' HO'].
assert (HO'' := midpoint_thales_reci_circum A C B O' HPer HO').
assert (HAC : A <> C) by (intro; treat_equalities; apply l8_8 in HPer; auto).
assert (HOO' : O = O')
  by (apply is_circumcenter_uniqueness with A B C;
      [assumption..|apply is_circumcenter_perm_1, HO'']).
subst; assumption.
Qed.

End Circumcenter3.