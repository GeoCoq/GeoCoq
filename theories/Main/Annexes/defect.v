Require Export GeoCoq.Main.Annexes.saccheri.

Section sumAnglesDefect.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma defect_distincts : forall A B C D E F,
  sumAnglesDefect A B C D E F ->
  A <> B /\ B <> C /\ A <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F [G [H [I [HTri HSuppa]]]].
assert_diffs; repeat split; auto.
Qed.

Lemma ex_defect : forall A B C,
  A <> B -> B <> C -> A <> C ->
  exists D E F, sumAnglesDefect A B C D E F.
Proof.
intros A B C HAB HBC HAC.
destruct (ex_trisuma A B C) as [G [H [I HTri]]]; auto.
destruct (ex_suppa G H I) as [D [E [F HSuppa]]]; [assert_diffs; auto..|].
exists D, E, F, G, H, I; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma conga_defect__defect : forall A B C D E F D' E' F',
  sumAnglesDefect A B C D E F -> congruentAngles D E F D' E' F' ->
  sumAnglesDefect A B C D' E' F'.
Proof.
intros A B C D E F D' E' F' [G [H [I [HTri HSuppa]]]] HCongA.
exists G, H, I; split; [assumption|].
assert_diffs; apply (conga2_suppa__suppa G H I D E F); CongA.
Qed.

Lemma defect2__conga : forall A B C D E F D' E' F',
  sumAnglesDefect A B C D E F -> sumAnglesDefect A B C D' E' F' ->
  congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F D' E' F' [G [H [I [HTri HSuppa]]]]
       [G' [H' [I' [HTri' HSuppa']]]].
apply (suppa2__conga456 G H I); [assumption|].
assert_diffs; apply (conga2_suppa__suppa G' H' I' D' E' F'); CongA.
apply (trisuma2__conga A B C); assumption.
Qed.

Lemma defect_perm_231 : forall A B C D E F,
  sumAnglesDefect A B C D E F -> sumAnglesDefect B C A D E F.
Proof.
intros A B C D E F [G [H [I [HTri HSuppa]]]].
exists G, H, I; split; [apply trisuma_perm_231, HTri|assumption].
Qed.

Lemma defect_perm_312 : forall A B C D E F,
  sumAnglesDefect A B C D E F -> sumAnglesDefect C A B D E F.
Proof.
intros A B C D E F HDef.
apply defect_perm_231, defect_perm_231, HDef.
Qed.

Lemma defect_perm_321 : forall A B C D E F,
  sumAnglesDefect A B C D E F -> sumAnglesDefect C B A D E F.
Proof.
intros A B C D E F [G [H [I [HTri HSuppa]]]].
exists G, H, I; split; [apply trisuma_perm_321, HTri|assumption].
Qed.

Lemma defect_perm_213 : forall A B C D E F,
  sumAnglesDefect A B C D E F -> sumAnglesDefect B A C D E F.
Proof.
intros A B C D E F HDef.
apply defect_perm_321, defect_perm_312, HDef.
Qed.

Lemma defect_perm_132 : forall A B C D E F,
  sumAnglesDefect A B C D E F -> sumAnglesDefect A C B D E F.
Proof.
intros A B C D E F HDef.
apply defect_perm_321, defect_perm_231, HDef.
Qed.

Lemma conga3_defect__defect : forall A B C D E F A' B' C',
  sumAnglesDefect A B C D E F -> similarTriangles A B C A' B' C' ->
  sumAnglesDefect A' B' C' D E F.
Proof.
intros A B C D E F A' B' C' [G [H [I [HTri HSuppa]]]] HSim.
exists G, H, I; split; [|assumption].
apply (conga3_trisuma__trisuma A B C); assumption.
Qed.

Lemma col_defect__out : forall A B C D E F,
  collinear A B C -> sumAnglesDefect A B C D E F -> onRay E D F.
Proof.
intros A B C D E F HCol [G [H [I [HTri HSuppa]]]].
apply (bet_suppa__out G H I); [|assumption].
apply (col_trisuma__bet A B C); Col.
Qed.

(* Unused in GeoCoq. *)
Lemma rah_defect__out :
  hypothesis_of_right_saccheri_quadrilaterals ->
  forall A B C D E F, sumAnglesDefect A B C D E F -> onRay E D F.
Proof.
intros rah A B C D E F [G [H [I [HTri HSuppa]]]].
apply (bet_suppa__out G H I); [|assumption].
apply (t22_14__bet rah A B C), HTri.
Qed.

Lemma defect_ncol_out__rah : forall A B C D E F,
  ~ collinear A B C -> sumAnglesDefect A B C D E F -> onRay E D F ->
  hypothesis_of_right_saccheri_quadrilaterals.
Proof.
intros A B C D E F HNC [G [H [I [HTri HSuppa]]]] HOut.
apply (t22_14__rah A B C G H I); [assumption..|].
apply (out_suppa__bet D E F); [|apply suppa_sym]; assumption.
Qed.

(** The following development is inspired by The Foundations of Geometry and
    the Non-Euclidean Plane, by George E Martin, chapter 22 *)

(** Additivity of the defect : if C1 is between A and C, the defect of ABC is
    the sum of the defects of ABC1 and BC1C.
    In this proof, we have to exclude the semi-elliptical case so that the sums
    of angles behave. *)

Lemma t22_16_1 :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C C1 D E F G H I K L M,
  betweenNonStrict A C1 C ->
  sumAnglesDefect A B C1 D E F -> sumAnglesDefect B C1 C G H I ->
  sumAngles D E F G H I K L M ->
  sumAnglesLessThanStraightAngle D E F G H I /\ sumAnglesDefect A B C K L M.
Proof.
intros noah A B C C1 D E F G H I K L M HBet HDefA HDefC HSuma.
destruct (defect_distincts A B C1 D E F HDefA) as [HAB [HBC1 [HAC1 [HDE HEF]]]].
destruct (defect_distincts B C1 C G H I HDefC) as [_ [HC1C [HBC [HGH HHI]]]].
apply defect_perm_321 in HDefA.
destruct HDefA as [P [Q [R [[S [T [U [HSuma2 HSuma3]]]] HSuppa]]]].
assert (HSuma1 : sumAngles P Q R D E F A C1 C) by SumA.
assert (HInter : sumAngles S T U D E F B C1 C /\
                 sumAnglesLessThanStraightAngle S T U D E F).
  {
  assert (HSuma4 : sumAngles B C1 C A C1 B A C1 C) by SumA.
  destruct (ex_suma A C1 B D E F) as [V [W [X HSuma5]]]; auto.
  assert (HSams : sumAnglesLessThanStraightAngle P Q R D E F)
    by (apply suppa__sams; assumption).
  assert (HSams1 : sumAnglesLessThanStraightAngle S T U A C1 B)
    by (apply (t22_20 noah), HSuma2).
  assert (HSams2 : sumAnglesLessThanStraightAngle A C1 B D E F).
    {
    apply sams_lea2__sams with P Q R D E F; Lea.
    apply (sams_suma__lea456789 S T U); assumption.
    }
  assert (HSuma6 : sumAngles S T U V W X A C1 C)
    by (apply suma_assoc_1 with A C1 B D E F P Q R; assumption).
  assert (HSams3 : sumAnglesLessThanStraightAngle S T U D E F).
    {
    apply sams_lea2__sams with P Q R D E F; Lea.
    apply sams_suma__lea123789 with A C1 B; SumA.
    }
  split; [|assumption].
  destruct (ex_suma S T U D E F) as [B' [C1' [C' HSuma']]];
  [assert_diffs; auto..|].
  assert (HSuma7 : sumAngles B' C1' C' A C1 B A C1 C)
    by (apply suma_assoc_2 with S T U D E F V W X; SumA).
  apply (conga3_suma__suma S T U D E F B' C1' C');
  [assumption|assert_diffs; CongA..|].
  apply (suppa2__conga456 A C1 B).
  - apply suppa_sym, bet_suma__suppa with A C1 C; assumption.
  - apply bet__suppa; auto.
  }
clear dependent P; clear Q R.
destruct HInter as [HSuma3 HSams3].
apply defect_perm_231 in HDefC.
destruct HDefC as [P [Q [R [[V [W [X [HSuma4 HSuma5]]]] HSuppa]]]].
assert (HSuma1 : sumAngles P Q R G H I A C1 C) by SumA.
assert (HSams1 : sumAnglesLessThanStraightAngle P Q R G H I)
  by (apply bet_suma__sams with A C1 C; assumption).
assert (HSams5 : sumAnglesLessThanStraightAngle V W X B C1 C)
  by (apply (t22_20 noah), HSuma4).
assert (HSams : sumAnglesLessThanStraightAngle D E F G H I).
  {
  apply sams_lea2__sams with P Q R G H I; Lea.
  apply lea_trans with B C1 C.
  - apply (sams_suma__lea456789 S T U); assumption.
  - apply (sams_suma__lea456789 V W X); assumption.
  }
split; [assumption|].
destruct (ex_suma V W X S T U) as [A' [B' [C' HSuma6]]];
[assert_diffs; auto..|].
assert (HSams6 : sumAnglesLessThanStraightAngle V W X S T U).
  {
  apply sams_lea2__sams with V W X B C1 C; [assumption|assert_diffs; Lea|].
  apply sams_suma__lea123789 with D E F; assumption.
  }
assert (HSuma7 : sumAngles A' B' C' D E F P Q R)
  by (apply suma_assoc_2 with V W X S T U B C1 C; assumption).
assert (HSuma8 : sumAngles A' B' C' K L M A C1 C).
  {
  apply suma_assoc_1 with D E F G H I P Q R; [|assumption..].
  apply sams_assoc_2 with V W X S T U B C1 C; assumption.
  }
exists A', B', C'.
split; [|apply bet_suma__suppa with A C1 C; assumption].
clear dependent D; clear dependent E; clear dependent G; clear dependent H;
clear dependent K; clear dependent L; clear dependent P; clear dependent Q;
clear F I M R.
destruct (ex_suma V W X C1 B A) as [D [E [F HSuma]]]; [assert_diffs; auto..|].
assert (HSams : sumAnglesLessThanStraightAngle V W X C1 B A).
  {
  apply sams_lea2__sams with V W X S T U; [assumption|assert_diffs; Lea|].
  apply sams_suma__lea123789 with B A C1; SumA.
  }
apply trisuma_perm_132.
exists D, E, F; split.
- assert (HCongA : congruentAngles C1 C B A C B)
    by (assert_diffs; apply out2__conga; [apply l6_6, bet_out|Out]; Between).
  assert (HIn : insideAngle C1 C B A)
    by (assert_diffs; repeat split; auto;
        exists C1; split; [Between|right; Out]).
  assert_diffs; apply (conga3_suma__suma C1 C B C B A D E F); CongA.
  apply suma_assoc_1 with C B C1 C1 B A V W X; SumA.
- assert (HCongA : congruentAngles B A C B A C1)
    by (assert_diffs; apply out2__conga; [Out|apply bet_out; auto]).
  assert_diffs; apply (conga3_suma__suma D E F B A C1 A' B' C'); CongA.
  apply suma_assoc_2 with V W X C1 B A S T U; SumA.
Qed.

Lemma t22_16_1bis :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C C1 D E F G H I K L M,
  betweenNonStrict A C1 C ->
  sumAnglesDefect A B C1 D E F -> sumAnglesDefect B C1 C G H I ->
  sumAnglesDefect A B C K L M ->
  sumAnglesProper D E F G H I K L M.
Proof.
intros noah A B C C1 D E F G H I K L M HBet HDefA HDefB HDef.
destruct (defect_distincts A B C1 D E F HDefA) as [_ [_ [_ [HDE HEF]]]].
destruct (defect_distincts B C1 C G H I HDefB) as [_ [_ [_ [HGH HHI]]]].
destruct (ex_suma D E F G H I) as [K' [L' [M' HSuma]]]; auto.
destruct (t22_16_1 noah A B C C1 D E F G H I K' L' M') as [HSams HDef'];
[assumption..|].
split; [assumption|].
apply (conga3_suma__suma D E F G H I K' L' M'); [assumption|CongA..|].
apply (defect2__conga A B C); assumption.
Qed.

Lemma t22_16_2aux :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R,
  sumAnglesDefect A B C D1 D2 D3 -> sumAnglesDefect A B D C1 C2 C3 ->
  sumAnglesDefect A D C B1 B2 B3 -> sumAnglesDefect C B D A1 A2 A3 ->
  betweenNonStrict A O C -> betweenNonStrict B O D -> collinear A B C ->
  sumAngles D1 D2 D3 B1 B2 B3 P Q R ->
  sumAnglesProper C1 C2 C3 A1 A2 A3 P Q R.
Proof.
intros noah A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R
       HDefD HDefC HDefB HDefA HBet1 HBet2 HCol HSuma.
destruct (defect_distincts A B D C1 C2 C3 HDefC)
  as [HAB [HBD [HAD [HC1C2 HC2C3]]]].
destruct (defect_distincts C B D A1 A2 A3 HDefA)
  as [HCB [_ [HCD [HA1A2 HA2A3]]]].
destruct (defect_distincts A B C D1 D2 D3 HDefD)
  as [_ [HBC [HAC [HD1D2 HD2D3]]]].
apply col_defect__out in HDefD; [|assumption].
destruct (col_dec A D C) as [HCol1|HNC].
- assert (HCol2 : collinear C B D) by ColR.
  assert (HCol3 : collinear A B D) by ColR.
  apply col_defect__out in HDefA; [|assumption].
  apply col_defect__out in HDefB; [|assumption].
  apply col_defect__out in HDefC; [|assumption].
  split; [SumA|].
  apply (conga3_suma__suma D1 D2 D3 B1 B2 B3 P Q R);
  [assumption|apply l11_21_b; assumption..|assert_diffs; CongA].
- assert (HBO : B = O) by (apply (l6_21 A C D B); Col).
  subst O.
  apply out213_suma__conga in HSuma; [|assumption].
  destruct (t22_16_1bis noah A D C B C1 C2 C3 A1 A2 A3 B1 B2 B3)
    as [HSams HSuma1];
  [assumption|apply defect_perm_132, HDefC|apply defect_perm_321, HDefA
  |assumption|].
  split; [assumption|].
  assert_diffs; apply (conga3_suma__suma C1 C2 C3 A1 A2 A3 B1 B2 B3); CongA.
Qed.

Lemma t22_16_2aux1 :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R,
  sumAnglesDefect A B C D1 D2 D3 -> sumAnglesDefect A B D C1 C2 C3 ->
  sumAnglesDefect A D C B1 B2 B3 -> sumAnglesDefect C B D A1 A2 A3 ->
  betweenNonStrict A O C -> betweenNonStrict B O D -> collinear A B D ->
  sumAngles D1 D2 D3 B1 B2 B3 P Q R ->
  sumAnglesProper C1 C2 C3 A1 A2 A3 P Q R.
Proof.
intros noah A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R
       HDefD HDefC HDefB HDefA HBet1 HBet2 HCol HSuma.
destruct (defect_distincts A B D C1 C2 C3 HDefC)
  as [HAB [HBD [HAD [HC1C2 HC2C3]]]].
destruct (defect_distincts C B D A1 A2 A3 HDefA)
  as [HCB [_ [HCD [HA1A2 HA2A3]]]].
assert (HOut : onRay C2 C1 C3)
  by (apply (col_defect__out A B D); assumption).
split; [SumA|].
assert (HSuma1 : sumAngles C1 C2 C3 A1 A2 A3 A1 A2 A3)
  by (apply out213__suma; auto).
apply (conga3_suma__suma C1 C2 C3 A1 A2 A3 A1 A2 A3); [assumption|CongA..|].
apply (suma2__conga D1 D2 D3 B1 B2 B3); [|assumption].
destruct (t22_16_2aux noah B A D C B1 B2 B3 A1 A2 A3 D1 D2 D3 C1 C2 C3 O
                      A1 A2 A3) as [HSams HSuma2];
Col; apply defect_perm_213; assumption.
Qed.

(** In a convex quadrilateral ABCD, the sum of the defects of ABC and ADC is
    equal to the sum of the defects of ABD and CBD, both sums being proper.
    We add some hypotheses to make the proof easier *)

Lemma t22_16_2 :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R,
  sumAnglesDefect A B C D1 D2 D3 -> sumAnglesDefect A B D C1 C2 C3 ->
  sumAnglesDefect A D C B1 B2 B3 -> sumAnglesDefect C B D A1 A2 A3 ->
  betweenNonStrict A O C -> betweenNonStrict B O D ->
  sumAnglesProper D1 D2 D3 B1 B2 B3 P Q R ->
  sumAnglesProper C1 C2 C3 A1 A2 A3 P Q R.
Proof.
intros noah A B C D A1 A2 A3 B1 B2 B3 C1 C2 C3 D1 D2 D3 O P Q R
       HDefD HDefC HDefB HDefA HBet1 HBet2 [HSams HSuma].
destruct (col_dec A B C) as [HCol|HNC1];
[eapply (t22_16_2aux noah A B C D); eassumption|].
destruct (col_dec A D C) as [HCol|HNC2];
[apply (t22_16_2aux noah A D C B A1 A2 A3 D1 D2 D3 C1 C2 C3 B1 B2 B3 O);
 Between; SumA; apply defect_perm_132; assumption|].
destruct (col_dec A B D) as [HCol|HNC3];
[eapply (t22_16_2aux1 noah A B C D); eassumption|].
destruct (col_dec C B D) as [HCol|HNC4];
[destruct (t22_16_2aux1 noah C B A D C1 C2 C3 B1 B2 B3 A1 A2 A3 D1 D2 D3 O
                        P Q R) as [HSams' HSuma'];
 Between; SumA; apply defect_perm_321; assumption|].
assert (HOA : O <> A) by (intro; subst O; apply HNC3; Col).
assert (HOB : O <> B) by (intro; subst O; apply HNC1; Col).
assert (HOC : O <> C) by (intro; subst O; apply HNC4; Col).
assert (HOD : O <> D) by (intro; subst O; apply HNC2; Col).
destruct (ex_defect A B O) as [S1 [T1 [U1 HDef1]]]; [assert_diffs; auto..|].
destruct (ex_defect B C O) as [S2 [T2 [U2 HDef2]]]; [assert_diffs; auto..|].
destruct (ex_defect C D O) as [S3 [T3 [U3 HDef3]]]; [assert_diffs; auto..|].
destruct (ex_defect A D O) as [S4 [T4 [U4 HDef4]]]; [assert_diffs; auto..|].
destruct (t22_16_1bis noah A B C O S1 T1 U1 S2 T2 U2 D1 D2 D3)
  as [HSams12 HSuma12];
[assumption..|apply defect_perm_132, HDef2|assumption|].
destruct (t22_16_1bis noah A D C O S4 T4 U4 S3 T3 U3 B1 B2 B3)
  as [HSams34 HSuma34];
[assumption..|apply defect_perm_231, HDef3|assumption|].
destruct (t22_16_1bis noah B A D O S1 T1 U1 S4 T4 U4 C1 C2 C3)
  as [HSams14 HSuma14];
[assumption|apply defect_perm_213, HDef1|apply defect_perm_132, HDef4
|apply defect_perm_213, HDefC|].
destruct (t22_16_1bis noah B C D O S2 T2 U2 S3 T3 U3 A1 A2 A3)
  as [HSams23 HSuma23];
[assumption..|apply defect_perm_132, HDef3|apply defect_perm_213, HDefA|].
destruct (ex_suma D1 D2 D3 S3 T3 U3) as [V [W [X HSuma1]]];
[assert_diffs; auto..|].
assert (HSams1 : sumAnglesLessThanStraightAngle D1 D2 D3 S3 T3 U3)
  by (assert_diffs; apply sams_lea2__sams with D1 D2 D3 B1 B2 B3; Lea;
      apply (sams_suma__lea456789 S4 T4 U4); assumption).
assert (HSuma2 : sumAngles V W X S4 T4 U4 P Q R)
  by (apply suma_assoc_2 with D1 D2 D3 S3 T3 U3 B1 B2 B3; SumA).
assert (HSams2 : sumAnglesLessThanStraightAngle V W X S4 T4 U4)
  by (apply sams_assoc_2 with D1 D2 D3 S3 T3 U3 B1 B2 B3; SumA).
assert (HSuma3 : sumAngles A1 A2 A3 S1 T1 U1 V W X)
  by (apply suma_assoc_2 with S3 T3 U3 S2 T2 U2 D1 D2 D3; SumA).
assert (HSams3 : sumAnglesLessThanStraightAngle A1 A2 A3 S1 T1 U1)
  by (apply sams_assoc_2 with S3 T3 U3 S2 T2 U2 D1 D2 D3; SumA).
split.
- apply sams_assoc_2 with S4 T4 U4 S1 T1 U1 V W X; SumA.
- apply suma_assoc_2 with S4 T4 U4 S1 T1 U1 V W X; SumA.
Qed.

End sumAnglesDefect.

#[global]
Hint Resolve defect_perm_231 defect_perm_312 defect_perm_321 defect_perm_213
             defect_perm_132 : suma.