Require Import GeoCoq.Main.Tarski_dev.Ch13_4_cos.
Require Import GeoCoq.Main.Annexes.project.
Require Import GeoCoq.Main.Annexes.half_angles.
Require Import GeoCoq.Main.Highschool.incenter.
Require Import GeoCoq.Main.Highschool.orthocenter.

(** The imports above restore the step of assert_diffs of Ch11 without the
    cases of suma, which are added back here. *)
Ltac assert_diffs_step_ch11 ::=
  first [assert_diffs_step_ch09|assert_diffs_new_ch11|assert_diffs_new_suma].

Section Beeson.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(* Clears the context except for the given hypotheses
   (and the section instances). *)
#[local] Tactic Notation "keep" ne_hyp_list(l) := clear - Tn TnEQD TE l.

Definition EqRT A B C a b c :=
  exists B' C',
    congruent a b A B' /\ onRay A B B' /\ congruent a c A C' /\ onRay A C C' /\
    perpendicularAt A A B A C /\ parallel B C B' C'.

Definition EqF P Q R S p q r s :=
  exists A B C a b c,
    congruent A B P Q /\ congruent A C R S /\ congruent a b p q /\
    congruent a c r s /\
    EqRT A B C a b c.

Lemma EqRT_diffs A B C a b c :
  EqRT A B C a b c ->
  A <> B /\ A <> C /\ a <> b /\ a <> c.
Proof. intros [B' [C' H]]; spliter; assert_diffs; auto. Qed.

Lemma EqF_diffs P Q R S p q r s :
  EqF P Q R S p q r s ->
  P <> Q /\ R <> S /\ p <> q /\ r <> s.
Proof.
intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HEQ]]]]]]]]]].
apply EqRT_diffs in HEQ; spliter; assert_diffs; auto.
Qed.

Lemma EqRT_cong A B C a b c a' b' c' :
  EqRT A B C a b c -> congruent a b a' b' -> congruent a c a' c' ->
  EqRT A B C a' b' c'.
Proof.
intros [B' [C' [HC1 [HO1 [HC2 HP]]]]] HC3 HC4.
exists B', C'; split; [CongR|split; [auto|split; [CongR|auto]]].
Qed.

Lemma EqRT_sym A B C a b c :
  perpendicularAt a a b a c -> EqRT A B C a b c -> EqRT a b c A B C.
Proof.
intros HPer1 HEQ.
assert (HD : A <> B /\ A <> C /\ a <> b /\ a <> c) by (apply EqRT_diffs; auto).
destruct HD as [HAB [HAC [Hab Hac]]].
destruct HEQ as [B' [C' [HC1 [HO1 [HC2 [HO2 [HPer2 HPar]]]]]]].
destruct (segment_construction_3 a b A B Hab HAB) as [b' [HO3 HC3]].
destruct (segment_construction_3 a c A C Hac HAC) as [c' [HO4 HC4]].
exists b', c'; do 4 (split; Cong); split; auto.
assert (HNC : ~ collinear a b c) by (apply perp_not_col; Perp).
assert (HOS : sameSide a b c c') by (apply out_one_side_1 with a; Col).
apply (l12_22_b b c b' c' a); auto.
destruct (per2_cong2__conga2 a b c A B' C') as [HCongA1 _]; Cong; Perp.
  {
  cut (perpendicular A B' A C'); Perp.
  apply perp_col4 with A B A C; Col; Perp; assert_diffs; auto.
  }
destruct (per2_cong2__conga2 a b' c' A B C) as [HCongA2 _]; Cong; Perp;
  [assert_diffs; auto..|].
  {
  cut (perpendicular a b' a c'); Perp.
  apply perp_col4 with a b a c; Col; Perp; assert_diffs; auto.
  }
apply conga_trans with A B C; [|CongA].
apply conga_trans with A B' C'; [CongA|].
cut (congruentAngles C B A C' B' A); [intro H; CongA|].
apply (l12_22_a B C B' C' A); Par.
apply out_one_side_1 with A; Col.
apply perp_not_col; Perp.
Qed.

Lemma EqF_sym P Q R S p q r s :
  EqF P Q R S p q r s <-> EqF p q r s P Q R S.
Proof.
cut (forall P Q R S p q r s, EqF P Q R S p q r s -> EqF p q r s P Q R S).
- intros H; split; intro HP; apply H; auto.
- clear P Q R S p q r s; intros P Q R S p q r s.
  intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HEQ]]]]]]]]]].
  destruct HEQ as [B' [C' HEQ]].
  exists A, B', C', A, B, C; spliter; do 4 (split; [CongR|]).
  exists B, C; split; Cong; split; [apply l6_6; auto|].
  split; Cong; split; [apply l6_6; auto|]; split; Par.
  cut (perpendicular A B' A C'); Perp.
  apply perp_col4 with A B A C; Col; [assert_diffs; auto..|].
  apply l8_14_2_1a with A; Perp.
Qed.

Lemma EqRT_abc_acb A B C a b c :
  EqRT A B C a b c <-> EqRT A C B a c b.
Proof.
cut (forall A B C a b c, EqRT A B C a b c -> EqRT A C B a c b).
- intros H; split; intro HP; apply H; auto.
- clear A B C a b c; intros A B C a b c.
  intros [B' [C' H]]; spliter; exists C', B'.
  repeat (split; Cong; Col; Perp; Par).
Qed.

Lemma EqF_abcd_badc P Q R S p q r s :
  EqF P Q R S p q r s <-> EqF R S P Q r s p q.
Proof.
cut (forall P Q R S p q r s,
       EqF P Q R S p q r s -> EqF R S P Q r s p q).
- intros H; split; intro HP; apply H; auto.
- clear P Q R S p q r s; intros P Q R S p q r s.
  intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HEQ]]]]]]]]]].
  exists A, C, B, a, c, b; repeat (split; Cong; Col; Perp; Par).
  apply EqRT_abc_acb; auto.
Qed.

Lemma EqF_cong P Q R S p q r s P' Q' R' S' p' q' r' s' :
  EqF P Q R S p q r s ->
  congruent P Q P' Q' -> congruent R S R' S' -> congruent p q p' q' ->
  congruent r s r' s' ->
  EqF P' Q' R' S' p' q' r' s'.
Proof.
intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HE]]]]]]]]]] HC5 HC6 HC7 HC8.
exists A, B, C, a, b, c; repeat split; [CongR..|assumption].
Qed.

Lemma Per_EqRT__CongA A1 B1 C1 A2 B2 C2 :
  rightAngle B2 A2 C2 ->
  EqRT A1 B1 C1 A2 B2 C2 ->
  congruentAngles A1 B1 C1 A2 B2 C2 /\ congruentAngles A1 C1 B1 A2 C2 B2.
Proof.
intros HPer1 HEQ.
assert (HD : A1 <> B1 /\ A1 <> C1 /\ A2 <> B2 /\ A2 <> C2)
  by (apply EqRT_diffs in HEQ; spliter; repeat (split; auto)).
destruct HEQ as [B [C [HC1 [HO1 [HC2 [HO2 [HPer2 HPar]]]]]]].
destruct HD as [HA1B1 [HA1C1 [HA2B2 HA2C2]]].
assert (HNC1 : ~ collinear A1 B1 C1) by (apply perp_not_col; Perp).
assert (HOS1 : sameSide A1 B1 C1 C) by (apply out_one_side_1 with A1; Col).
assert (HOS2 : sameSide A1 C1 B1 B) by (apply out_one_side_1 with A1; Col).
destruct (per2_cong2__conga2 A1 B C A2 B2 C2) as [HCongA1 HCongA2]; Cong;
  [assert_diffs; auto..|].
  {
  cut (perpendicular A1 B A1 C); Perp.
  apply perp_col4 with A1 B1 A1 C1; Col; Perp; assert_diffs; auto.
  }
assert (HCongA3 : congruentAngles B1 C1 A1 B C A1)
  by (apply (l12_22_a C1 B1 C B A1); Par).
assert (HCongA4 : congruentAngles C1 B1 A1 C B A1)
  by (apply (l12_22_a B1 C1 B C A1); Par).
split; [apply conga_trans with A1 B C|apply conga_trans with A1 C B]; CongA.
Qed.

Lemma Per2_EqF__CongA A1 B1 C1 A2 B2 C2 :
  rightAngle B1 A1 C1 -> rightAngle B2 A2 C2 ->
  EqF A1 B1 A1 C1 A2 B2 A2 C2 ->
  congruentAngles A1 B1 C1 A2 B2 C2 /\ congruentAngles A1 C1 B1 A2 C2 B2.
Proof.
intros HPer1 HPer2 HE.
assert (HD := HE); apply EqF_diffs in HD; destruct HD as [HAB [HAC [Hab Hac]]].
destruct HE as [A [B [C [a [b [c HE]]]]]].
destruct HE as [HC1 [HC2 [HC3 [HC4 HE]]]].
cut (EqRT A1 B1 C1 A2 B2 C2); [intro; apply Per_EqRT__CongA; auto|].
destruct HE as [B' [C' [HC5 [HO1 [HC6 [HO2 [HPerp1 HPar]]]]]]].
destruct (segment_construction_3 A1 B1 A2 B2) as [B3 [HO3 HC7]]; auto.
destruct (segment_construction_3 A1 C1 A2 C2) as [C3 [HO4 HC8]]; auto.
exists B3, C3; do 4 (split; Cong); split; [Perp|].
assert (HOS : sameSide A1 B1 C1 C3).
  {
  apply out_one_side_1 with A1; Col.
  cut (~ collinear B1 A1 C1); Col.
  apply per_not_col; Perp.
  }
apply l12_22_b with A1; auto.
destruct (per2_cong2__conga2 A1 B1 C1 A B C) as [HCongA1 _]; Cong; Perp.
destruct (per2_cong2__conga2 A1 B3 C3 A B' C') as [HCongA2 _];
  try solve [assert_diffs; auto|CongR].
- apply col_col_per_per with B1 C1; Col; Perp.
- cut (perpendicular A B' A C'); Perp.
  apply perp_col4 with A B A C; Col; [assert_diffs; auto..|exists A; Perp].
- apply conga_trans with A B C; CongA.
  apply conga_trans with A B' C'; CongA.
  cut (congruentAngles C B A C' B' A); [CongA|].
  apply l12_22_a; auto.
  apply out_one_side_1 with A; Col.
  cut (~ collinear B A C); Col.
  apply per_not_col; Perp; assert_diffs; auto.
Qed.

Lemma EqRT_trans A1 B1 C1 A2 B2 C2 A3 B3 C3 :
  EqRT A1 B1 C1 A2 B2 C2 ->
  EqRT A2 B2 C2 A3 B3 C3 ->
  EqRT A1 B1 C1 A3 B3 C3.
Proof.
intros HEQ1 HEQ2.
assert (HD : A1 <> B1 /\ A1 <> C1 /\
             A2 <> B2 /\ A2 <> C2 /\
             A3 <> B3 /\ A3 <> C3).
  {
  apply EqRT_diffs in HEQ1; apply EqRT_diffs in HEQ2.
  spliter; repeat (split; auto).
  }
destruct HEQ1 as [B2' [C2' [HC1 [HO1 [HC2 [HO2 [HPer1 HPar1]]]]]]].
destruct HEQ2 as [B3' [C3' [HC3 [HO3 [HC4 [HO4 [HPer2 HPar2]]]]]]].
destruct HD as [HA1B1 [HA1C1 [HA2B2 [HA2C2 [HA3B3 HA3C3]]]]].
destruct (segment_construction_3 A1 B1 A3 B3 HA1B1 HA3B3) as [B4 [HO5 HC5]].
destruct (segment_construction_3 A1 C1 A3 C3 HA1C1 HA3C3) as [C4 [HO6 HC6]].
exists B4, C4; do 5 (split; Cong).
cut (parallel B2' C2' B4 C4); [apply par_trans; Par|].
assert (HNC1 : ~ collinear A1 B1 C1) by (apply perp_not_col; Perp).
assert (HNC2 : ~ collinear A2 B2 C2) by (apply perp_not_col; Perp).
assert (HPerp : forall B C, onRay A1 B1 B -> onRay A1 C1 C ->
        rightAngle B A1 C).
  {
  intros B C HO7 HO8; cut (perpendicular A1 B A1 C); [Perp|].
  apply perp_col4 with A1 B1 A1 C1; Col; Perp; assert_diffs; auto.
  }
assert (HNC3 : ~ collinear A1 B2' C2')
  by (cut (~ collinear B2' A1 C2'); [Col|];
      apply per_not_col; [assert_diffs; auto..|apply HPerp; auto]).
destruct (per2_cong2__conga2 A1 B4 C4 A2 B3' C3') as [HCongA1 _];
  [assert_diffs; auto..|CongR|CongR|].
  {
  cut (perpendicular A2 B3' A2 C3'); [Perp|].
  apply perp_col4 with A2 B2 A2 C2; Col; Perp; assert_diffs; auto.
  }
destruct (per2_cong2__conga2 A1 B2' C2' A2 B2 C2) as [HCongA2 _];
  [assert_diffs; auto..|Perp|Cong|Cong|].
apply l12_22_b with A1.
- apply l6_7 with B1; [apply l6_6|]; auto.
- apply out_one_side_1 with A1; Col.
  apply l6_7 with C1; [apply l6_6|]; auto.
- apply conga_trans with A2 B3' C3'; CongA.
  apply conga_trans with A2 B2 C2; CongA.
  cut (congruentAngles C2 B2 A2 C3' B3' A2); CongA.
  apply (l12_22_a B2 C2 B3' C3' A2); auto.
  apply out_one_side_1 with A2; Col.
Qed.

Lemma EqF_trans A1 A2 B1 B2 C1 C2 D1 D2 E1 E2 F1 F2 :
  EqF A1 A2 B1 B2 C1 C2 D1 D2 ->
  EqF C1 C2 D1 D2 E1 E2 F1 F2 ->
  EqF A1 A2 B1 B2 E1 E2 F1 F2.
Proof.
intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HEQ1]]]]]]]]]].
intros [A' [B' [C' [a' [b' [c' [HC5 [HC6 [HC7 [HC8 HEQ2]]]]]]]]]].
exists A, B, C, a', b', c'; do 4 (split; [assumption|]).
apply EqRT_trans with A' B' C'; [|assumption].
apply EqRT_cong with a b c; [assumption|CongR..].
Qed.

Lemma Fourth_EqF_exists : forall A1 A2 B1 B2 C1 C2,
  A1 <> A2 -> B1 <> B2 -> C1 <> C2 ->
  exists X1 X2, EqF A1 A2 B1 B2 C1 C2 X1 X2.
Proof.
intros A1 A2 B1 B2 C1 C2 HNE1 HNE2 HNE3.
destruct two_distinct_points as [A [B3 HAB3]].
destruct (perp_exists A A B3 HAB3) as [C3 HP].
assert (HAC3 : A <> C3) by (assert_diffs; auto).
destruct (segment_construction_3 A B3 A1 A2) as [B4 [HO1 HC1]]; auto.
destruct (segment_construction_3 A B3 C1 C2) as [B5 [HO2 HC2]]; auto.
destruct (segment_construction_3 A C3 B1 B2) as [C4 [HO3 HC3]]; auto.
assert (HCol1 : collinear A B3 B4) by (apply out_col; assumption).
assert (HCol2 : collinear A B3 B5) by (apply out_col; assumption).
assert (HCol3 : collinear A C3 C4) by (apply out_col; assumption).
assert (HNC : ~ collinear A B3 C3) by (apply perp_not_col; Perp).
assert (HB4C4 : B4 <> C4).
  {
  assert (HAB4 : A <> B4) by (intro; treat_equalities; apply HNE1; auto).
  intro H; treat_equalities; apply HNC; ColR.
  }
assert (HAB4 : A <> B4) by (assert_diffs; auto).
assert (HAC4 : A <> C4) by (assert_diffs; auto).
assert (HPA : perpendicularAt A A B4 A C4).
  {
  apply l8_14_2_1b_bis; [|ColR..].
  apply perp_col4 with A B3 A C3; Col; Perp.
  }
assert (HED : B4 = B5 -> exists X1 X2 : Tpoint, EqF A1 A2 B1 B2 C1 C2 X1 X2).
  {
  intro H; treat_equalities.
  exists A, C4, A, B4, C4, A, B4, C4; do 4 (split; Cong).
  exists B4, C4; split; Cong.
  split; [apply out_trivial; auto|split; Cong].
  split; [apply out_trivial; auto|split; Par].
  }
elim (eq_dec_points B4 B5); [apply HED|intro HB4B5; clear HED].
destruct (parallel_existence B4 C4 B5 HB4C4) as [E1 [E2 [_ [HPar HCol4]]]].
assert (HNP : ~ parallel A C3 E1 E2).
  {
  assert (HNP :  ~ parallel E1 E2 A C3); [|intro HF; apply HNP; Par].
  apply par_not_par with B4 C4; Par.
  apply inter_uniqueness_not_par with C4; Col.
  intro H; apply HNC; ColR.
  }
assert (HCop : Coplanar A C3 E1 E2).
  {
  assert (HCop : Coplanar A B5 C4 B4) by CopR.
  apply coplanar_pseudo_trans with A B4 C4; [intro; apply HNC; ColR|..]; Cop.
  - apply coplanar_pseudo_trans with B4 B5 C4; [intro; apply HNC; ColR|..]; Cop.
    elim (eq_dec_points B5 E1); intro HB5E1; subst; Cop.
    cut (Coplanar B4 C4 B5 E1); Cop.
    apply par__coplanar, par_col4__par with B4 C4 E1 E2; Par; Col.
  - apply coplanar_pseudo_trans with B4 B5 C4; [intro; apply HNC; ColR|..]; Cop.
    elim (eq_dec_points B5 E2); intro HB5E2; subst; Cop.
    cut (Coplanar B4 C4 B5 E2); Cop.
    apply par__coplanar, par_col4__par with B4 C4 E1 E2; Par; Col.
  }
  assert (HCop1 : Coplanar A C3 B4 C4) by Cop.
  assert (HCop2 : Coplanar B4 C4 E1 E2) by Cop.
  assert (HNC1 : ~ collinear B4 C4 B5) by (intro; apply HNC; ColR).
  assert (HNC2 : ~ collinear A B4 C4) by (intro; apply HNC; ColR).
destruct (cop_npar__inter_exists A C3 E1 E2 HCop HNP) as [C5 [HCol5 HCol6]].
exists A, C5, A, B4, C4, A, B5, C5; do 4 (split; Cong).
assert (HAB5 : A <> B5) by (assert_diffs; auto).
assert (HB5C5 : B5 <> C5) by (intro; treat_equalities; apply HNC; ColR).
assert (HParS : parallelNonReflexive B4 C4 B5 C5).
  {
  apply par_not_col_strict with B5; Col.
  apply par_col4__par with B4 C4 E1 E2; Col; Par.
  }
assert (HOut1 : onRay A B4 B5)
  by (apply l6_7 with B3; [apply l6_6|]; assumption).
assert (HNP' : ~ parallel A C4 B4 C4)
  by (intro HF; apply HNC2; apply par_comm, par_id in HF; Col).
assert (HPrA : Proj A A A C4 B4 C4)
  by (split; [auto|split; [auto|split; [intro; apply HNP'; Par|
                                        split; [Col|right; reflexivity]]]]).
assert (HPrB4 : Proj B4 C4 A C4 B4 C4)
  by (apply par_col_project; [auto|intro; apply HNP'; Par|Par|Col]).
assert (HPrB5 : Proj B5 C5 A C4 B4 C4)
  by (apply par_col_project; [auto|intro; apply HNP'; Par|..];
      [apply par_strict_par in HParS; Par|ColR]).
assert (HAC5 : A <> C5)
  by (intro; subst C5; apply (par_strict_not_col_3 B4 C4 B5 A HParS); ColR).
assert (HOut2 : onRay A C4 C5).
  {
  destruct HOut1 as [_ [_ [HB|HB]]]; repeat split; auto.
  - left; apply (project_preserves_bet A C4 B4 C4 A B4 B5 A C4 C5); assumption.
  - right; apply (project_preserves_bet A C4 B4 C4 A B5 B4 A C5 C4); assumption.
  }
exists B5, C5; do 4 (split; Cong); Par.
Qed.

Lemma Fourth_EqF_uniqueness : forall A1 A2 B1 B2 C1 C2 X1 X2 Y1 Y2,
  EqF A1 A2 B1 B2 C1 C2 X1 X2 ->
  EqF A1 A2 B1 B2 C1 C2 Y1 Y2 ->
  congruent X1 X2 Y1 Y2.
Proof.
intros A1 A2 B1 B2 C1 C2 X1 X2 Y1 Y2 H1 H2.
apply EqF_sym in H1.
assert (HEQ : EqF C1 C2 Y1 Y2 C1 C2 X1 X2)
 by (apply EqF_sym; apply EqF_trans with A1 A2 B1 B2; auto).
unfold EqF in HEQ.
destruct HEQ as [A [B [C [a [b [c H]]]]]]; spliter.
assert (HC1 : congruent A B a b) by CongR.
unfold EqRT in H5.
destruct H5 as [B' [C' H5]].
cut (C = C'); [intro; spliter; treat_equalities; CongR|].
spliter.
assert (HC2 : congruent A B A B') by CongR.
assert (HBB' : B = B').
apply (l6_11_uniqueness A A B B); Cong.
apply out_trivial; assert_diffs; auto.
apply l6_6; auto.
treat_equalities.
cut (~ collinear A B C).
- intro HNC; apply (l6_21 A C B C); Col; assert_diffs; auto.
- apply perp_not_col, l8_14_2_1a with A; Perp.
Qed.

Lemma Pascal_Kupffer_s_version O A B C A' B' C' :
  perpendicular O A O A' -> onRay O A B -> onRay O B C -> onRay O A' B' ->
  onRay O B' C' ->
  parallel A B' B A' -> parallel B C' C B' -> parallel A C' C A'.
Proof.
intros HPerp1 HO1 HO2 HO3 HO4 HPar1 HPar2.
assert (HA'C : A' <> C).
  {
  intro H; treat_equalities; cut (collinear O A A'); [|ColR].
  apply perp_not_col2 in HPerp1; destruct HPerp1; Col.
  }
destruct (ex_perp_cop A' C B O HA'C) as [D [HPerp2 HCop1]].
assert (HD : O <> A  /\ O <> B  /\ O <> C /\
             O <> A' /\ O <> B' /\ O <> C')
  by (assert_diffs; repeat split; auto).
destruct HD as [HOA [HOB [HOC [HOA' [HOB' HOC']]]]].
assert (HNC : ~ collinear O A' C).
  {
  cut (perpendicular O A' O C);
  [intro H; apply perp_not_col2 in H; destruct H; Col|].
  apply perp_col4 with O A' O A; Col; Perp; ColR.
  }
assert (HCop2 : Coplanar O A' B D) by CopR.
assert (HNP : ~ parallel O A' B D).
  {
  intro HF.
  assert (HPerp3 : perpendicular O A' A' C)
    by (apply cop_par_perp__perp with B D; Cop; Par; Perp).
  cut (collinear C A' O); Col.
  apply cop_perp2__col with O A'; Cop; Perp.
  apply perp_col4 with O A O A'; Col; ColR.
  }
destruct (cop_npar__inter_exists O A' B D HCop2 HNP) as [D' [HCol1 HCol2]].
assert (HEP : A = C -> parallel A C' C A').
  {
  intro; treat_equalities.
  destruct (eq_dec_points A' C') as [|HA'C']; [treat_equalities; Par|exfalso].
  assert (HPar3 : parallel A' B B C') by (apply par_trans with A B'; Par).
  apply (not_strict_par _ _ _ _ B) in HPar3; Col; destruct HPar3 as [_ HCol3].
  cut (O = B); [intro; treat_equalities; assert_diffs; auto|].
  apply l6_21 with A' C' B O; Col; [intro; apply HNC; ColR|ColR].
  }
elim (eq_dec_points A C); [auto|clear HEP; intro HAC].
assert (HEP : B = C -> parallel A C' C A').
  {
  intro; treat_equalities.
  destruct (eq_dec_points B' C') as [|HB'C']; [treat_equalities; Par|exfalso].
  apply (not_strict_par _ _ _ _ B) in HPar2; Col; destruct HPar2 as [_ HCol3].
  cut (O = B); [intro; treat_equalities; assert_diffs; auto|].
  apply l6_21 with B' C' B O; Col; intro; apply HNC; ColR.
  }
elim (eq_dec_points B C); [auto|clear HEP; intro HBC].
assert (HBD' : B <> D')
  by (apply (perp_col2__neq O A A' B D'); [assumption|Col|ColR|assumption]).
assert (HPerp3 : perpendicular C D' B A').
  {
  apply (perp_axes__perp O A A' B C A' D'); Col; try ColR.
  apply perp_col4 with D B A' C; Col; Perp.
  }
assert (HCol3 : collinear O A C) by ColR.
assert (HPerp4 : perpendicular A D' C B').
  {
  apply (perp_axes__perp O A A' C A B' D'); Col; try ColR.
  apply perp_sym, cop_par_perp__perp with B A'; Par; Perp; CopR.
  }
assert (HEP : A = B -> parallel A C' C A').
  {
  intro H; treat_equalities; cut (A' = B'); [intro; treat_equalities; Par|].
  destruct (not_strict_par _ _ _ _ A HPar1) as [_ HCol5]; Col.
  apply l6_21 with O A' A B'; Col; [|assert_diffs; auto].
  intro H0; apply HNC; ColR.
  }
elim (eq_dec_points A B); [auto|clear HEP; intro HAB].
assert (HCol4 : collinear O A' C') by ColR.
assert (HPerp5 : perpendicular B D' A C').
  {
  apply (perp_axes__perp O A A' A B C' D'); Col; try ColR.
  apply perp_sym, cop_par_perp__perp with C B'; Par; Perp; CopR.
  }
apply l12_9 with B D'; Perp; [CopR..|apply perp_col4 with A' C B D; Col; Perp].
Qed.

Lemma out2_cong2_par O A B a b :
  ~ collinear O A B -> onRay O A a -> onRay O B b ->
  congruent O A O B -> congruent O a O b ->
  parallel A B a b.
Proof.
intros HNC HO1 HO2 HC1 HC2.
apply (l12_22_b A B a b O); auto; [apply out_one_side_1 with O; Col|].
assert (HRS : hypothesis_of_right_saccheri_quadrilaterals).
  {
  cut postulate_of_existence_of_a_right_saccheri_quadrilateral.
  - intros [C [D [E [F [HSac HPer]]]]]; apply (per_sac__rah C D E F); auto.
  - cut playfair_s_postulate; [|intro; apply parallel_uniqueness].
    apply stronger_postulates_bis; simpl; tauto.
  }
assert (HD : O <> A /\ A <> B /\ O <> B) by (assert_diffs; auto).
destruct HD as [HOA [HAB HOB]].
assert (HD : O <> a /\ a <> b /\ O <> b).
  {
  assert_diffs; split; [|split]; auto.
  intro H0; treat_equalities; apply HNC; ColR.
  }
destruct HD as [HOa [Hab HOb]].
destruct (ex_trisuma O A B) as [D [E [F HSumA1]]]; auto.
assert (HBet1 : betweenNonStrict D E F)
  by (apply (t22_14__bet HRS O A B); auto).
destruct HSumA1 as [G [H [I [HSumA1 HSumA2]]]].
destruct (ex_trisuma O a b) as [d [e [f HSumA3]]]; auto.
assert (HBet2 : betweenNonStrict d e f)
  by (apply (t22_14__bet HRS O a b); auto).
destruct HSumA3 as [g [h [i [HSumA3 HSumA4]]]].
assert (HSumA5 : sumAngles O A B O A B G H I).
  {
  apply (conga3_suma__suma O A B A B O G H I); [CongA..| |assert_diffs; CongA].
  destruct (l11_49 A O B B O A) as [_ HCongA]; Cong; CongA.
  destruct (HCongA HAB) as []; CongA.
  }
assert (HSumA6 : sumAngles O a b O a b G H I).
  {
  assert (HCongA1 : congruentAngles b O a B O A) by (apply out2__conga; auto).
  assert (HCongA2 : congruentAngles g h i G H I).
    {
    apply sams2_suma2__conga123 with B O A D E F; auto.
    - apply bet_suma__sams with d e f; auto.
       apply conga3_suma__suma with g h i b O a d e f; auto;
       assert_diffs; apply conga_refl; auto.
    - apply bet_suma__sams with D E F; auto.
    - apply conga3_suma__suma with g h i b O a d e f; auto.
      + assert_diffs; apply conga_refl; auto.
      + assert_diffs; apply conga_line; auto.
    }
  apply (conga3_suma__suma O a b a b O g h i); [CongA..| |assert_diffs; CongA].
  destruct (l11_49 a O b b O a) as [_ HCongA3]; Cong; CongA.
  destruct (HCongA3 Hab) as []; CongA.
  }
apply conga_comm, (sams2_suma2__conga O A B G H I); auto;
apply acute__sams, cong__acute; Cong.
Qed.

Theorem interchange_theorem A1 A2 B1 B2 P1 P2 Q1 Q2 :
  EqF A1 A2 B1 B2 P1 P2 Q1 Q2 ->
  EqF A1 A2 P1 P2 B1 B2 Q1 Q2.
Proof.
intros [A [B [C [a [b [c [HC1 [HC2 [HC3 [HC4 HE]]]]]]]]]].
assert (HD : A <> B /\ A <> C /\ a <> b /\ a <> c) by (apply EqRT_diffs; auto).
destruct HD as [HAB [HAC [Hab Hac]]].
destruct HE as [B' [C' [HC5 [HO1 [HC6 [HO2 [HPer1 HPar]]]]]]].
destruct (segment_construction_3 A C a b) as [D  [HO3 HC7]]; auto.
destruct (segment_construction_3 A B a c) as [D' [HO4 HC8]]; auto.
exists A, B, D, A, C, D'; do 4 (split; [CongR|]).
assert (HAD : A <> D) by (assert_diffs; auto).
assert (HAD' : A <> D') by (assert_diffs; auto).
destruct (segment_construction_3 A B A C ) as [E  [HO5 HC9 ]]; auto.
destruct (segment_construction_3 A D A D') as [E' [HO6 HC10]]; auto.
assert (HAE' : A <> E') by (assert_diffs; auto).
assert (C' = E'); [|treat_equalities].
  {
  apply (l6_11_uniqueness A A C' C); Cong; [apply l6_6; auto| |CongR].
  apply l6_7 with D; apply l6_6; auto.
  }
exists E, C'; do 4 (split; Cong).
split; [cut (perpendicular A B A D); Perp; apply perp_col4 with A B A C; Col;
        Perp|].
assert (HPer2 : perpendicular A B A C')
  by (apply perp_col4 with A B A C; Col; Perp; ColR).
assert (HO7 : onRay A B' E) by (apply l6_7 with B; [apply l6_6|]; auto).
assert (HO8 : onRay A C' C) by (apply l6_6; auto).
apply (Pascal_Kupffer_s_version A B B' E C' C D); auto.
apply (out2_cong2_par A); Cong; [|apply l6_6; auto|CongR].
assert (HPerp : perpendicular A B' A D)
  by (apply perp_col4 with A B A C; Col; Perp; assert_diffs; auto).
apply perp_not_col2 in HPerp; destruct HPerp; Col.
Qed.

Lemma Per2_CongA__EqF A1 B1 C1 A2 B2 C2 :
  A1 <> C1 -> A2 <> C2 -> rightAngle B1 A1 C1 -> rightAngle B2 A2 C2 ->
  congruentAngles A1 B1 C1 A2 B2 C2 ->
  EqF A1 B1 A1 C1 A2 B2 A2 C2.
Proof.
intros HA1C1 HA2C2 HPer1 HPer2 HCA.
assert (HD : A1 <> B1 /\ C1 <> B1 /\ A2 <> B2 /\ C2 <> B2)
  by (assert_diffs; auto).
destruct HD as [HA1B1 [HC1B1 [HA2B2 HC2B2]]].
destruct (segment_construction_3 A1 B1 A2 B2 HA1B1 HA2B2) as [B3 [HO1 HC1]].
destruct (segment_construction_3 A1 C1 A2 C2 HA1C1 HA2C2) as [C3 [HO2 HC2]].
assert (HA1B3 : A1 <> B3) by (assert_diffs; auto).
assert (HA1C3 : A1 <> C3) by (assert_diffs; auto).
assert (HPer3 : rightAngle B3 A1 C3).
  {
  apply l8_3 with B1; [|auto|apply out_col in HO1; Col].
  apply l8_2, l8_3 with C1; [apply l8_2; auto|auto|apply out_col in HO2; Col].
  }
assert (HC3 : congruent B3 C3 B2 C2)
  by (apply (l10_12 B3 A1 C3 B2 A2 C2); Cong).
assert (HB3C3 : B3 <> C3)
  by (intro; subst C3; apply HA1B3; symmetry; apply l8_8; auto).
assert (HCA2 : congruentAngles A1 B3 C3 A2 B2 C2)
  by (destruct (l11_51 A1 B3 C3 A2 B2 C2) as [_ [HCA2 _]]; Cong).
exists A1, B1, C1, A2, B2, C2; do 4 (split; [Cong|]).
exists B3, C3; do 4 (split; [Cong|]).
split; [apply perp_in_left_comm, per_perp_in; auto|].
apply l12_22_b with A1; [auto| |].
- apply out_one_side_1 with A1; [|Col|auto].
  intro H; apply (per_not_col B1 A1 C1); auto; Col.
- apply conga_comm, conga_trans with A2 B2 C2; [auto|apply conga_sym; auto].
Qed.

Lemma EqF_sum X1 Y1 Z1 X2 Y2 Z2 U1 V1 U2 V2 :
  betweenNonStrict X1 Y1 Z1 -> betweenNonStrict X2 Y2 Z2 ->
  EqF X1 Y1 U1 V1 X2 Y2 U2 V2 -> EqF Y1 Z1 U1 V1 Y2 Z2 U2 V2 ->
  EqF X1 Z1 U1 V1 X2 Z2 U2 V2.
Proof.
intros HB1 HB2 HE1 HE2.
destruct (EqF_diffs _ _ _ _ _ _ _ _ HE1) as [HX1Y1 [HU1V1 [HX2Y2 HU2V2]]].
destruct (EqF_diffs _ _ _ _ _ _ _ _ HE2) as [HY1Z1 [_ [HY2Z2 _]]].
apply interchange_theorem in HE1; apply interchange_theorem in HE2.
apply interchange_theorem.
destruct (ex_perp_cop X1 Y1 X1 X1 HX1Y1) as [E [HPerp _]].
assert (HX1E : X1 <> E) by (assert_diffs; auto).
destruct (segment_construction_3 X1 E X2 Y2 HX1E HX2Y2) as [A' [HO1 HC1]].
destruct (segment_construction_3 X1 Y1 U1 V1 HX1Y1 HU1V1) as [R [HO2 HC2]].
destruct (segment_construction_3 X1 E U2 V2 HX1E HU2V2) as [R' [HO3 HC3]].
destruct (vector_construction Y1 Z1 X1) as [B HV].
assert (HO4 : onRay X1 Y1 B).
  {
  destruct (same_dir_out X1 Y1 B) as [|[? ?]]; [|auto|subst; exfalso; auto].
  apply same_dir_trans with Y1 Z1; [apply bet_same_dir2; auto|].
  destruct HV as [HP|[? ?]]; [apply plg_opp_dir; auto|subst; exfalso; auto].
  }
assert (HC4 : congruent X1 B Y1 Z1) by (apply eqv_cong, eqv_sym; auto).
assert (HX1B : X1 <> B) by (assert_diffs; auto).
destruct (segment_construction_3 X1 E Y2 Z2 HX1E HY2Z2) as [B' [HO5 HC5]].
assert (HP0 : rightAngle Y1 X1 E) by (apply perp_per_1; auto).
assert (HPer : forall P Q, onRay X1 Y1 P -> onRay X1 E Q -> rightAngle P X1 Q)
  by (intros; apply (out2_per__per Y1 X1 E); assumption).
assert (HNCol : forall P Q, onRay X1 Y1 P -> onRay X1 E Q -> ~ collinear P X1 Q)
  by (intros; apply per_not_col; [assert_diffs; auto..|apply HPer; auto]).
assert (HOS : forall P Q, onRay X1 E P -> onRay X1 E Q -> sameSide X1 Y1 P Q).
  {
  intros P Q HP HQ; apply out_one_side_1 with X1; [|Col|].
  - intro H; apply (HNCol Y1 P); [apply out_trivial; auto|auto|Col].
  - apply l6_7 with E; [apply l6_6|]; auto.
  }
assert (HPar1 : parallel Y1 A' R R').
  {
  destruct (Per2_EqF__CongA X1 Y1 A' X1 R R') as [? _]; [|apply HPer; auto|..].
  - apply HPer; [apply out_trivial|]; auto.
  - apply EqF_cong with X1 Y1 X2 Y2 U1 V1 U2 V2; Cong.
  - apply l12_22_b with X1; [auto|apply HOS; auto|apply conga_comm; auto].
  }
assert (HO6 : onRay X1 B R) by (apply l6_7 with Y1; [apply l6_6|]; auto).
assert (HPar2 : parallel B B' R R').
  {
  destruct (Per2_EqF__CongA X1 B B' X1 R R') as [HCA _];
  [apply HPer; auto..|apply EqF_cong with Y1 Z1 Y2 Z2 U1 V1 U2 V2; Cong|].
  apply l12_22_b with X1; [auto| |apply conga_comm; auto].
  apply col_one_side with Y1; [Col|auto|apply HOS; auto].
  }
assert (HX1B' : X1 <> B') by (assert_diffs; auto).
destruct (segment_construction X1 A' X1 B') as [Z' [HB3 HC6']].
assert (HX1A' : X1 <> A') by (assert_diffs; auto).
assert (HV' : EqV X1 B' A' Z').
  {
  assert (HA'Z' : A' <> Z') by (intro; treat_equalities; auto).
  cut (Same_dir X1 B' A' Z'); [intros [[]|[D' [HO HV1]]]; [exfalso; auto|]|].
  - assert (D' = Z'); [|subst; auto].
   apply (l6_11_uniqueness A' X1 B' Z'); [|apply eqv_cong in HV1|..]; Cong; Out.
  - apply same_dir_trans with X1 A'; [|apply bet_same_dir2; auto].
    right; exists B'; split; [|apply eqv_refl].
    apply l6_7 with E; [apply l6_6|]; auto.
  }
assert (HC6 : congruent X1 Z' X2 Z2)
  by (apply l2_11 with A' Y2; [auto|auto|auto|CongR]).
assert (HO7 : onRay X1 E Z')
  by (apply l6_7 with A'; [auto|apply bet_out; auto]).
assert (HO8 : onRay X1 Y1 Z1) by (apply bet_out; auto).
assert (HBB' : B <> B') by (assert_diffs; auto).
assert (HZ1Z' : Z1 <> Z')
  by (intro; subst; apply (HNCol Z' Z'); [auto|auto|Col]).
destruct (vector_construction B' B Z') as [T HT].
assert (HV2 : EqV T Z1 A' Y1).
  {
  apply eqv_sum with B X1; [|apply eqv_sym, eqv_permut, eqv_sym; auto].
  apply eqv_trans with Z' B'; [|apply eqv_sym, eqv_comm, eqv_permut; auto].
  apply eqv_comm, eqv_permut, eqv_comm; auto.
  }
assert (HPar4 : parallel Z' T R R').
  {
  apply par_trans with B' B; [|apply par_left_comm; auto].
  apply par_symmetry, eqv_par; auto.
  }
assert (HA'Y1 : A' <> Y1) by (assert_diffs; auto).
assert (HPar5 : parallel T Z1 R R').
  {
  apply par_trans with A' Y1; [|apply par_left_comm; auto].
  apply par_symmetry, eqv_par; [auto|apply eqv_sym; auto].
  }
assert (HCol : collinear Z1 Z' T)
  by (destruct (parallel_uniqueness R R' Z' T T Z1 T) as [_ HC]; Par; Col).
assert (HPar3 : parallel Z1 Z' R R')
  by (apply par_left_comm, par_col_par_2 with T; [auto|Col|auto]).
assert (HCA : congruentAngles Z' Z1 X1 R' R X1).
  {
  apply l12_22_a; [apply l6_7 with Y1; [apply l6_6|]; auto| |auto].
  apply col_one_side with Y1; [Col|assert_diffs; auto|apply HOS; auto].
  }
apply EqF_cong with X1 Z1 X1 Z' X1 R X1 R'; [|Cong..].
apply Per2_CongA__EqF; try solve [assert_diffs; auto|apply HPer; auto].
apply conga_comm; auto.
Qed.

(** The foot P on A B of the perpendicular from the point I where the
    bisectors at A and B meet lies strictly between A and B. *)

Lemma halfa2__foot A B C I :
  ~ collinear A B C -> HalfA I B A C -> HalfA I A B C ->
  exists P, collinear A B P /\ perpendicular A B I P /\
            onRay A P B /\ onRay B P A /\
            rightAngle A P I /\ rightAngle B P I /\ P <> I.
Proof.
intros HNC HH1 HH2.
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HNC1 : ~ collinear A B I).
  {
  destruct (halfa_distincts I B A C HH1) as [_ [_ HAI]].
  destruct HH1 as [_ [_ HCA1]].
  intro H; apply HNC.
  assert (collinear C A I) by (apply col_conga_col with B A I; Col).
  ColR.
  }
destruct (l8_18_existence A B I HNC1) as [P [HC1 HP1]].
assert (HO1 : onRay A P B).
  {
  apply acute_col_perp__out with I;
  [apply acute_sym, halfa__acute with C|..]; auto.
  }
assert (HO2 : onRay B P A).
  {
  apply acute_col_perp__out with I;
  [apply acute_sym, halfa__acute with C|Col|Perp]; auto.
  }
assert (HPI : P <> I) by (intro; subst; apply HNC1; Col).
assert (HAP : A <> P) by (assert_diffs; auto).
assert (HBP : B <> P) by (assert_diffs; auto).
exists P; do 4 (split; [assumption|]).
split; [|split; [|assumption]].
- assert (perpendicular A P I P) by (apply perp_col with B; auto).
  apply perp_per_2; Perp.
- assert (perpendicular B P I P) by (apply perp_col with A; Perp; Col).
  apply perp_per_2; Perp.
Qed.

Lemma halfa2__EqF A B C b c I i :
  ~ collinear A B C -> onRay A B b -> onRay A C c ->
  congruentAngles A B C A b c ->
  HalfA I B A C -> HalfA I A B C -> HalfA i b A c -> HalfA i A b c ->
  exists P p, collinear A B P /\ perpendicular A B I P /\ collinear A b p /\
  perpendicular A b i p /\
              EqF A B P I A b p i.
Proof.
intros HNC HO1 HO2 HCA HH1 HH2 HH3 HH4.
assert (HD : A <> B /\ A <> b /\ A <> C /\ A <> c) by (assert_diffs; auto).
destruct HD as [HAB [HAb [HAC HAc]]].
assert (HNC' : ~ collinear A b c)
  by (intro; apply HNC; apply out_col in HO1; apply out_col in HO2; ColR).
destruct (halfa2__foot A B C I HNC HH1 HH2)
  as [P [HC1 [HP1 [HO3 [HO4 [HPer1 [HPer2 HPI]]]]]]].
destruct (halfa2__foot A b c i HNC' HH3 HH4)
  as [p [HC2 [HP2 [HO5 [HO6 [HPer3 [HPer4 Hpi]]]]]]].
exists P, p; do 4 (split; [auto|]).
assert (HAP : A <> P) by (assert_diffs; auto).
assert (HBP : B <> P) by (assert_diffs; auto).
assert (HAp : A <> p) by (assert_diffs; auto).
assert (Hbp : b <> p) by (assert_diffs; auto).
assert (HCA1 : congruentAngles P A I p A i).
  {
  apply l11_10 with B I b i; [|auto|apply out_trivial; assert_diffs; auto|auto|
                              apply out_trivial; assert_diffs; auto].
  apply conga_halfa__conga2 with C c;
  [auto|auto|apply out2__conga; apply l6_6; auto].
  }
assert (HCA2 : congruentAngles P B I p b i).
  {
  apply l11_10 with A I A i; [|auto|apply out_trivial; assert_diffs; auto|auto|
                              apply out_trivial; assert_diffs; auto].
  apply conga_halfa__conga2 with C c; auto.
  }
apply EqF_sum with P p.
- apply out2__bet; [auto|apply l6_6; auto].
- apply out2__bet; [auto|apply l6_6; auto].
- apply EqF_cong with P A P I p A p i; [|Cong..].
  apply Per2_CongA__EqF; auto.
- apply Per2_CongA__EqF; auto.
Qed.

Theorem fundamental_theorem_of_proportion A B C b c :
  ~ collinear A B C -> onRay A B b -> onRay A C c -> parallel B C b c ->
  EqF A B A b A C A c.
Proof.
intros HNC HO1 HO2 HPar.
assert (HD : A <> B /\ A <> b /\ A <> C /\ A <> c) by (assert_diffs; auto).
destruct HD as [HAB [HAb [HAC HAc]]].
assert (HNC' : ~ collinear A b c)
  by (intro; apply HNC; apply out_col in HO1; apply out_col in HO2; ColR).
assert (HCA1 : congruentAngles A B C A b c).
  {
  apply conga_comm, l12_22_a; [auto|apply out_one_side_1 with A; Col|auto].
  }
assert (HCA2 : congruentAngles A C B A c b).
  {
  apply conga_comm, l12_22_a; [auto|apply out_one_side_1 with A; Col|Par].
  }
destruct (incenter_exists_inangle A B C HNC)
  as [I [[_ [HI1 [HI2 HI3]]] [HIn1 [HIn2 HIn3]]]].
destruct (incenter_exists_inangle A b c HNC')
  as [i [[_ [Hi1 [Hi2 Hi3]]] [Hin1 [Hin2 Hin3]]]].
assert (HNB1 : ~ betweenNonStrict B A C) by (intro; apply HNC; Col).
assert (HNB2 : ~ betweenNonStrict b A c) by (intro; apply HNC'; Col).
assert (HH1 : HalfA I B A C) by (split; [auto|split; [auto|CongA]]).
assert (HH2 : HalfA I A B C)
  by (split; [intro; apply HNC; Col|split; [auto|CongA]]).
assert (HH3 : HalfA i b A c) by (split; [auto|split; [auto|CongA]]).
assert (HH4 : HalfA i A b c)
  by (split; [intro; apply HNC'; Col|split; [auto|CongA]]).
assert (HH5 : HalfA I C A B)
  by (split; [intro; Between|split; [apply l11_24; auto|CongA]]).
assert (HH6 : HalfA I A C B)
  by (split; [intro; apply HNC; Col|split; [auto|CongA]]).
assert (HH7 : HalfA i c A b)
  by (split; [intro; Between|split; [apply l11_24; auto|CongA]]).
assert (HH8 : HalfA i A c b)
  by (split; [intro; apply HNC'; Col|split; [auto|CongA]]).
destruct (halfa2__EqF A B C b c I i HNC HO1 HO2 HCA1 HH1 HH2 HH3 HH4)
  as [P [p [HC1 [HP1 [HC2 [HP2 HE1]]]]]].
assert (HNC'' : ~ collinear A C B) by Col.
destruct (halfa2__EqF A C B c b I i HNC'' HO2 HO1 HCA2 HH5 HH6 HH7 HH8)
  as [Q [q [HC3 [HP3 [HC4 [HP4 HE2]]]]]].
assert (HC5 : congruent I P I Q).
  {
  apply (bisector_perp_equality B A C I P Q); Col; Perp.
  apply inangle__coplanar in HIn2; Cop.
  }
assert (HC6 : congruent i p i q).
  {
  apply (bisector_perp_equality b A c i p q); Col; Perp.
  apply inangle__coplanar in Hin2; Cop.
  }
apply EqF_trans with P I p i; [apply interchange_theorem; auto|].
apply EqF_sym, interchange_theorem, EqF_cong with A C Q I A c q i; Cong.
Qed.

Lemma CongA2__EqF A1 A2 B1 B2 C1 C2 :
  ~ collinear A1 B1 C1 ->
  congruentAngles A1 B1 C1 A2 B2 C2 ->
  congruentAngles B1 A1 C1 B2 A2 C2 ->
  EqF A1 B1 A1 C1 A2 B2 A2 C2.
Proof.
intros HNC HCA1 HCA2.
assert (HD : A1 <> B1 /\ A1 <> C1 /\ B1 <> C1 /\
             A2 <> B2 /\ A2 <> C2 /\ B2 <> C2)
  by (assert_diffs; repeat (split; auto)).
destruct HD as [HA1B1 [HA1C1 [HB1C1 [HA2B2 [HA2C2 HB2C2]]]]].
destruct (segment_construction_3 A1 B1 A2 B2) as [B3 [HO1 HC1]]; auto.
destruct (segment_construction_3 A1 C1 A2 C2) as [C3 [HO2 HC2]]; auto.
assert (HE : EqF A2 B2 A2 C2 A1 B3 A1 C3).
  {
  destruct (perp_exists A1 A1 B1) as [C HPerp]; auto.
  assert (HA1C : A1 <> C) by (assert_diffs; auto).
  assert (HA1C3 : A1 <> C3) by (assert_diffs; auto).
  destruct (segment_construction_3 A1 C A2 C2) as [C4 [HO3 HC3]]; auto.
  assert (HA1C4 : A1 <> C4) by (assert_diffs; auto).
  destruct (segment_construction_3 A1 C4 A1 C3) as [C5 [HO4 HC4]]; auto.
  exists A1, B3, C4, A1, B3, C5; do 4 (split; [CongR|]).
  exists B3, C5. split; Cong; split; [apply out_trivial; assert_diffs; auto|].
  split; Cong; split; auto.
  assert (HPerp' : perpendicular A1 B3 A1 C4)
    by (apply perp_col4 with A1 B1 A1 C; Col; Perp; assert_diffs; auto).
  assert (HPer : rightAngle B3 A1 C4) by Perp.
  assert (HB3C4 : B3 <> C4) by (assert_diffs; apply per_distinct in HPer; auto).
  cut (C4 = C5); [intro; subst; split; Perp; apply par_reflexivity; auto|].
  apply (l6_11_uniqueness A1 A2 C2 C4); [|CongR|apply l6_6; auto|CongR].
  apply out_trivial; auto.
  }
apply EqF_trans with A1 B3 A1 C3; [|apply EqF_sym; auto].
apply interchange_theorem, fundamental_theorem_of_proportion; auto.
apply l12_22_b with A1; auto; [apply out_one_side_1 with A1; Col|].
apply conga_trans with A2 B2 C2; CongA.
assert (HCA4 : congruentAngles B2 A2 C2 B3 A1 C3).
  {
  apply conga_trans with B1 A1 C1; CongA.
  apply out2__conga; apply l6_6; auto.
  }
destruct (l11_49 B2 A2 C2 B3 A1 C3) as [_ HCA5]; Cong.
destruct (HCA5 HB2C2) as [HCA6 _]; CongA.
Qed.

Lemma Per2_EqF_hypo_leg__CongA A B C a b c :
  ~ collinear A B C -> ~ collinear a b c ->
  rightAngle A B C -> rightAngle a b c ->
  EqF A B a b A C a c ->
  congruentAngles B A C b a c.
Proof.
intros HNC1 HNC2 HPer1 HPer2 HE; assert (HD := HE); apply EqF_diffs in HD.
destruct HD as [HAB [Hab [HAC Hac]]].
destruct (segment_construction_3 A B a b) as [B' [HO1 HC1]]; auto.
destruct (l10_15 A B B' C) as [C'' [HPerp HOS]]; Col.
assert (HBC : B <> C) by (assert_diffs; auto).
assert (HB'C'' : B' <> C'') by (assert_diffs; auto).
assert (Hbc : b <> c) by (assert_diffs; auto).
destruct (segment_construction_3 B' C'' b c) as [C' [HO2 HC2]]; auto.
assert (HOS' : sameSide A B C C').
  {
  apply one_side_transitivity with C''; [Side|].
  apply out_one_side_1 with B'; Col.
  apply one_side_not_col124 with C; Side.
  }
assert (HPerp' : perpendicular A B B' C').
  {
  apply perp_col4 with A B B' C''; Col; Perp.
  intro H; treat_equalities; apply one_side_not_col124 in HOS'; apply HOS'; Col.
  }
clear C'' HPerp HOS HB'C'' HO2; rename HOS' into HOS; rename HPerp' into HPerp.
assert (HCongA1 : congruentAngles A B' C' a b c).
  {
  apply l11_16; Perp; [|assert_diffs; auto..].
  cut (perpendicular A B' B' C'); Perp.
  apply perp_col4 with A B B' C'; Col; assert_diffs; auto.
  }
assert (HNC2' : ~ collinear A B' C')
  by (apply ncol_conga_ncol with a b c; CongA).
assert (HPer2' : rightAngle A B' C') by (apply l11_17 with a b c; CongA).
assert (HCongA2 : congruentAngles B' A C' b a c).
  {
  apply l11_49 in HCongA1; Cong.
  destruct HCongA1 as [_ HCongA1].
  destruct HCongA1; [assert_diffs; auto|CongA].
  }
assert (HE' : EqF A B A B' A C A C').
  {
  apply interchange_theorem, EqF_trans with a b a c;
  [apply interchange_theorem; auto|apply EqF_sym].
  apply CongA2__EqF; [|CongA..].
  apply one_side_not_col124 in HOS; intro; apply HOS; ColR.
  }
apply conga_trans with B' A C'; [|CongA].
clear a b c HNC2 HPer2 HE Hab Hac HC1 Hbc HC2 HCongA1 HCongA2.
rename HNC2' into HNC2; rename HPer2' into HPer2; rename HE' into HE.
apply out2__conga; apply l6_6; [auto|].
assert (IPP : inverse_projection_postulate).
  {
  cut tarski_s_parallel_postulate; [|intro; apply euclid].
  apply equivalent_postulates_without_decidability_of_intersection_of_lines_bis;
  simpl; tauto.
  }
assert (HAcute : acute B A C) by (apply l11_43_aux; Perp).
assert (HB'C' : B' <> C') by (assert_diffs; auto).
assert (HCop : Coplanar B A C C') by Cop.
destruct (IPP B A C B' C' HAcute HO1 HB'C' HPer2 HCop) as [P [HO2 HCol]].
cut (C' = P); [intro; treat_equalities; auto|].
assert (HC1 : congruent A C' A P).
  {
  apply (Fourth_EqF_uniqueness A B A B' A C); [auto|].
  apply fundamental_theorem_of_proportion; Col.
  apply l12_9 with A B; Cop; Perp.
  apply perp_col4 with B' C' A B; Col; Perp.
  intro H; treat_equalities; apply HNC1; ColR.
  }
assert (HC2 : congruent B' C' B' P).
  {
  destruct (cong2_per2__cong_conga2 C' B' A P B' A); Cong; Perp.
  - assert_diffs; auto.
  - cut (perpendicular A B' B' P); Perp.
    apply perp_col4 with A B B' C'; Col; Perp; [assert_diffs; auto|].
    intro H; treat_equalities; apply HNC1; ColR.
  }
assert (HB'P : B' <> P) by (assert_diffs; auto).
apply (l6_11_uniqueness B' B' P P); Cong; [|apply out_trivial; auto].
split; [|split]; [auto..|].
destruct HCol as [|[|HBet]]; Between.
exfalso; apply (l9_9_bis _ _ _ _ HOS).
apply l9_8_2 with P.
- split; [intro; apply HNC1; ColR|].
  split; [intro; apply HNC1; ColR|].
  exists B'; split; [Col|Between].
- apply out_one_side_1 with A; [|Col|apply l6_6; auto].
  intro H; apply HNC1; ColR.
Qed.

Lemma Bernays_s_first A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 :
  EqF A1 A2 B1 B2 A3 A4 B3 B4 ->
  EqF B1 B2 C1 C2 B3 B4 C3 C4 ->
  EqF A1 A2 C1 C2 A3 A4 C3 C4.
Proof.
intros HEQ1 HEQ2; apply interchange_theorem.
apply EqF_trans with B1 B2 B3 B4; apply interchange_theorem; auto.
Qed.

Lemma Bernays_s_second A1 A2 A3 A4 B1 B2 B3 B4 C1 C2 C3 C4 :
  EqF A1 A2 B1 B2 B3 B4 A3 A4 ->
  EqF B1 B2 C1 C2 C3 C4 B3 B4 ->
  EqF A1 A2 C1 C2 C3 C4 A3 A4.
Proof.
intros HEQ1 HEQ2.
assert (HA1A2 : A1 <> A2) by (apply EqF_diffs in HEQ1; spliter; auto).
assert (HB1B2 : B1 <> B2) by (apply EqF_diffs in HEQ1; spliter; auto).
assert (HC3C4 : C3 <> C4) by (apply EqF_diffs in HEQ2; spliter; auto).
destruct (Fourth_EqF_exists A1 A2 B1 B2 C3 C4) as [U1 [U2 HEQ3]]; auto.
assert (HEQ4 : EqF C3 C4 U1 U2 A1 A2 B1 B2) by (apply EqF_sym; auto).
assert (HEQ5 : EqF C3 C4 U1 U2 B3 B4 A3 A4)
  by (apply EqF_trans with A1 A2 B1 B2; auto).
assert (HEQ6 : EqF C3 C4 B3 B4 U1 U2 A3 A4)
  by (apply interchange_theorem; auto).
assert (HEQ7 : EqF U1 U2 A3 A4 B1 B2 C1 C2)
  by (apply EqF_sym; apply EqF_trans with C3 C4 B3 B4; auto).
assert (HEQ8 : EqF C3 C4 U1 U2 A1 A2 B1 B2)
  by (apply EqF_trans with B3 B4 A3 A4; auto; apply EqF_sym; auto).
apply EqF_sym; apply Bernays_s_first with U1 U2 B1 B2; auto.
Qed.

(** Possibly flat rectangles, used for the circumscribed rectangles of
    possibly flat triangles. *)
Definition rectangleNonStrict A B C D :=
  parallelogram A B C D /\ congruent A C B D.
Lemma rect__rectNS A B C D : rectangle A B C D -> rectangleNonStrict A B C D.
Proof. apply rectangle_plg_cong. Qed.

#[local] Hint Resolve rect__rectNS : core.
Lemma rectNS__rect A B C D :
  rectangleNonStrict A B C D -> A <> B -> B <> C -> rectangle A B C D.
Proof. intros [HP HC] HAB HBC; apply plg_cong_rectangle; assumption. Qed.

Lemma rectNS_plg A B C D : rectangleNonStrict A B C D -> parallelogram A B C D.
Proof. intros [HP _]; exact HP. Qed.

Lemma rectNS_triv A B : A <> B -> rectangleNonStrict A A B B.
Proof.
intro HAB; split; [|Cong].
destruct (midpoint_existence A B) as [M HM].
apply mid_plg with M; auto.
Qed.

Lemma rectNS_permut A B C D :
  rectangleNonStrict A B C D -> rectangleNonStrict B C D A.
Proof. intros [HP HC]; split; [apply plg_permut|Cong]; assumption. Qed.

Lemma rectNS_comm2 A B C D :
  rectangleNonStrict A B C D -> rectangleNonStrict B A D C.
Proof. intros [HP HC]; split; [apply plg_comm2|Cong]; assumption. Qed.

Lemma rectNS_perm A B C D :
  rectangleNonStrict A B C D ->
  rectangleNonStrict A B C D /\ rectangleNonStrict B C D A /\
  rectangleNonStrict C D A B /\ rectangleNonStrict D A B C /\
  rectangleNonStrict A D C B /\ rectangleNonStrict D C B A /\
  rectangleNonStrict C B A D /\ rectangleNonStrict B A D C.
Proof.
intro HR.
split; [assumption|].
split; [apply rectNS_permut; assumption|].
split; [apply rectNS_permut, rectNS_permut; assumption|].
split; [apply rectNS_permut, rectNS_permut, rectNS_permut; assumption|].
split;
  [apply rectNS_comm2, rectNS_permut, rectNS_permut, rectNS_permut;
   assumption|].
split; [apply rectNS_comm2, rectNS_permut, rectNS_permut; assumption|].
split; [apply rectNS_comm2, rectNS_permut; assumption|].
apply rectNS_comm2; assumption.
Qed.

(** Closes a goal rectangleNonStrict A B C D from a hypothesis stating that
    a permutation of A B C D is a rectangle or a non strict rectangle. *)
Ltac RectNS :=
  solve [assumption
        |match goal with
         | H : rectangleNonStrict ?A ?B ?C ?D |- rectangleNonStrict _ _ _ _ =>
             let HP := fresh in
             pose proof (rectNS_perm A B C D H) as HP;
             decompose [and] HP; assumption
         | H : rectangle _ _ _ _ |- rectangleNonStrict _ _ _ _ =>
             apply rect__rectNS; Rect
         end].

Lemma degenerated_rectNS_eq A B C : rectangleNonStrict A B B C -> A = C.
Proof.
intros [HP _]; apply plg_mid in HP.
destruct HP as [M [HMid1 HMid2]]; treat_equalities; auto.
Qed.

Lemma plgf_rectNS_id A B C D :
  parallelogramFlat A B C D -> rectangleNonStrict A B C D ->
  A = D /\ B = C \/ A = B /\ D = C.
Proof.
intros [[_ [M [HM1 HM2]]] HCol] [_ HC].
destruct (midpoint_cong_uniqueness A C B D M) as [[]|[]];
[Col|split; assumption|assumption|..];
  [right|left]; split; auto.
Qed.

Lemma rectNS_per1 A B C D : rectangleNonStrict A B C D -> rightAngle B A D.
Proof.
intro HR.
destruct (eq_dec_points A B); [subst; apply l8_2, l8_5|].
destruct (eq_dec_points B C).
- subst C; assert (A = D) by (apply degenerated_rectNS_eq with B; assumption).
  subst; apply l8_5.
- apply rect_per1 with C, rectNS__rect; assumption.
Qed.

Lemma rectNS_per2 A B C D : rectangleNonStrict A B C D -> rightAngle A B C.
Proof. intro HR; apply rectNS_per1 with D, rectNS_comm2, HR. Qed.

Lemma rectNS_per3 A B C D : rectangleNonStrict A B C D -> rightAngle B C D.
Proof. intro HR; apply rectNS_per1 with A, rectNS_comm2, rectNS_permut, HR. Qed.

Lemma rectNS_per4 A B C D : rectangleNonStrict A B C D -> rightAngle A D C.
Proof. intro HR; apply rectNS_per2 with B, rectNS_permut, rectNS_comm2, HR. Qed.

Lemma rectNS_per A B C D : rectangleNonStrict A B C D ->
  rightAngle B A D /\ rightAngle A B C /\ rightAngle B C D /\ rightAngle A D C.
Proof.
intro HR; repeat split;
  [apply rectNS_per1 with C|apply rectNS_per2 with D|
   apply rectNS_per3 with A|apply rectNS_per4 with B];
  assumption.
Qed.

Lemma rectNS_cong A B C D :
  rectangleNonStrict A B C D -> congruent A B C D /\ congruent A D B C.
Proof. intro HR; apply plg_cong, rectNS_plg, HR. Qed.

Lemma ncol_rectNS__rect A B C D :
  ~ collinear A B C -> rectangleNonStrict A B C D -> rectangle A B C D.
Proof. intros HNC HR; apply rectNS__rect; [assumption|intro; subst; Col..]. Qed.

Definition EqR C D P Q c d p q :=
  rectangle C D P Q /\ rectangle c d p q /\
  exists A B E F G H K L M,
    rectangle A B M L /\ congruent C D A B /\ congruent D P B M /\
    rectangle B E F G /\ congruent c d B E /\ congruent d p E F /\
    betweenNonStrict H A L /\ betweenNonStrict H G F /\
      betweenNonStrict F E K /\ betweenNonStrict K M L /\
    betweenNonStrict A B E /\ betweenNonStrict G B M /\ betweenNonStrict H B K.
Lemma EqR_diffs A B C D a b c d :
  EqR A B C D a b c d ->
  A <> B /\ B <> C /\ a <> b /\ b <> c.
Proof.
intros [HR [Hr _]].
destruct (rectangle_diffs _ _ _ _ HR) as [HAB [_ [_ [HBC _]]]].
destruct (rectangle_diffs _ _ _ _ Hr) as [Hab [_ [_ [Hbc _]]]]; auto.
Qed.

Lemma placed_rects__corner_rect G H I J K L M O :
  rectangle G H I J -> rectangle H K L M -> betweenNonStrict L K O ->
  betweenNonStrict O I J -> betweenNonStrict G H K -> betweenNonStrict M H I ->
  rectangle I H K O.
Proof.
intros HR5 HR6 HB7 HB8 HB9 HB10.
cut (H <> O /\ I <> O /\ K <> O /\ rectangle I H K O);
[intro HOLD; spliter; assumption|].
destruct (rect_distincts G H I J HR5) as [HGH [HHI _]].
destruct (rect_distincts H K L M HR6) as [HHK [HKL _]].
assert (HHO : H <> O).
  {
  intro H0; treat_equalities.
  assert (HPlg := Rectangle_Parallelogram G H I J HR5).
  apply ncol123_plg__plgs in HPlg.
  - apply plgs__pars, (par_not_col _ _ _ _ H) in HPlg; Col.
  - apply per_not_col; [assert_diffs; auto..|].
    apply rect_per2 with J; auto.
  }
assert (HIO : I <> O).
  {
  intro H0; treat_equalities.
  assert (HPlg := Rectangle_Parallelogram H K L M HR6).
  apply ncol123_plg__plgs in HPlg.
  - apply plgs_pars_2, (par_not_col _ _ _ _ I) in HPlg; Col.
    apply HPlg; Col.
  - apply per_not_col; [assert_diffs; auto..|].
    apply rect_per2 with M; auto.
  }
assert (HIJ : I <> J).
  {
  intro H0; treat_equalities; apply rect_permut in HR5.
  apply degenerated_rect_eq in HR5; treat_equalities; auto.
  }
assert (HKO : K <> O).
  {
  intro H0; treat_equalities.
  assert (HPlg := Rectangle_Parallelogram G H I J HR5).
  apply ncol123_plg__plgs in HPlg.
  - apply plgs__pars, (par_not_col _ _ _ _ K) in HPlg; Col.
  - apply per_not_col; [assert_diffs; auto..|].
    apply rect_per2 with J; auto.
  }
split; [|split; [|split]]; auto.
apply rect_permut, cop_perp3__rect.
- cut (parallel O I K H); [Cop|].
  apply par_col4__par with I J G H; Col.
  apply rect_par in HR5; spliter; Par.
- apply perp_col4 with J I I H; Col.
  cut (rightAngle J I H); [apply per_perp; assert_diffs; auto|].
  apply rect_per3 with G; apply rect_comm2; Rect.
- apply perp_col4 with I H H G; Col.
  cut (rightAngle I H G); [apply per_perp; assert_diffs; auto|].
  apply rect_per4 with J; Rect.
- apply perp_col4 with H K K L; Col.
  cut (rightAngle H K L); [apply per_perp; assert_diffs; auto|].
  apply rect_per3 with M; Rect.
Qed.

Lemma placed_rects_diag__conga G H I J K L M N O :
  rectangle G H I J -> rectangle H K L M -> betweenNonStrict N G J ->
  betweenNonStrict N M L -> betweenNonStrict L K O -> betweenNonStrict O I J ->
  betweenNonStrict G H K -> betweenNonStrict M H I -> betweenNonStrict N H O ->
  congruentAngles G N H I H O.
Proof.
intros HR5 HR6 HB5 HB6 HB7 HB8 HB9 HB10 HB11.
destruct (rect_distincts G H I J HR5) as [HGH [HHI _]].
destruct (rect_distincts H K L M HR6) as [HHK [HKL _]].
assert (HR13' : rectangle I H K O)
  by (apply (placed_rects__corner_rect G H I J K L M O); auto).
destruct (rectangle_diffs I H K O HR13') as [_ [_ [HIO [_ [HHO _]]]]].
assert (HIJ : I <> J).
  {
  intro H0; treat_equalities; apply rect_permut in HR5.
  apply degenerated_rect_eq in HR5; treat_equalities; auto.
  }
assert (HGN : G <> N).
  {
  intro H0; treat_equalities.
  assert (HPlg := Rectangle_Parallelogram H K L M HR6).
  apply ncol123_plg__plgs in HPlg.
  - apply plgs__pars, (par_not_col _ _ _ _ G) in HPlg; Col.
    apply HPlg; Col.
  - apply per_not_col; [assert_diffs; auto..|].
    apply rect_per2 with M; auto.
  }
assert (HHN : H <> N).
  {
  intro H0; treat_equalities.
  assert (HPlg := Rectangle_Parallelogram G H I J HR5).
  apply ncol123_plg__plgs in HPlg.
  - apply plgs_pars_2, (par_not_col _ _ _ _ H) in HPlg; Col.
  - apply per_not_col; [assert_diffs; auto..|].
    apply rect_per2 with J; auto.
  }
assert (HGJ : G <> J).
  {
  intro H0; treat_equalities; do 2 apply rect_permut in HR5.
  apply degenerated_rect_eq in HR5; treat_equalities; auto.
  }
assert (HNC : ~ collinear G J I)
  by (apply per_not_col; auto; apply rect_per4 with H; auto).
apply conga_trans with G N O.
- apply out2__conga; [apply out_trivial; auto|].
  split; [|split]; Between; assert_diffs; auto.
- apply l12_22_a; [split; [|split]; Between; assert_diffs; auto|..].
  + apply one_side_transitivity with J.
    * apply out_one_side_1 with N; try solve [Col|intro; apply HNC; ColR].
      split; [|split]; Between; assert_diffs; auto.
    * apply out_one_side_1 with O; try solve [Col|intro; apply HNC; ColR].
      split; [|split]; Between; assert_diffs; auto.
  + apply rect_par in HR5;
    [spliter|assert_diffs; auto..].
    apply par_col4__par with G J H I; Col; Par; assert_diffs; auto.
Qed.

Lemma B5_2_1_1 A B C D a b c d :
  rectangle A B C D -> rectangle a b c d ->
  EqR A B C D a b c d -> EqF A B a b b c B C.
Proof.
intros RABCD Rabcd HR.
assert (HD : A <> B /\ a <> b /\ B <> C /\ b <> c)
  by (apply EqR_diffs in HR; spliter; auto).
destruct HD as [HNbc [HNBC [HNab HNAB]]].
destruct HR as [_ [_ HR]].
destruct HR as [I [J [E [F [G [H [K [L [M HR]]]]]]]]].
destruct HR as [HR1 [HC1 [HC2 [HR2 [HC3 [HC4 HR]]]]]].
destruct HR as [HB1 [HB2 [HB3 [HB4 [HB5 [HB6 HB7]]]]]].
assert (HD : I <> J /\ J <> M /\ J <> E /\ E <> F)
  by (assert_diffs; repeat split; auto).
destruct HD as [HIJ [HJM [HJE HEF]]].
assert (HR3 : rectangle M J E K)
  by (apply (placed_rects__corner_rect I J M L E F G K); auto).
destruct (rectangle_diffs _ _ _ _ HR3) as [_ [_ [HMK _]]].
assert (HJG : J <> G).
  {
  intro H0; treat_equalities.
  apply rect_comm2, degenerated_rect_eq in HR2; auto.
  }
assert (HIL : I <> L).
  {
  intro H0; treat_equalities.
  apply rect_permut, rect_permut, degenerated_rect_eq in HR1; auto.
  }
assert (HR4 : rectangle G J I H)
  by (apply (placed_rects__corner_rect E J G F I L M H);
      try solve [Between|Rect]).
destruct (rectangle_diffs _ _ _ _ HR4) as [_ [_ [HGH [_ [_ HIH]]]]].
assert (HCA1 : congruentAngles I H J M J K)
  by (apply (placed_rects_diag__conga I J M L E F G H K); auto).
assert (HEQF : EqF M J M K I H I J).
  {
  apply CongA2__EqF; [|CongA|].
  - cut (~ collinear J M K); [Col|].
    apply per_not_col; [intro; subst; auto..|apply rect_per1 with E; auto].
  - apply l11_16; try solve [intro; subst; auto].
    + apply rect_per1 with E; auto.
    + apply l8_2, rect_per3 with G; auto.
  }
apply EqF_abcd_badc, interchange_theorem in HEQF.
destruct HEQF as [N [O [P [n [o [p [HC5 [HC6 [HC7 [HC8 HE]]]]]]]]]].
assert (HC9 : congruent I H b c).
  {
  apply rect_cong in HR2.
  apply rect_cong in HR4; spliter; CongR.
  }
assert (HC10 : congruent M K a b)
  by (apply rect_cong in HR3; spliter; CongR).
apply EqF_abcd_badc.
exists N, O, P, n, o, p; do 4 (split; [CongR|]); assumption.
Qed.

Lemma B5_2_1_2 A B C D a b c d :
  rectangle A B C D -> rectangle a b c d ->
  EqF A B a b b c B C -> EqR A B C D a b c d.
Proof.
intros RABCD Rabcd HE.
destruct (rectangle_diffs A B C D RABCD) as [HAB [_ [HAD [HBC [_ HCD]]]]].
destruct (rectangle_diffs a b c d Rabcd) as [Hab [_ [_ [Hbc _]]]].
(** Place copies of the two rectangles as BEFG and ABCD (Beeson, Fig. 6). *)
destruct (segment_construction A B a b) as [E [HABE HC1]].
destruct (segment_construction C B b c) as [G [HGBC HC2]].
destruct (segment_construction D C a b) as [K [HKML HC3]].
destruct (segment_construction D A b c) as [H [HHAL HC4]].
destruct (segment_construction K E b c) as [F [HKEF HC5]].
do 2 (split; auto); exists A, B, E, F, G, H, K, D, C.
assert (HBE : B <> E) by (assert_diffs; auto).
assert (HBG : B <> G) by (assert_diffs; auto).
assert (HCK : C <> K) by (assert_diffs; auto).
assert (HPer1 : rightAngle C B E)
  by (apply per_col with A; [auto|apply l8_2, rect_per2 with D; auto|Col]).
assert (HPer2 : rightAngle B C K)
  by (apply per_col with D; [auto|apply rect_per3 with A; auto|Col]).
destruct (rect_par A B C D RABCD) as [HPar2 HPar1].
assert (HPar3 : parallel B E C K) by (apply par_col4__par with A B C D; Col).
assert (HEK : E <> K)
  by (intro; treat_equalities; apply per_not_col in HPer1; Col).
assert (HC6 : congruent B E K C)
  by (apply cong_inner_transitivity with a b; Cong).
assert (HR1 : rectangle B E K C).
  {
  apply rect_comm2, rect_permut, (rect_extend__rect E A D K B C); Between; Cong.
  Rect.
  }
assert (HR2 : rectangle B E F G).
  {
  apply rect_comm2, rect_permut, rect_permut, (rect_extend__rect F K C G E B);
  Between; [CongR|assert_diffs; auto|Rect].
  }
do 6 (split; Cong).
assert (HPer3 : rightAngle H A B)
  by (apply l8_2, per_col with D; [auto|apply rect_per1 with C; auto|Col]).
assert (HPer4 : rightAngle G B A)
  by (apply l8_2, per_col with C; [auto|apply rect_per2 with D; auto|Col]).
assert (HR3 : rectangle A B G H).
  {
  apply rect_comm2, rect_permut, rect_permut, (rect_extend__rect G C D H B A);
  Between; [CongR|Rect].
  }
assert (HHGF : betweenNonStrict H G F).
  {
  apply (Bet_Rect2__Bet H A B G E F); [assumption| |];
  Rect.
  }
repeat (split; Between).
destruct (rectangle_diffs A B G H HR3) as [_ [_ [_ [_ [_ HGH]]]]].
assert (HNC1 : ~ collinear B G H)
  by (apply per_not_col; [auto|auto|apply rect_per3 with A; assumption]).
(** K lies on the opposite side of GM (here BC) from H: H is on the opposite
    side from F since B(H,G,F), and F is on the same side as K. *)
assert (HTS : oppositeSides B C H K).
  {
  assert (HPF : parallel B C F K).
    {
    apply par_col4__par with C B E K; Col; [intro; treat_equalities; auto|].
    apply rect_par in HR1; spliter; Par.
    }
  assert (HOS : sameSide B C F K).
    {
    apply l12_6, par_not_col_strict with E; Col.
    apply per_not_col in HPer1; Col.
    }
  apply l9_2, l9_8_2 with F; [|exact HOS].
  assert (HNCF := one_side_not_col123 B C F K HOS).
  split; [intro; apply HNCF; Col|].
  split; [intro; apply HNC1; ColR|exists G; split; [Col|Between]].
  }
(** By the interchange theorem, KM : AB = BM : AH, so HAB and BMK have their
    corresponding angles equal (Corollary 4.8). *)
apply interchange_theorem in HE.
destruct HE as [N [O [P [n [o [p [HC7 [HC8 [HC9 [HC10 HE]]]]]]]]]].
assert (HE' : EqF A B A H C K C B)
  by (exists N, O, P, n, o, p; do 4 (split; [CongR|]); auto).
assert (HCongA : congruentAngles A H B C B K)
  by (destruct (Per2_EqF__CongA A B H C K B); CongA; Perp).
(** Since GM is parallel to HL, the extension of HB through B makes an angle
    with BM equal to KBM, so B is between H and K (Euclid I.7). *)
assert (HOS : sameSide H B A C).
  {
  assert (HNC2 : ~ collinear A B G)
    by (apply per_not_col; [exact HAB|auto|apply l8_2, HPer4]).
  apply l9_8_1 with G.
  - apply invert_two_sides.
    assert (HP := Rectangle_Parallelogram A B G H HR3).
    apply plg_par in HP; [destruct HP as [HP1 HP2]|assumption..].
    destruct (l12_19 A B G H) as [_ [_ [HTS' _]]];
    [assumption|Par|Par|assumption].
  - split; [intro; apply HNC1; ColR|].
    split; [intro; apply HNC1; Col|exists B; split; [Col|Between]].
  }
apply (CongA_OS_ParTS__Bet H B K A C); [assumption..| |Side].
apply par_col4__par with A D B C; Col; assert_diffs; auto.
Qed.

Lemma B5_2_1 A B C D a b c d :
  rectangle A B C D -> rectangle a b c d ->
  EqR A B C D a b c d <-> EqF A B a b b c B C.
Proof. intros H H0; split; [apply B5_2_1_1|apply B5_2_1_2]; auto. Qed.

Lemma B5_2_2 A B C D a b c d :
  rectangle A B C D -> rectangle a b c d ->
  EqR A B C D a b c d <-> EqF A B b c a b B C.
Proof.
intros HR1 HR2; rewrite B5_2_1; auto.
split; intro HEQ; apply interchange_theorem; auto.
Qed.

Lemma EqRT_BAC_BAC A B C : A <> B -> B <> C -> rightAngle A B C ->
  EqRT B A C B A C.
Proof.
intros HNAB HNBC HP.
unfold EqRT.
exists A, C.
split; Cong.
split. apply out_trivial; auto.
split; Cong.
split. apply out_trivial; auto.
split; Perp.
apply par_reflexivity.
intro H; treat_equalities; apply l8_8 in HP; auto.
Qed.

Lemma EqR_sym A B C D E F G H : EqR A B C D E F G H -> EqR E F G H A B C D.
Proof.
intro H1.
assert (HR1 : rectangle A B C D)
  by (destruct H1 as [H1 [H2 H3]]; auto).
assert (HR2 : rectangle E F G H)
  by (destruct H1 as [H1 [H2 H3]]; auto).
apply B5_2_1; auto.
apply B5_2_1 in H1; auto.
apply EqF_abcd_badc; auto.
Qed.

Lemma EqR_refl A B C D :
  rectangle A B C D ->
  EqR A B C D A B C D.
Proof.
intros HR.
destruct (rect_distincts A B C D HR) as [HNAB [HNBC _]].
apply B5_2_1; auto.
apply interchange_theorem.
unfold EqF.
exists B, A, C, B, A, C.
do 4 (split; Cong).
apply EqRT_BAC_BAC; auto.
apply rect_per2 in HR; auto.
Qed.

Lemma EqR_trans A B C D E F G H I J K L :
  EqR A B C D E F G H ->
  EqR E F G H I J K L ->
  EqR A B C D I J K L.
Proof.
intros HEQR1 HEQR2.
assert (HR1 : rectangle A B C D) by (destruct HEQR1 as [H1 [H2 [H3 H4]]]; auto).
assert (HR2 : rectangle E F G H) by (destruct HEQR2 as [H1 [H2 [H3 H4]]]; auto).
assert (HR3 : rectangle I J K L)
  by (destruct HEQR2 as [H1 [H2 H3]]; auto).
apply B5_2_1; auto.
apply B5_2_1 in HEQR1; auto.
apply B5_2_1 in HEQR2; auto.
apply Bernays_s_second with E F F G; auto.
Qed.

Lemma EqR_abcd_bcda A B C D :
  rectangle A B C D ->
  EqR A B C D B C D A.
Proof.
(* This simplifies the paper's proof of Lemma 5.4, which places the rectangles
   as in Fig. 9 and shows that B is the common midpoint of the diagonals.
   By Lemma 5.2 (B5_2_1), it is enough to show AB : BC = CD : BC, which is
   trivial since CD = AB.  The same applies to EqR_abcd_adcb. *)
intros HR.
destruct (rect_distincts A B C D HR) as [HNAB [HNBC _]].
apply B5_2_1; auto.
Rect.
unfold EqF.
exists B, A, C, B, A, C.
assert (HC1 :congruent A B C D)
  by (apply rect_cong in HR; spliter; auto).
do 4 (split; Cong).
apply EqRT_BAC_BAC; auto.
apply rect_per2 in HR; auto.
Qed.

Lemma EqR_abcd_adcb A B C D :
  rectangle A B C D ->
  EqR A B C D A D C B.
Proof.
intros HR.
destruct (rect_distincts A B C D HR) as [HNAB [HNBC _]].
apply B5_2_1; auto.
apply rect_permut; Rect.
assert (HP : parallelogram A B C D)
  by (apply Rectangle_Parallelogram in HR; auto).
apply plg_cong in HP; spliter.
unfold EqF.
exists A, B, D, A, B, D.
do 4 (split; Cong).
apply EqRT_BAC_BAC; auto.
intro H1; treat_equalities; auto.
apply rect_per1 in HR; auto.
Qed.

Lemma EqR_perm A B C D :
  rectangle A B C D ->
  EqR A B C D A B C D /\ EqR A B C D B C D A /\
  EqR A B C D C D A B /\ EqR A B C D D A B C /\
  EqR A B C D A D C B /\ EqR A B C D D C B A /\
  EqR A B C D C B A D /\ EqR A B C D B A D C.
Proof.
intros HR.
destruct (rect_distincts A B C D HR) as [HNAB [HNBC _]].
assert (HNAD : A <> D).
  {
  intro H; treat_equalities.
  do 2 (apply rect_permut in HR).
  apply degenerated_rect_eq in HR; auto.
  }
assert (HNCD : C <> D)
  by (intro; treat_equalities;
      apply rect_permut, degenerated_rect_eq in HR; auto).
split; [apply EqR_refl; auto|].
assert (HE1 : EqR A B C D B C D A) by (apply EqR_abcd_bcda; auto).
assert (HE2 : EqR A B C D C D A B).
  {
  apply EqR_trans with B C D A; auto.
  apply EqR_abcd_bcda; auto.
  Rect.
  }
assert (HE3 : EqR A B C D D A B C).
  {
  apply EqR_trans with C D A B; auto.
  apply EqR_abcd_bcda; auto.
  Rect.
  }
assert (HE4 : EqR A B C D A D C B) by (apply EqR_abcd_adcb; auto).
assert (HE5 : EqR A B C D D C B A).
  {
  apply EqR_trans with A D C B; auto.
  apply EqR_abcd_bcda; auto.
  Rect.
  }
assert (HE6 : EqR A B C D C B A D).
  {
  apply EqR_trans with D C B A; auto.
  apply EqR_abcd_bcda; auto.
  Rect.
  }
assert (HE7 : EqR A B C D B A D C).
  {
  apply EqR_trans with C B A D; auto.
  apply EqR_abcd_bcda; auto.
 Rect.
  }
tauto.
Qed.

Lemma B5_5 A B C D E F G H :
  rectangle A B C D -> rectangle E F G H -> congruent A B E F ->
  EqR A B C D E F G H <-> congruent B C F G.
Proof.
intros HR1 HR2 HC1.
destruct (rect_distincts A B C D HR1) as [HNAB [HNBC _]].
split; intro HEQR.
- destruct (EqR_diffs A B C D E F G H) as [_ [_ [HEF HFG]]]; auto.
  apply B5_2_1 in HEQR; auto.
  apply (Fourth_EqF_uniqueness A B E F F G); [assumption|].
  apply interchange_theorem.
  exists F, E, G, F, E, G; do 4 (split; Cong).
  apply EqRT_BAC_BAC; auto.
  apply rect_per2 in HR2; auto.
- apply B5_2_1; auto.
  apply interchange_theorem.
  exists B, A, C, B, A, C; do 4 (split; Cong).
  apply EqRT_BAC_BAC; auto.
  apply rect_per2 in HR1; auto.
Qed.

Lemma B5_6 A B C D a b c d :
  rectangle A B C D -> rectangle a b c d -> lessThan a b A B ->
  lessThan b c B C ->
  ~ EqR A B C D a b c d.
Proof.
intros RABCD Rabcd HLAa HLBb H.
destruct (rect_distincts A B C D RABCD) as [HNAC [HNBC _]].
destruct (rect_distincts a b c d Rabcd) as [HNab [HNbc _]].
assert (HLeAa : lessEqual a b A B) by (destruct HLAa; auto).
assert (HLeBb : lessEqual b c B C) by (destruct HLBb; auto).
destruct HLAa as [HLAa1 HNC1].
destruct HLBb as [HLBb1 HNC2].
destruct HLAa1 as [E [HBet1 HC1]].
destruct HLBb1 as [F [HBet2 HC2]].
apply B5_2_1 in H; auto.
apply interchange_theorem in H.
destruct H as [G [H [I [g [h [i HEQT]]]]]]; spliter.
destruct H4 as [J [K HI]]; spliter.
assert (HNIK : I <> K).
  {
  intro H10; treat_equalities.
  assert (HC : congruent B C b c).
    {
    apply cong_transitivity with G I; auto;
    apply cong_transitivity with g i; auto; Cong.
    }
  CongR.
  }
assert (HNGI : G <> I)
  by (intro; treat_equalities; apply out_diff1 in H7; auto).
assert (HNCol1 : ~ collinear G H I).
  {
  intro H10; treat_equalities.
  apply perp_in_comm, perp_in_right_comm, perp_in_per, per_not_col in H8; Col.
  assert_diffs; auto.
  }
assert (HNCol2 : ~ collinear K I H).
  {
  intro H10; treat_equalities.
  assert (HCol1 : collinear I G H)
    by (apply col_transitivity_1 with K; auto; Col).
  ColR.
  }
assert (HBet3 : betweenNonStrict G I K).
  {
  apply l6_13_1; auto.
  apply l5_6 with b c B C; Cong.
  apply cong_transitivity with g i; Cong.
  }
assert (HBet4 : betweenNonStrict G J H).
  {
  apply l6_13_1.
  apply l6_6; auto.
  apply l5_6 with a b A B; Cong.
  apply cong_transitivity with g h; Cong.
  }
assert (HX : exists X : Tpoint, betweenNonStrict J X K /\
        betweenNonStrict I X H)
  by (apply inner_pasch with G; Between).
destruct HX as [X [HBet5 HBet6]].
assert (HI :Inter I H J K X).
unfold Inter; split; auto.
assert_diffs; auto.
split.
exists K; split; Col.
split; apply bet_col in HBet5; apply bet_col in HBet6; Col.
assert (HNP : ~ parallel H I J K)
  by (apply inter__npar with X; apply inter_left_comm; auto).
Par.
Qed.

Lemma placed_rects__rect G H I J K L M N O :
  rectangle G H I J -> rectangle H K L M -> betweenNonStrict N G J ->
  betweenNonStrict N M L -> betweenNonStrict L K O -> betweenNonStrict O I J ->
  betweenNonStrict G H K -> betweenNonStrict M H I ->
  congruent O I M L /\ congruent N G K L /\ rightAngle N G H /\
  rightAngle N J O /\ rightAngle H I O.
Proof.
intros HR1 HR2 HB1 HB2 HB3 HB4 HB5 HB6.
destruct (rect_distincts G H I J HR1) as [HGH [HHI _]].
destruct (rect_distincts H K L M HR2) as [HHK [HKL _]].
assert (HGJ : G <> J).
  {
  intro H0; treat_equalities.
  apply rect_permut, rect_permut, degenerated_rect_eq in HR1; auto.
  }
assert (HHM : H <> M).
  {
  intro H0; treat_equalities.
  apply rect_permut, rect_permut, degenerated_rect_eq in HR2; auto.
  }
assert (HLM : L <> M).
  {
  intro H0; treat_equalities.
  apply rect_permut, degenerated_rect_eq in HR2; auto.
  }
split; [|split; [|split; [|split]]].
- apply t22_8__cong with K H; Between.
  + split; [|split; [|split]].
    * apply rect_per2 with K, rect_permut, rect_permut; auto.
    * apply rect_per2 with L; Rect.
    * apply rect_cong in HR2; spliter; Cong.
    * apply l12_6, ncol234_plg__pars1423.
      -- cut (~ collinear H K L); [Col|].
         apply per_not_col; auto; apply rect_per2 with M; auto.
      -- apply plg_comm2, plg_permut, plg_permut.
         apply Rectangle_Parallelogram; auto.
  + apply l8_3 with H; Col; apply l8_2, l8_3 with J; Col.
    * apply rect_per1 with G, rect_permut, rect_permut; auto.
    * intro H0; treat_equalities; apply rect_permut in HR1.
      apply degenerated_rect_eq in HR1; auto.
  + apply rect_per1 with H, rect_permut, rect_permut; auto.
- apply t22_8__cong with M H; Between.
  + split; [|split; [|split]].
    * apply rect_per1 with M, rect_permut; auto.
    * apply rect_per4 with L, rect_permut; auto.
    * apply rect_cong in HR2; spliter; Cong.
    * apply l12_6, ncol234_plg__pars1423.
      -- apply per_not_col; auto.
         apply rect_per2 with K, rect_permut, rect_permut; auto.
      -- apply plg_permut, Rectangle_Parallelogram; auto.
  + apply l8_3 with H; Col; apply l8_2, l8_3 with J; Col.
    apply rect_per2 with I; Rect.
  + apply rect_per2 with H, rect_permut; auto.
- elim (eq_dec_points G N); [intro; treat_equalities; Perp|intro HGN].
  cut (perpendicular N G G H); [Perp|].
  apply perp_col4 with J G G H; Col.
  cut (rightAngle J G H); [apply per_perp; [|assert_diffs; auto]|].
  + intro H0; treat_equalities; apply rect_permut, rect_permut in HR1.
    apply degenerated_rect_eq in HR1; treat_equalities; auto.
  + apply rect_per2 with I; Rect.
- elim (eq_dec_points J N); [intro; treat_equalities; Perp|intro HJN].
  elim (eq_dec_points J O); [intro; treat_equalities; Perp|intro HJO].
  cut (perpendicular N J J O); [Perp|].
  apply perp_col4 with G J J I; Col.
  cut (rightAngle G J I); [apply per_perp|].
  + intro H0; treat_equalities; apply rect_permut, rect_permut in HR1.
    apply degenerated_rect_eq in HR1; treat_equalities; auto.
  + intro H0; treat_equalities; apply rect_permut in HR1.
    apply degenerated_rect_eq in HR1; treat_equalities; auto.
  + apply rect_per1 with H; Rect.
- elim (eq_dec_points I O); [intro; treat_equalities; Perp|intro HIO].
  cut (perpendicular H I I O); [Perp|].
  apply perp_col4 with H I I J; Col.
  cut (rightAngle H I J); [apply per_perp; auto|].
  + intro H0; treat_equalities; apply rect_permut in HR1.
    apply degenerated_rect_eq in HR1; treat_equalities; auto.
  + apply rect_per2 with G, rect_permut; auto.
Qed.

Lemma EqR_placed__bet G H I J K L M N O :
  EqR G H I J H K L M ->
  betweenNonStrict N G J -> betweenNonStrict N M L -> betweenNonStrict L K O ->
  betweenNonStrict O I J -> betweenNonStrict G H K -> betweenNonStrict M H I ->
  betweenNonStrict N H O.
Proof.
intros HE HB1 HB2 HB3 HB4 HB5 HB6.
destruct HE as [HR1 [HR2 HE]].
destruct HE as [G' [H' [K' [L' [M' [N' [O' [J' [I' HE]]]]]]]]].
destruct HE as [HR3 [HC1 [HC2 [HR4 [HC3 [HC4 HE]]]]]].
destruct HE as [HB7 [HB8 [HB9 [HB10 [HB11 [HB12 HB13]]]]]].
destruct (placed_rects__rect G H I J K L M N O) as [HC5 [HC6 [HP1 [HP2 HP3]]]];
auto.
destruct (placed_rects__rect G' H' I' J' K' L' M' N' O')
  as [HC5' [HC6' [HP1' [HP2' HP3']]]]; Between; assert_diffs; auto.
assert (HC7 : congruent O I O' I').
  {
  apply rect_cong in HR2.
  apply rect_cong in HR4; spliter; CongR.
  }
assert (HC8 : congruent N G N' G').
  {
  apply rect_cong in HR2.
  apply rect_cong in HR4; spliter; CongR.
  }
apply (l4_6 N' H' O'); Between; split; [|split].
- apply l10_12 with G' G; Cong.
- apply l10_12 with J' J; Cong.
  + apply l2_11 with G' G; Between; Cong.
    apply rect_cong in HR1.
    apply rect_cong in HR3; spliter; CongR.
  + apply l2_11 with I' I; Between; Cong.
    apply rect_cong in HR1.
    apply rect_cong in HR3; spliter; CongR.
- apply l10_12 with I' I; Cong.
Qed.

Lemma placed_rects_cut__figure G H I J K L M N O P R :
  rectangle G H I J -> rectangle H K L M -> betweenNonStrict N G J ->
  betweenNonStrict N M L -> betweenNonStrict L K O -> betweenNonStrict O I J ->
  betweenNonStrict G H K -> betweenNonStrict M H I -> betweenNonStrict G P H ->
  G <> P -> H <> P -> betweenNonStrict L R K -> L <> R -> K <> R ->
  exists Q S T U V,
    rectangle I H P Q /\ rectangle J G P Q /\ betweenNonStrict J Q I /\
    rectangle H K R S /\ rectangle M L R S /\ betweenNonStrict M S H /\
    rectangle I H K O /\ rectangle H P T S /\ rectangle G P T U /\
    rectangle M S T V /\ rectangle N U T V /\
    betweenNonStrict T P Q /\ betweenNonStrict T S R /\
    betweenNonStrict U T S /\
    betweenNonStrict V T P /\ betweenNonStrict N U G /\ betweenNonStrict N V M.
Proof.
intros HR1 HR2 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HGP HHP HB8 HLR HKR.
destruct (rectangle_diffs G H I J HR1) as [HGH [_ [HGJ [HHI _]]]].
destruct (rectangle_diffs H K L M HR2) as [HHK [_ [_ [HKL [_ HLM]]]]].
destruct (rect_cut_exists G H I J P) as [Q [HB9 [HQ1 HQ2]]]; auto.
destruct (rect_cut_exists L K H M R) as [S [HB10 [HS1 HS2]]];
try solve [Between|intro; subst; auto|
           apply rect_comm2, rect_permut; assumption].
assert (HR3 : rectangle I H P Q) by (Rect).
assert (HR4 : rectangle J G P Q) by (Rect).
assert (HR5 : rectangle H K R S) by Rect.
assert (HR6 : rectangle M L R S) by (Rect).
assert (HR7 : rectangle I H K O)
  by (apply (placed_rects__corner_rect G H I J K L M O); auto).
destruct (rectangle_diffs I H K O HR7) as [_ [_ [HIO [_ [_ HKO]]]]].
destruct (rectangle_diffs I H P Q HR3) as [_ [_ [_ [_ [_ HPQ]]]]].
destruct (rectangle_diffs H K R S HR5) as [_ [_ [HHS _]]].
destruct (rectangle_diffs M L R S HR6) as [_ [_ [HMS [_ [_ HRS]]]]].
destruct (per_rect_exists S H P) as [T HRT];
[assert_diffs; auto|auto|
 cut (perpendicular S H H P); [Perp|];
 apply perp_col4 with I H H P; Col; [ColR|];
 cut (rightAngle I H P); [apply per_perp; assert_diffs; auto|];
 apply rect_per2 with Q; auto|].
assert (HR8 : rectangle H P T S) by (apply rect_permut, HRT).
destruct (rectangle_diffs H P T S HR8) as [_ [_ [_ [HPT [_ HTS]]]]].
destruct (per_rect_exists G P T) as [U HR9]; [apply HGP|assert_diffs; auto| |];
[apply (l8_3 H P T G); [apply (rect_per2 H P T S)|..]; Col|].
destruct (rectangle_diffs G P T U HR9) as [_ [_ [HGU [_ [_ HTU]]]]].
destruct (per_rect_exists M S T) as [V HR10];
[assert_diffs; auto|assert_diffs; auto|
 apply l8_2, per_col with H;
 [assert_diffs; auto|
  apply rect_per2 with P, rect_permut, rect_permut; auto|Col]|].
destruct (rectangle_diffs M S T V HR10) as [_ [_ [HMV [_ [_ HTV]]]]].
assert (HB11 : betweenNonStrict T P Q).
  {
  apply (Bet_Rect2__Bet T S H P I Q);
  [apply (between_exchange3 M); Between|Rect|Rect].
  }
assert (HB12 : betweenNonStrict T S R).
  {
  apply (Bet_Rect2__Bet T P H S K R);
  [apply (between_exchange3 G); Between|Rect|Rect].
  }
assert (HB13 : betweenNonStrict U T S)
  by (apply (Bet_Rect2__Bet U G P T H S); [Between|Rect|Rect]).
assert (HB14 : betweenNonStrict V T P)
  by (apply (Bet_Rect2__Bet V M S T H P); [Between|Rect|Rect]).
assert (HR11 : rectangle N U T V).
  {
  assert (HCol1 : collinear V P Q) by ColR.
  assert (HCol2 : collinear U S R) by ColR.
  assert (HCol3 : collinear M L V)
    by (apply (rect2_col S R T L V M); [Rect|Rect|ColR]).
  assert (HCol6 : collinear G U J)
    by (apply (rect2_col P T Q U J G); [Rect|Rect|ColR]).
  assert (HP1 : parallel L M R S)
    by (apply rect_par in HR6; spliter; Par).
  assert (HP2 : parallel P Q G J)
    by (apply rect_par in HR4; spliter; Par).
  assert (HRB : rectangle G H M N)
    by (apply (placed_rects__corner_rect I H G J M L K N); Between; Rect).
  destruct (rect_distincts G H M N HRB) as [_ [_ [HMN [HNG _]]]].
  assert (HPer : rightAngle U N V).
    {
    apply l8_2, per_col with G; [auto| |ColR].
    apply l8_2, per_col with M; [auto|apply rect_per4 with H; assumption|ColR].
    }
  assert (HNU : N <> U).
    {
    apply (par_not_col_strict _ _ _ _ R) in HP1; Col.
    - intro H0; treat_equalities; apply (par_not_col L M R S N HP1); Col.
    - cut (~ collinear M L R); [Col|apply per_not_col; [assert_diffs; auto..|]].
      apply rect_per2 with S; auto.
    }
  assert (HNV : N <> V).
    {
    apply (par_not_col_strict _ _ _ _ G) in HP2; Col.
    - intro H0; treat_equalities; apply (par_not_col P Q G J N HP2); Col.
    - cut (~ collinear Q P G); [Col|apply per_not_col; [assert_diffs; auto..|]].
      apply rect_per1 with J, rect_permut, rect_permut; auto.
    }
  apply plg_per_rect1_neq; [auto|assert_diffs; auto|assert_diffs; auto|Perp].
  apply plg_permut, par_2_plg.
  - apply per_not_col; Perp.
  - apply par_col4__par with L M R S; Col.
  - apply par_col4__par with P Q G J; Col.
  }
assert (HB15 : betweenNonStrict N U G)
  by (apply (Bet_Rect2__Bet N V T U P G); [Between|Rect|Rect]).
assert (HB16 : betweenNonStrict N V M)
  by (apply (Bet_Rect2__Bet N U T V S M); [Between|assumption|Rect]).
exists Q, S, T, U, V; repeat (split; [assumption|]); assumption.
Qed.

Lemma B5_7 A B C D E F a b c d e f :
  betweenNonStrict B C E -> B <> C -> betweenNonStrict b c e -> b <> c ->
  EqR D C E F d c e f -> EqR A B E F a b e f ->
  EqR A B C D a b c d.
Proof.
(* This simplifies the paper's proof of Lemma 5.7, which places the rectangles
   as in Fig. 10 and shows, without the theory of proportion, that the red
   rectangles are equal and then that the common point of the yellow and green
   rectangles lies on the diagonal.  By Lemma 5.2 (B5_2_1), it is enough to
   show bc : AB = BC : ab, which follows from be : AB = BE : ab and
   ce : AB = CE : ab by subtraction (EqF_sum and Fourth_EqF_uniqueness). *)
intros HB1 HBC HB2 Hbc HE1 HE2.
destruct (EqR_diffs D C E F d c e f HE1) as [HDC [HCE [Hdc Hce]]].
destruct (EqR_diffs A B E F a b e f HE2) as [HAB [HBE [Hab Hbe]]].
destruct (HE1) as [HR1 [HR3 _]].
destruct (HE2) as [HR2 [HR4 _]].
destruct (rect_cut__rect A B C D E F) as [_ [_ [_ [_ HR5]]]]; [assumption..|].
destruct (rect_cut__rect a b c d e f) as [_ [_ [_ [_ HR6]]]]; [assumption..|].
apply (proj1 (B5_2_1 D C E F d c e f HR1 HR3)) in HE1.
apply (proj1 (B5_2_1 A B E F a b e f HR2 HR4)) in HE2.
apply (B5_2_1 A B C D a b c d HR5 HR6), EqF_sym, interchange_theorem.
assert (HE3 : EqF c e A B C E a b).
  {
  apply interchange_theorem, EqF_sym.
  apply (EqF_cong D C d c c e C E); [assumption|..|Cong|Cong];
  [destruct (rect_cong _ _ _ _ HR5)|destruct (rect_cong _ _ _ _ HR6)]; Cong.
  }
destruct (Fourth_EqF_exists a b B C A B) as [X1 [X2 HE4]]; [assumption..|].
destruct (segment_construction e c X1 X2) as [b' [HB3 HC1]].
assert (HE5 : EqF b' c A B B C a b).
  {
  apply EqF_sym, EqF_abcd_badc in HE4.
  apply (EqF_cong X1 X2 A B B C a b); Cong.
  }
assert (HE6 : EqF b' e A B B E a b) by (apply (EqF_sum b' c e B C E); Between).
assert (HC2 : congruent b' e b e).
  {
  apply (Fourth_EqF_uniqueness a b B E A B);
  [apply EqF_abcd_badc, EqF_sym in HE6
  |apply interchange_theorem, EqF_sym in HE2]; assumption.
  }
apply (EqF_cong b' c A B B C a b); Cong.
apply (l4_3 b' c e b c e); Between; Cong.
Qed.

Lemma extent_rectNS A B C D E F :
  betweenNonStrict B C E ->
  rectangleNonStrict A B C D -> rectangleNonStrict D C E F ->
  rectangleNonStrict A B E F.
Proof.
intros HB HR1 HR2.
destruct (eq_dec_points B C) as [|HBC].
  {
  subst C; assert (A = D) by (apply degenerated_rectNS_eq with B; assumption).
  subst D; assumption.
  }
destruct (eq_dec_points C E) as [|HCE].
  {
  subst E; assert (D = F) by (apply degenerated_rectNS_eq with C; assumption).
  subst F; assumption.
  }
destruct (eq_dec_points A B) as [|HAB].
  {
  subst B; destruct HR1 as [HP1 _]; apply plg_mid in HP1.
  destruct HP1 as [M [HM1 HM2]].
  assert (C = D)
    by (apply symmetric_point_uniqueness with A M; assumption); subst D.
  destruct HR2 as [HP2 _]; apply plg_mid in HP2.
  destruct HP2 as [M' [HM3 HM4]].
  assert (E = F)
    by (apply symmetric_point_uniqueness with C M'; assumption); subst F.
  apply rectNS_triv; intro; subst E; apply between_identity in HB; auto.
  }
destruct (eq_dec_points C D) as [|HCD].
  {
  subst D; exfalso; apply rectNS_permut, degenerated_rectNS_eq in HR1; auto.
  }
apply rect__rectNS, extent_rect with C D;
[assumption|apply rectNS__rect..]; auto.
Qed.

Lemma B5_8 A B C D E F a b c d e f :
  betweenNonStrict B C E -> betweenNonStrict b c e ->
  EqR A B C D a b c d -> EqR D C E F d c e f ->
  EqR A B E F a b e f.
Proof.
intros HB1 HB2 HE1 HE2.
assert (HR := HE1); destruct HR as [HR1 [HR2 _]].
assert (HR := HE2); destruct HR as [HR3 [HR4 _]].
apply B5_2_2 in HE1; auto; apply B5_2_2 in HE2; auto.
apply B5_2_2; [apply extent_rect with C D|apply extent_rect with c d|]; auto.
apply EqF_abcd_badc, (EqF_sum _ c _ _ C); [assumption..| |];
  apply EqF_abcd_badc; [assumption|].
apply rect_cong in HR1.
apply rect_cong in HR2.
spliter; apply EqF_cong with D C c e d c C E; Cong.
Qed.

Definition First_circumscribed_rectangle A B C D K :=
  rectangleNonStrict A B D K /\ collinear C D K.

Lemma FCR_ABCDK_BACKD A B C D K :
  First_circumscribed_rectangle A B C D K ->
  First_circumscribed_rectangle B A C K D.
Proof. intros [HR HC]; split; [apply rectNS_comm2|Col]; assumption. Qed.

Lemma FCR_triv A B C :
  A <> B -> collinear A B C -> First_circumscribed_rectangle A B C B A.
Proof. intros H H0; split; [apply rectNS_permut, rectNS_triv|]; Col. Qed.

Lemma FCR_ncol__diffs A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  B <> D /\ D <> K /\ K <> A.
Proof.
intros HNC [HR HC]; assert_diffs.
split; [|split]; intro; treat_equalities.
- assert (A = K) by (apply degenerated_rectNS_eq with B; auto).
  treat_equalities; Col.
- apply rectNS_permut, degenerated_rectNS_eq in HR; auto.
- do 2 apply rectNS_permut in HR; apply degenerated_rectNS_eq in HR.
  treat_equalities; Col.
Qed.

Lemma FCR_ncol__ncol A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  ~ collinear A B D /\ ~ collinear A B K.
Proof.
intros HNC HF; destruct (FCR_ncol__diffs A B C D K) as [HBD [HDK HKA]]; auto.
destruct HF as [HR HC].
assert (HPar : parallel A B D K).
  {
  apply rectNS_plg, plg_par in HR;
  spliter; auto; assert_diffs; auto.
  }
split; intro HCol; apply HNC.
- destruct (not_strict_par A B D K D) as [_ HCol']; Col; ColR.
- destruct (not_strict_par A B D K K) as [HCol' _]; Col; ColR.
Qed.

Lemma FCR_ncol__rect A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  rectangle A B D K.
Proof.
intros HNC HF; destruct (FCR_ncol__ncol A B C D K HNC HF) as [HNC' _].
destruct HF as [HR _]; apply ncol_rectNS__rect; assumption.
Qed.

Lemma FCR_ncol__rect_diffs A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  rectangle A B D K /\ B <> D /\ D <> K /\ K <> A.
Proof.
intros HNC HF.
assert (HR : rectangle A B D K) by (eapply FCR_ncol__rect; eassumption).
destruct (FCR_ncol__diffs A B C D K HNC HF) as [HBD [HDK HKA]].
split; [exact HR|split; [exact HBD|split; [exact HDK|exact HKA]]].
Qed.

Lemma FCR_Col__eq A B P C D :
  First_circumscribed_rectangle A B P C D -> collinear A B P -> A <> B ->
  A = D /\ B = C.
Proof.
intros [HR HC1] HC2 HAB.
destruct (eq_dec_points B C) as [|HNE].
- split; [treat_equalities|auto].
  apply degenerated_rectNS_eq in HR; auto.
- destruct (plgf_rectNS_id A B C D); [|assumption|tauto..].
  apply plg_col_plgf; [|apply rectNS_plg; assumption].
  apply not_strict_par1 with D P; [|Col..].
  apply plg_par_1; [..|apply rectNS_plg]; auto.
Qed.

Lemma FCR_Col__eq' A B P C D :
  First_circumscribed_rectangle A B P C D -> collinear A B P -> C <> D ->
  A = D /\ B = C.
Proof.
intros HF HC HCD.
destruct (eq_dec_points A B) as [|HAB]; [|apply (FCR_Col__eq A B P); auto].
treat_equalities; destruct HF as [HR _]; exfalso.
do 3 apply rectNS_permut in HR; apply degenerated_rectNS_eq in HR; auto.
Qed.

Lemma FCR_ncol__cop A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  Coplanar A B C D /\ Coplanar A B C K.
Proof.
intros HNC HF; destruct (FCR_ncol__diffs A B C D K) as [HBD [HDK HKA]]; auto.
destruct HF as [HR HC]; assert_diffs.
assert (HPar : parallel A B D K)
  by (apply rectNS_plg, plg_par in HR; spliter; auto).
split.
- elim (eq_dec_points C D); [intro; treat_equalities; Cop|intro HCD].
  cut (parallel A B C D); [Cop|apply par_col4__par with A B D K; Col].
- elim (eq_dec_points C K); [intro; treat_equalities; Cop|intro HCK].
  cut (parallel A B C K); [Cop|apply par_col4__par with A B D K; Col].
Qed.

Lemma FCR_ncol__os A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  sameSide A B C D /\ sameSide A B C K.
Proof.
intros HNC HF; destruct (FCR_ncol__diffs A B C D K) as [HBD [HDK HKA]]; auto.
destruct HF as [HR HC]; assert_diffs.
assert (HPar : parallel A B D K)
  by (apply rectNS_plg, plg_par in HR; spliter; auto).
split.
- elim (eq_dec_points C D);
  [intro; treat_equalities; apply one_side_reflexivity; Col|intro HCD].
  apply l12_6, par_not_col_strict with C; [|Col..].
  apply par_col4__par with A B D K; Col.
- elim (eq_dec_points C K);
  [intro; treat_equalities; apply one_side_reflexivity; Col|intro HCK].
  apply l12_6, par_not_col_strict with C; [|Col..].
  apply par_col4__par with A B D K; Col.
Qed.

Definition EqT A B C a b c :=
  exists D K d k,
    First_circumscribed_rectangle A B C D K /\
    First_circumscribed_rectangle a b c d k /\
    EqR A B D K a b d k.

Lemma EqT_sym A B C a b c : EqT A B C a b c -> EqT a b c A B C.
Proof.
intro HEQT; destruct HEQT as [D [K [d [k [HFCR1 [HFCR2 HEQR]]]]]].
exists d, k, D, K; do 2 (split; auto); apply EqR_sym; auto.
Qed.

Lemma Circumscribed_rectangle_exists A B C :
  A <> B \/ A <> C \/ B <> C ->
  exists D K, First_circumscribed_rectangle A B C D K.
Proof.
intro HNE.
assert (HDC : collinear A B C ->
        exists D K, First_circumscribed_rectangle A B C D K).
  {
  assert (HDC : forall A B C,
                  collinear A B C -> A <> C ->
                  exists D K : Tpoint, First_circumscribed_rectangle A B C D K).
    {
    clear A B C HNE; intros A B C HC HAC.
    elim (eq_dec_points A B); [intro; treat_equalities|intro HAB].
    - exists C, C; split; [|Col].
      apply rectNS_triv; auto.
    - exists B, A; split; [|Col].
      apply rectNS_permut, rectNS_triv; auto.
    }
  intro HC; destruct HNE as [HAB|[HAC|HBC]].
  - exists B, A; split; [|Col].
    apply rectNS_permut, rectNS_triv; auto.
  - destruct (HDC A B C HC HAC) as [D [K [HConvex HR]]].
    exists D, K; split; assumption.
  - assert (HC' : collinear B A C) by Col.
    destruct (HDC B A C HC' HBC) as [D [K [HConvex HR]]].
    exists K, D; split; [|Col].
    RectNS.
  }
elim (col_dec A B C); [apply HDC|clear HNE HDC].
intro HNCol; apply not_col_distincts in HNCol.
destruct HNCol as [HNCol [HNAB [HNBC HNAC]]].
assert (HPar1 : exists L : Tpoint, parallel A B C L)
  by (apply parallel_existence1; auto).
destruct HPar1 as [L HPar1].
assert (HPerp1 : exists X : Tpoint, perpendicular A B X B /\ Coplanar A B C X)
  by (apply ex_perp_cop; auto).
destruct HPerp1 as [X [HPerp1 HCop1]].
assert (HCop2 : Coplanar B C L X) by (apply coplanar_trans_1 with A; CopR).
assert (HPerp2 : perpendicular C L B X)
  by (apply cop_par_perp__perp with A B; Perp; Par; Cop).
assert (HD : exists D : Tpoint, collinear C L D /\ collinear B X D /\
        perpendicularAt D C L B X)
  by (apply perp_inter_perp_in; Perp).
destruct HD as [D [HDCol1 [HDCol2 HPerp3]]].
assert (HPerp4 : exists Y : Tpoint, perpendicular A B Y A /\ Coplanar A B C Y)
  by (apply ex_perp_cop; auto).
destruct HPerp4 as [Y [HPerp4 HCop3]].
assert (HCop4 : Coplanar A C L Y) by (apply coplanar_trans_1 with B; Col; CopR).
assert (HPerp5 : perpendicular C L A Y)
  by (apply cop_par_perp__perp with A B; Perp; Par; Cop).
assert (HK : exists K : Tpoint, collinear A Y K /\ collinear C L K /\
        perpendicularAt K A Y C L)
  by (apply perp_inter_perp_in; Perp).
destruct HK as [K [HKCol1 [HKCol2 HPerp6]]].
assert (HNBD : B <> D).
  {
  intro H; treat_equalities.
  assert (HCol : collinear A B C /\ collinear A B L)
    by (apply not_strict_par with B; Par; Col).
  destruct HCol; auto.
  }
assert (HNAK : A <> K).
  {
  intro H; treat_equalities.
  assert (HCol : collinear A B C /\ collinear A B L)
    by (apply not_strict_par with A; Par; Col).
  destruct HCol; auto.
  }
assert (HP1 : perpendicular A B B D) by (apply perp_col1 with X; Perp).
assert (HP2 : perpendicular B A A K) by (apply perp_col1 with Y; Perp).
assert (HCL : C <> L) by (apply par_distincts in HPar1; spliter; auto).
assert (HCol : collinear C D K) by (apply col_transitivity_1 with L; Col).
assert (HNDK : D <> K).
  {
  intro H; treat_equalities.
  apply perp_left_comm, perp_per_2, l8_2 in HP1.
  apply perp_left_comm, perp_per_2, l8_2 in HP2.
  apply HNAB, l8_7 with D; auto.
  }
assert (HPar2 : parallel A B D K) by (apply par_col4__par with A B C L; Col).
assert (HP3 : perpendicular B D D K)
  by (apply perp_col4 with B X C L; Col; Perp).
exists D, K; split; [|Col].
apply par__coplanar in HPar2.
apply rectNS_permut, rect__rectNS, cop_perp3__rect; Cop; Perp.
Qed.

Lemma Circumscribed_rectangle_unique A B C D K d k :
  A <> B ->
  First_circumscribed_rectangle A B C D K ->
  First_circumscribed_rectangle A B C d k ->
  D = d /\ K = k.
Proof.
intros HAB HF1 HF2.
elim (col_dec A B C); [intro HC3|intro HNC].
- destruct (FCR_Col__eq A B C D K); auto.
  destruct (FCR_Col__eq A B C d k); auto.
  split; congruence.
- destruct (FCR_ncol__diffs A B C D K) as [HBD [HDK HKA]]; auto.
  destruct (FCR_ncol__diffs A B C d k) as [HBd [Hdk Hka]]; auto.
  destruct (FCR_ncol__cop A B C D K) as [HCop1 HCop2]; auto.
  destruct (FCR_ncol__cop A B C d k) as [HCop3 HCop4]; auto.
  destruct HF1 as [HR1 HC1]; destruct HF2 as [HR2 HC2].
  assert (HPar : parallel D K d k).
    {
    apply rectNS_plg, plg_par in HR1; [spliter|auto..].
    apply rectNS_plg, plg_par in HR2; [spliter|auto..].
    apply par_trans with A B; Par.
    }
  split; [apply l6_21 with B D K D|apply l6_21 with A K D K]; Col.
  + apply per_not_col; [auto..|].
    apply rectNS_per3 with A; assumption.
  + cut (collinear D d B); [Col|].
    apply cop_per2__col with A;
    [apply coplanar_pseudo_trans with A B C; Cop|auto|..].
    * apply rectNS_per4 with K, rectNS_permut, rectNS_permut; assumption.
    * apply rectNS_per4 with k, rectNS_permut, rectNS_permut; assumption.
  + apply (col2_par__col4 _ _ _ _ C) in HPar; [spliter|..]; Col.
  + apply per_not_col; [auto..|].
    apply rectNS_per4 with B; assumption.
  + cut (collinear K k A); [Col|].
    apply cop_per2__col with B;
    [apply coplanar_pseudo_trans with A B C; Cop|auto|..].
    * apply rectNS_per2 with D; RectNS.
    * apply rectNS_per2 with d; RectNS.
  + apply (col2_par__col4 _ _ _ _ C) in HPar; [spliter|..]; Col.
Qed.

Lemma EqT_FCR__EqR A B C a b c D K d k :
  A <> B -> a <> b -> EqT A B C a b c ->
  First_circumscribed_rectangle A B C D K ->
  First_circumscribed_rectangle a b c d k ->
  EqR A B D K a b d k.
Proof.
intros HAB Hab [D' [K' [d' [k' [HF1 [HF2 HE]]]]]] HF3 HF4.
destruct (Circumscribed_rectangle_unique A B C D' K' D K); auto.
destruct (Circumscribed_rectangle_unique a b c d' k' d k); auto.
treat_equalities; assumption.
Qed.

Lemma FCR_ncol__EqR_perm A B C D K :
  ~ collinear A B C -> First_circumscribed_rectangle A B C D K ->
  EqR A B D K A B D K /\ EqR A B D K B D K A /\
  EqR A B D K D K A B /\ EqR A B D K K A B D /\
  EqR A B D K A K D B /\ EqR A B D K K D B A /\
  EqR A B D K D B A K /\ EqR A B D K B A K D.
Proof.
intros HNC HF; destruct (FCR_ncol__diffs A B C D K) as [HBD _]; auto.
apply EqR_perm, FCR_ncol__rect with C; auto.
Qed.

Lemma EqT_refl A B C : ~ collinear A B C -> EqT A B C A B C.
Proof.
intro HNCol; apply not_col_distincts in HNCol.
destruct HNCol as [HNCol [HNAB [HNBC HNAC]]].
assert (H : exists D K, First_circumscribed_rectangle A B C D K)
  by (apply Circumscribed_rectangle_exists; auto).
destruct H as [D [K H]].
destruct (FCR_ncol__rect_diffs A B C D K HNCol H) as [HR [HNBD _]].
assert (HC : collinear C D K) by (destruct H; auto).
exists D, K, D, K.
split; auto.
split; auto.
apply EqR_refl; auto.
Qed.

Lemma EqT_trans A B C D E F G H I :
  EqT A B C D E F -> EqT D E F G H I -> EqT A B C G H I.
Proof.
intros HEQT1 HEQT2.
destruct HEQT1 as [J [K [j [k [HFCR1 [HFCR2 HEQR1]]]]]].
destruct HEQT2 as [L [M [l [m [HFCR3 [HFCR4 HEQR2]]]]]].
exists J, K, l, m; do 2 (split; auto).
assert (HDE : D <> E) by (apply EqR_diffs in HEQR2; spliter; auto).
destruct (Circumscribed_rectangle_unique D E F j k L M); auto; treat_equalities.
apply EqR_trans with D E j k; auto.
Qed.

Lemma EqT_not_col A B C a b c : EqT A B C a b c ->
  ~ collinear A B C /\ ~ collinear a b c.
Proof.
intros [D [K [d [k [HF1 [HF2 HEQR]]]]]].
destruct (EqR_diffs A B D K a b d k HEQR) as [HAB [HBD [Hab Hbd]]].
split; intro HC;
[destruct (FCR_Col__eq A B C D K) as [_ HE]|
 destruct (FCR_Col__eq a b c d k) as [_ HE]]; auto.
Qed.

Lemma B5_12 A B C D : ~ collinear A B C -> parallel A B C D -> EqT A B C A B D.
Proof.
intros HNCol HPar.
apply not_col_distincts in HNCol.
destruct HNCol as [HNCol [HNAB [HNBC HNAC ]]]; assert_diffs.
assert (HEx : exists D K : Tpoint, First_circumscribed_rectangle A B C D K)
  by (apply Circumscribed_rectangle_exists; auto).
destruct HEx as [G [K HFCR]].
destruct (FCR_ncol__rect_diffs A B C G K HNCol HFCR) as [HR [HNBD _]].
assert (HRNS := rect__rectNS _ _ _ _ HR).
assert (HC : collinear C G K) by (destruct HFCR; auto).
cut (collinear G K D).
intro H0; exists G, K, G, K.
split; auto.
split; unfold First_circumscribed_rectangle; Col.
apply EqR_refl; auto.
assert (HPar2 :parallel A B G K)
  by (apply Rectangle_Parallelogram in HR; apply plg_par_1; auto).
assert (HPar3 : parallel C D G K) by (apply par_trans with A B; Par).
apply not_strict_par2 with C C; Par; Col.
Qed.

Lemma Cong_3_same_height_aux1 A B C D K a b c d k :
  rectangle A B D K -> rectangle a b d k -> collinear c d k ->
  ~ collinear A B C -> congruentTriangles A B C a b c -> C = D -> c = d.
Proof.
intros HR1 HR2 HC2 HNC1 HC3 HE; subst D.
destruct (FCR_ncol__diffs A B C C K) as [HBD [HDK HKA]];
[assumption|split; [apply rect__rectNS; assumption|Col]|].
assert (HNC2 : ~ collinear a b c)
  by (intro; apply cong_3_sym, l4_13 in HC3; Col).
destruct (FCR_ncol__diffs a b c d k) as [Hbd [Hdk Hka]];
[|split; [apply rect__rectNS; assumption|Col]|]; auto.
assert_diffs.
assert (HPer1 : rightAngle A B C) by (apply rect_per2 with K; auto).
assert (HPer2 : rightAngle a b c) by (apply l8_10 with A B C; Perp).
assert (HNC3 : ~ collinear b d k)
  by (apply per_not_col; auto; apply rect_per4 with a, rect_comm2; auto).
apply l6_21 with b d k d; Col.
cut (collinear d c b); [Col|].
apply cop_per2__col with a; Perp.
- apply coplanar_pseudo_trans with b k d; Col; Cop.
- apply rect_per1 with k, rect_permut; auto.
Qed.

Lemma Cong_3_same_height_aux2 A B C D K a b c d k :
  rectangle A B D K -> rectangle a b d k -> collinear c d k ->
  ~ collinear A B C -> congruentTriangles A B C a b c -> C = K -> c = k.
Proof.
intros HR1 HR2 HC2 HNC1 HC3 HE.
apply (Cong_3_same_height_aux1 B A C K D b a c k d);
[Rect|Rect|Col|Col| |assumption].
destruct HC3 as [HC3 [HC4 HC5]]; split; [|split]; Cong.
Qed.

Lemma Cong_3_same_height_aux3 A B C D K HC :
  rectangle A B D K -> collinear C D K -> ~ collinear A B C -> C <> K ->
  C <> D ->
  collinear A B HC -> perpendicular A B C HC ->
  A <> HC /\ rectangle B HC C D.
Proof.
intros HR1 HC1 HNC1 HCK HCD HC4 HPerp1.
cut (A <> HC /\ B <> HC /\ rectangle B HC C D);
[intros [HA [_ HR]]; split; assumption|].
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HAC : A <> C) by (assert_diffs; auto).
destruct (FCR_ncol__diffs A B C D K) as [HBD [HDK HKA]];
[|split; [apply rect__rectNS; assumption|Col]|]; auto.
assert (HPar1 : parallel A K C HC).
  {
  apply l12_9 with A B; Cop; Perp.
  apply coplanar_pseudo_trans with D K B; Cop.
  - cut (~ collinear B D K); [Col|apply per_not_col; auto].
    apply rect_per2 with A, rect_permut; auto.
  - cut (perpendicular B A A K); [Perp|].
    cut (rightAngle B A K); [apply per_perp; auto|].
    apply rect_per1 with D; auto.
  }
assert (HPar2 : parallel B D C HC).
  {
  apply l12_9 with A B; Cop; Perp.
  - cut (parallel A B C D); [Cop|].
    apply par_col4__par with A B D K; Col.
    apply rect_par in HR1; spliter; Par.
  - cut (perpendicular A B B D); [Perp|].
    cut (rightAngle A B D); [apply per_perp; auto|].
    apply rect_per2 with K; auto.
  }
assert (HAHC : A <> HC).
  {
  intro H; treat_equalities; apply HCK.
  apply l6_21 with A K D K; Col.
  apply per_not_col; auto.
  apply rect_per4 with B; auto.
  }
assert (HBHC : B <> HC).
  {
  intro H; treat_equalities; apply HCD.
  apply l6_21 with B D K D; Col.
  apply per_not_col; auto.
  apply rect_per2 with A, rect_permut; auto.
  }
split; [|split]; auto.
do 2 apply rect_permut; apply cop_perp3__rect; Cop.
- apply perp_col4 with K D D B; Col; Perp.
  cut (rightAngle K D B); [apply per_perp; auto|].
  apply rect_per4 with A; Rect.
- apply perp_col4 with D B B A; Col; Perp.
  cut (rightAngle D B A); [apply per_perp; auto|].
  apply rect_per4 with K; Rect.
- apply perp_col4 with A B C HC; Col; Perp; assert_diffs; auto.
Qed.

Lemma Cong_3_same_height A B C D K a b c d k :
  rectangle A B D K -> collinear C D K ->
  rectangle a b d k -> collinear c d k ->
  ~ collinear A B C -> congruentTriangles A B C a b c ->
  congruent B D b d.
Proof.
intros HR1 HC1 HR2 HC2 HNC1 HC3.
assert (HAB : A <> B) by (assert_diffs; auto).
assert (HAC : A <> C) by (assert_diffs; auto).
assert (HNC2 : ~ collinear a b c)
  by (intro; apply cong_3_sym, l4_13 in HC3; Col).
assert (Hab : a <> b) by (assert_diffs; auto).
assert (Hac : a <> c) by (assert_diffs; auto).
assert (HEP1 : C = D <-> c = d).
  {
  split; [apply (Cong_3_same_height_aux1 A B C D K a b c d k)|
          apply (Cong_3_same_height_aux1 a b c d k A B C D K)]; auto.
  apply cong_3_sym; auto.
  }
assert (HEP2 : C = K <-> c = k).
  {
  split; [apply (Cong_3_same_height_aux2 A B C D K a b c d k)|
          apply (Cong_3_same_height_aux2 a b c d k A B C D K)]; auto.
  apply cong_3_sym; auto.
  }
assert (HEC : C = K -> congruent B D b d).
  {
  intro H; treat_equalities; cut (c = k); [intro HE|tauto].
  apply rect_cong in HR1.
  apply rect_cong in HR2.
  treat_equalities; destruct HC3; spliter; CongR.
  }
elim (eq_dec_points C K); [auto|clear HEC; intro HCK].
cut (c <> k); [clear HEP2; intro Hck|tauto].
assert (HEC : C = D -> congruent B D b d).
  {
  intro H; treat_equalities. cut (c = d); [intro HE|tauto].
  apply rect_cong in HR1.
  apply rect_cong in HR2.
  treat_equalities; destruct HC3; spliter; CongR.
  }
elim (eq_dec_points C D); [auto|clear HEC; intro HCD].
cut (c <> d); [clear HEP1; intro Hcd|tauto].
destruct (l8_18_existence A B C) as [HC [HC4 HPerp1]]; [Col|].
destruct (Cong_3_same_height_aux3 A B C D K HC) as [HAHC HR3]; auto.
destruct (rectangle_diffs _ _ _ _ HR3) as [HBHC _].
destruct (l8_18_existence a b c) as [Hc [HC5 HPerp2]]; [Col|].
destruct (Cong_3_same_height_aux3 a b c d k Hc) as [HaHc HR4]; auto.
destruct (rectangle_diffs _ _ _ _ HR4) as [HbHc _].
assert (HC6 : congruent C HC c Hc).
  {
  keep HNC1 HC3 HAB HAC HNC2 Hab Hac HC4 HPerp1 HAHC HBHC HC5 HPerp2 HaHc HbHc.
  assert (HCA : congruentAngles C A HC c a Hc).
    {
    destruct (angle_partition C A B) as [HAcute|[HPer|HObtuse]]; auto.
    - assert (HO1 : onRay A HC B)
        by (apply (acute_col_perp__out C A B HC); auto).
      assert (HO2 : onRay a Hc b).
        {
        apply (acute_col_perp__out c a b Hc); auto.
        apply acute_conga__acute with C A B; [auto|].
        apply cong3_conga; auto.
        destruct HC3 as [? []]; split; [|split]; Cong.
        }
      apply l11_10 with C B c b; auto; [|apply out_trivial; auto..].
      apply cong3_conga; auto.
      destruct HC3 as [? []]; split; [|split]; Cong.
    - exfalso; apply HAHC; apply (l8_18_uniqueness A B C); Col; Perp.
    - assert (HB1 : betweenNonStrict B A HC).
        {
        apply (perp_obtuse_bet B A C HC); Col; Perp.
        apply obtuse_sym; auto.
        }
      assert (HB2 : betweenNonStrict b a Hc).
        {
        apply (perp_obtuse_bet b a c Hc); Col; Perp.
        apply conga_obtuse__obtuse with C A B; [auto|].
        apply conga_left_comm, cong3_conga; auto.
        destruct HC3 as [? []]; split; [|split]; Cong.
        }
      apply conga_comm, l11_13 with B b; auto.
      apply cong3_conga; auto.
      destruct HC3 as [? []]; split; [|split]; Cong.
      }
    destruct (l11_50_2 C A HC c a Hc); Cong.
    - intro H; apply HNC1; ColR.
    - keep HNC1 HC3 HAB HAC HNC2 Hab Hac HC4 HPerp1 HAHC HBHC HC5 HPerp2 HaHc
           HbHc HCA. apply l11_16; try solve [assert_diffs; auto].
      + cut (perpendicular A HC HC C); [Perp|].
        apply perp_col4 with A B HC C; Col; Perp; assert_diffs; auto.
      + cut (perpendicular a Hc Hc c); [Perp|].
        apply perp_col4 with a b Hc c; Col; Perp; assert_diffs; auto.
    - destruct HC3 as [? []]; Cong.
  }
apply rect_cong in HR1.
apply rect_cong in HR2.
apply rect_cong in HR3.
apply rect_cong in HR4; spliter; CongR.
Qed.

Theorem B6_1 A B C : ~ collinear A B C -> EqT A B C B C A.
Proof.
intro HNC.
destruct (Circumscribed_rectangle_exists A B C) as [D [K HF1]];
[assert_diffs; auto|].
destruct (Circumscribed_rectangle_exists B C A) as [d [k HF2]];
[assert_diffs; auto|].
exists D, K, d, k; split; [assumption|split; [assumption|]].
(* This simplifies the paper's proof of Theorem 6.1.  The paper builds Fig. 12
   from a congruent copy A' B C' of the triangle and shows that the diagonals
   E B and B G are aligned; that last step re-proves the converse direction of
   Lemma 5.2 (B5_2_1_2).  Applying Lemma 5.2 directly, it is enough to show
   AB : BC = Cd : BD, and the copy A' B C' is no longer needed: the right
   triangles B D C and B k A play the role of the triangles C D B and A' F B
   of the paper. *)
destruct (FCR_ncol__os A B C D K) as [HOS1 _]; auto.
destruct (FCR_ncol__os B C A d k) as [_ HOS2]; [Col|auto|].
destruct (FCR_ncol__rect_diffs A B C D K HNC HF1) as [HR1 [HBD [HDK HKA]]].
destruct (FCR_ncol__rect_diffs B C A d k ltac:(Col) HF2)
  as [HR2 [HCd [Hdk HkB]]].
destruct HF1 as [_ HC1]; destruct HF2 as [_ HC2].
assert_diffs.
apply B5_2_1_2; [assumption..|].
assert (HC3 : congruent B k C d)
  by (apply rect_cong in HR2; spliter; Cong).
assert (HP1 : rightAngle A B D) by (apply rect_per2 with K; auto).
assert (HP2 : rightAngle C B k) by (apply rect_per1 with d; auto).
assert (HE : C = D <-> A = k).
  {
  split; intro HE; [subst D|subst k].
  - apply l6_21 with B k d k; Col.
    + apply per_not_col; [intro; subst; auto..|apply rect_per4 with C; auto].
    + cut (collinear k A B); [Col|apply cop_per2__col with C; Perp].
      assert (HCop := rectangle__coplanar B C d k HR2); CopR.
  - apply l6_21 with B D K D; Col.
    + apply per_not_col; [intro; subst; auto..|apply rect_per3 with A; auto].
    + cut (collinear D C B); [Col|apply cop_per2__col with A; Perp].
      assert (HCop := rectangle__coplanar A B D K HR1); CopR.
  }
elim (eq_dec_points C D); [intro HCD|intro HCD].
- assert (A = k) by tauto; treat_equalities.
  apply EqF_cong with A B B C A B B C; Cong.
  exists B, A, C, B, A, C; do 4 (split; Cong).
  apply EqRT_BAC_BAC; auto.
- assert (HAk : A <> k) by tauto.
  assert (HP3 : rightAngle B D C)
    by (apply per_col with K; Col; apply rect_per3 with A; auto).
  assert (HP4 : rightAngle B k A)
    by (apply per_col with d; Col; apply rect_per4 with C; auto).
  assert (HCA : congruentAngles D B C k B A).
    {
    apply (l11_22 D B C A k B A C); split; [right; split; Side|split].
    - apply l11_16; Perp.
    - apply conga_pseudo_refl; auto.
    }
  assert (HEQF : EqF B D B C B k B A).
    {
    apply CongA2__EqF; [|apply l11_16; Perp; auto|auto].
    apply per_not_col; auto.
    }
  apply interchange_theorem, EqF_abcd_badc, EqF_sym in HEQF.
  apply EqF_cong with B A B C B k B D; Cong.
Qed.

(* B6_2 *)
Lemma Cong_3__EqT A B C a b c :
  ~ collinear A B C -> congruentTriangles A B C a b c -> EqT A B C a b c.
Proof.
intros HNCol HCong3; apply not_col_distincts in HNCol.
destruct HNCol as [HNCol [HNAB [HNBC HNAC ]]]; assert_diffs.
assert (HNCol2 : ~ collinear a b c)
  by (intro; assert (HC : collinear A B C)
    by (apply l4_13 with a b c; Cong); Col).
assert (H1 : exists D K : Tpoint, First_circumscribed_rectangle A B C D K)
  by (apply Circumscribed_rectangle_exists; auto).
assert (H2 : exists D K : Tpoint, First_circumscribed_rectangle a b c D K)
  by (apply Circumscribed_rectangle_exists; assert_diffs; auto).
destruct H1 as [D [K H]]; destruct H2 as [d [k H2]].
destruct (FCR_ncol__rect_diffs A B C D K HNCol H) as [HR [HNBD _]].
assert (HC : collinear C D K) by (destruct H; auto).
destruct (FCR_ncol__rect_diffs a b c d k HNCol2 H2) as [HR2 [HNbd _]].
assert (HC2 : collinear c d k) by (destruct H2; auto).
exists D, K, d, k.
split; auto.
split; auto.
apply B5_5; auto.
destruct HCong3; spliter; auto.
apply Cong_3_same_height with A C K a c k; auto.
Qed.

(* B6_3_1 *)
Lemma EqT_ABC_BAC A B C : ~ collinear A B C -> EqT A B C B A C.
Proof.
intro HNCol; apply not_col_distincts in HNCol.
destruct HNCol as [HNCol [HNAB [HNBC HNAC ]]]; assert_diffs.
assert (H : exists D K : Tpoint, First_circumscribed_rectangle A B C D K)
  by (apply Circumscribed_rectangle_exists; auto).
destruct H as [D [K H]].
destruct (FCR_ncol__rect_diffs A B C D K HNCol H) as [HR [HNBD _]].
assert (HC : collinear C D K) by (destruct H; auto).
exists D, K, K, D.
split; auto.
split; unfold First_circumscribed_rectangle.
apply rect_comm2, rect__rectNS in HR; split; auto;  Col.
apply EqR_perm; auto.
Qed.

Lemma B6_3 A B C : ~ collinear A B C ->
  EqT A B C B C A /\ EqT A B C B A C /\ EqT A B C C A B /\
  EqT A B C A C B /\ EqT A B C C B A .
Proof.
intro HNcol.
assert (H1 : EqT A B C B C A) by (apply B6_1; auto).
assert (H2 : EqT A B C B A C) by (apply EqT_ABC_BAC; auto).
do 2 (split; auto).
split.
apply EqT_trans with B C A; auto; apply B6_1; Col.
split.
apply EqT_trans with B A C; auto; apply B6_1; Col.
apply EqT_trans with B C A; auto; apply EqT_ABC_BAC; Col.
Qed.

Lemma B6_4 A B C D : A <> B -> B <> C -> betweenNonStrict A B C ->
  ~ EqT C A D B A D.
Proof.
intros HNAB HNBC HBet HEQT.
unfold EqT in HEQT.
destruct HEQT as [G [K [g [k [H1 [H2 H3]]]]]].
destruct H1; destruct H2.
assert (HNP : C <> A /\ A <> G /\ B <> A /\ A <> g)
 by (apply EqR_diffs with K k; auto); spliter.
assert (HR1 : rectangle A G K C) by (apply rect_permut, rectNS__rect; auto).
assert (HR2 : rectangle A g k B) by (apply rect_permut, rectNS__rect; auto).
assert (HNGK : G <> K)
  by (intro; treat_equalities; apply degenerated_rect_eq in HR1; auto).
assert (HNgk : g <> k).
  {
  intro H8; treat_equalities;
  apply rectNS_permut in H1; apply degenerated_rectNS_eq in H1; auto.
  }
assert (HEQR : EqR A G K C C A G K) by (apply EqR_perm; auto).
assert (HEQR2 : EqR B A g k A g k B)
  by (apply EqR_perm; auto; apply rectNS__rect; auto).
assert (HEQR3 : EqR A G K C A g k B)
  by (apply EqR_trans with C A G K; auto; apply EqR_trans with B A g k; auto).
assert (HPar1 : parallel B A g k)
  by (apply rectNS_plg in H1; apply plg_par_1 in H1; auto).
assert (HPar2 : parallel A C K G)
  by (apply rectNS_plg in H; apply plg_par_1 in H; Par).
assert (HPar3 : parallel A B K G)
  by (apply bet_col in HBet; auto; apply par_col_par_2 with C; auto; Col).
assert (HPerp1: perpendicular A g A B)
  by (apply rectNS_per2 in H1; apply perp_left_comm;
      apply per_perp; auto; Perp).
assert (HPerp2: perpendicular A G A B).
  {
  apply perp_col1 with C; auto; apply bet_col in HBet; Col.
  apply rectNS_per2 in H; apply perp_left_comm; apply per_perp; auto; Perp.
  }
assert (HPar4 : parallel K G k g) by (apply par_trans with A B; Par).
assert (HP : collinear K G g /\ collinear K G k)
  by (apply not_strict_par with D; Par; Col).
destruct HP.
assert (HCop1 : Coplanar A B G g).
  {
  apply par__coplanar in HPar3.
  apply col_cop__cop with K; auto; Col; Cop.
  }
assert (HCol1 : collinear A G g) by (apply cop_perp2__col with A B; auto).
assert(HNgK : K <> g).
  {
  intro H10; treat_equalities.
  assert (HPF : parallelogramFlat C A G K).
  do 3 (apply plgf_permut); apply plg_col_plgf; auto.
  apply rectNS_plg in H; apply plg_permut in H; auto.
  assert (HP : C = K /\ A = G \/ C = A /\ K = G)
    by (apply plgf_rectNS_id; auto).
  destruct HP as [[]|[]]; auto.
  }
assert (HCol3 : collinear K g k) by (apply col_transitivity_1 with G; Col).
assert (HGg : G = g).
  {
  apply per2_col_eq with K A; auto; Col.
  apply rectNS_per3 in H; Perp.
  apply rectNS_per3 in H1.
  apply l8_2.
  apply per_col with k; Col.
  }
assert (HCong1 : congruent A G A g) by (treat_equalities; Cong).
apply B5_5 in HEQR3; auto.
apply rectNS_plg in H; apply rectNS_plg in H1.
apply plg_cong_1 in H.
apply plg_cong_1 in H1.
assert (HCong2 : congruent A C A B).
  {
  apply cong_transitivity with G K; Cong;
  apply cong_transitivity with g k; Cong.
  }
assert (HBC : B = C).
apply between_cong with A; auto; Cong.
auto.
Qed.

Lemma B6_5 A B C E F :
  ~ collinear A B C -> E <> A -> F <> C -> betweenNonStrict B E A ->
  betweenNonStrict B F C ->
  ~ EqT A B C E B F.
Proof.
intros HNCol1 HNAE HNFC HB1 HB2 HEQT.
assert (HNCol2 : ~ collinear E B F)
  by (destruct (EqT_not_col A B C E B F); auto).
assert (HEQT2 : EqT B C A B F E).
  {
  apply EqT_trans with A B C; [apply B6_3; Col|];
  apply EqT_trans with E B F; auto; apply B6_3; Col.
  }
destruct HEQT2 as [D [K [d [k [[HRN1 HCol1] [[HRN2 HCol2] HEQR]]]]]].
assert (HBF : B <> F) by (intro; subst; apply HNCol2; Col).
assert (HCD : C <> D).
  {
  intro; treat_equalities.
  apply degenerated_rectNS_eq in HRN1; treat_equalities; Col.
  }
assert (HFd : F <> d).
  {
  intro; treat_equalities.
  apply degenerated_rectNS_eq in HRN2; treat_equalities; Col.
  }
apply (B5_6 B C D K B F d k);
[apply rectNS__rect; assert_diffs; auto|apply rectNS__rect; auto|
 apply bet__lt1213; auto| |assumption].
destruct (rect_cut_exists B C D K F) as [Q [HB3 [HR1 HR2]]];
[apply rectNS__rect; assert_diffs; auto|auto..|].
assert (HFQ : F <> Q).
  {
  intro H3; treat_equalities;
  apply rect_permut, rect_permut, degenerated_rect_eq in HR2; auto.
  }
assert (HPar1 : parallel B C K D).
  {
  apply rectNS_plg, plg_par in HRN1;
  [spliter; Par|assert_diffs; auto..].
  }
assert (Hdk : d <> k)
  by (intro; treat_equalities; apply rectNS_permut,
      degenerated_rectNS_eq in HRN2;
      treat_equalities; Col).
assert (HPar2 : parallel B C d k).
  {
  apply par_col4__par with B F d k; Col; [assert_diffs; auto|].
  apply rectNS_plg, plg_par in HRN2; [spliter; Par|auto..].
  }
assert (HNP : ~ parallel F Q B C).
  {
  intro HF; apply (not_strict_par _ _ _ _ F) in HF; [spliter|Col..].
  apply (per_not_col B F Q); auto; [apply rect_per2 with K; assumption|ColR].
  }
assert (HCol : collinear F Q d).
  {
  cut (collinear Q d F); [Col|apply cop_per2__col with B; [|auto|..]].
  - assert (HCop1 : Coplanar B C A Q).
      {
      destruct (FCR_ncol__cop B C A D K) as [HCop1 HCop2];
      [Col|split; assumption|].
      apply col_cop2__cop with K D; Col.
      intro H3; treat_equalities;
      apply rectNS_permut, degenerated_rectNS_eq in HRN1.
      treat_equalities; apply HNCol1; Col.
      }
    assert (HCop2 : Coplanar B F E d).
      {
      destruct (FCR_ncol__cop B F E d k);
      [Col|split; assumption|assumption].
      }
    apply coplanar_pseudo_trans with A B C; [Col|Cop|Cop| |Cop].
    apply coplanar_pseudo_trans with B F E; Col; Cop.
  - apply l8_2, rect_per2 with K; assumption.
  - apply l8_2, rectNS_per2 with k; assumption.
  }
assert (HP1 : Proj B F F Q B C).
  {
  split; [auto|split; [assert_diffs; auto|split; [auto|split; [Col|left]]]].
  right; repeat split; Col; assert_diffs; auto.
  }
assert (HP2 : Proj E d F Q B C).
  {
  split; [auto|split; [assert_diffs; auto|split; [auto|split; [Col|]]]].
  elim (eq_dec_points E d); [right; auto|intro HEd; left].
  apply par_col4__par with d k B C; Col; Par; assert_diffs; auto.
  }
assert (HP3 : Proj A Q F Q B C).
  {
  split; [auto|split; [assert_diffs; auto|split; [auto|split; [Col|]]]].
  elim (eq_dec_points A Q); [right; auto|intro HAQ; left].
  apply par_col4__par with K D B C; Col; Par; assert_diffs; auto.
  }
apply cong2_lt__lt with F d F Q.
+ apply bet__lt1213;
  [|apply (project_preserves_bet F Q B C B E A F d Q); auto].
  intro H3; subst; apply HNAE.
  assert (HPar3 : parallel E A B C) by (apply (ker_par E A Q F Q B C); auto).
  apply (not_strict_par _ _ _ _ B) in HPar3;
  [spliter; exfalso; apply HNCol1; ColR|Col..].
+ Cong.
+ apply rect_cong in HR2; spliter; Cong.
Qed.

Definition Convex J K L M := exists E, betweenNonStrict J E L /\
  betweenNonStrict K E M.

Definition circumscribed_rectangle J K L M A B C D :=
  Convex J K L M /\
  (First_circumscribed_rectangle J L K A B /\
   First_circumscribed_rectangle J L M D C \/
   First_circumscribed_rectangle K M J A B /\
   First_circumscribed_rectangle K M L D C).

Lemma convex_ncol__ncol J K L M :
  Convex J K L M -> ~ collinear J L K \/ ~ collinear J L M ->
  ~ collinear K M J \/ ~ collinear K M L.
Proof.
intros HConvex HNCE.
assert (HNE : J <> L /\ K <> M); [|destruct HNE as [HJL HKM]].
  {
  destruct HConvex as [I []]; split; intro; treat_equalities;
  destruct HNCE as [HF|HF]; apply HF; Col.
  }
elim (col_dec K M J); [|Col]; elim (col_dec K M L); [|Col].
intros HC1 HC2; exfalso; cut (collinear J L K /\ collinear J L M);
[|split; ColR].
intros []; destruct HNCE; Col.
Qed.

Lemma circumscribed_rectangle__bet J K L M A B C D :
  ~ collinear J L K \/ ~ collinear J L M ->
  Convex J K L M ->
  First_circumscribed_rectangle J L K A B ->
  First_circumscribed_rectangle J L M D C ->
  betweenNonStrict A L D /\ betweenNonStrict B J C.
Proof.
cut (forall J K L M A B C D,
       ~ collinear J L K \/ ~ collinear J L M ->
       Convex J K L M ->
       First_circumscribed_rectangle J L K A B ->
       First_circumscribed_rectangle J L M D C ->
       betweenNonStrict A L D);
[intros H HNCE HC HR1 HR2; split; [apply (H J K L M A B C D); assumption|]|];
[apply (H L K J M B A D C);
 [destruct HNCE; [left|right]; Col|
  destruct HC as [I []]; exists I; split; Between|
  apply FCR_ABCDK_BACKD; assumption| apply FCR_ABCDK_BACKD; assumption]|].
clear J K L M A B C D; intros J K L M A B C D HNCE HC HF1 HF2.
assert (HJL : J <> L).
  {
  intro H; destruct HNCE as [HF|HNC]; [treat_equalities; Col|apply HNC].
  destruct HC as [I [HB1 HB2]]; treat_equalities; Col.
  }
elim (col_dec J K L); [intro HC4|intro HNC1].
  {
  destruct (FCR_Col__eq J L K A B); [assumption|Col|assumption|].
  treat_equalities; Between.
  }
elim (col_dec J L M); [intro HC4|intro HNC2].
  {
  destruct (FCR_Col__eq J L M D C); [assumption|Col|assumption|].
  treat_equalities; Between.
  }
destruct (FCR_ncol__cop J L K A B) as [HCop1 _]; [Col|assumption|].
destruct (FCR_ncol__cop J L M D C) as [HCop2 _]; [Col|assumption|].
destruct (FCR_ncol__os J L K A B) as [HOS1 _]; [Col|assumption|].
destruct (FCR_ncol__os J L M D C) as [HOS2 _]; [Col|assumption|].
destruct HF1 as [HR1 HC1]; destruct HF2 as [HR2 HC2].
assert (HC3 : collinear A D L).
  {
  apply cop_per2__col with J; [|assumption|
                               apply rectNS_per1 with B, rectNS_permut;
                               assumption|
                               apply rectNS_per1 with C, rectNS_permut;
                               assumption].
  assert (HCop3 : Coplanar J L K M)
    by (destruct HC as [I []]; exists I; left; split; Col).
  apply coplanar_pseudo_trans with J L K; try solve [Col|Cop].
  apply coplanar_pseudo_trans with J L M; Col; Cop.
  }
apply col_two_sides_bet with J; [Col|].
apply l9_8_2 with K; [apply l9_2, l9_8_2 with M|]; [|Side..].
split; [Col|split; [Col|]].
destruct HC as [I [HB1 HB2]]; exists I; split; [Col|Between].
Qed.

Lemma circumscribed_rectangle__rectangle J K L M A B C D :
  ~ collinear J L K \/ ~ collinear J L M ->
  circumscribed_rectangle J K L M A B C D ->
  rectangle A B C D.
Proof.
enough (HOLD : ~ collinear J L K \/ ~ collinear J L M ->
               circumscribed_rectangle J K L M A B C D ->
               A <> B /\ B <> C /\ rectangle A B C D)
  by (intros H1 H2; destruct (HOLD H1 H2) as [_ [_ HR]]; exact HR).
assert (H : forall J K L M A B C D,
              ~ collinear J L K \/ ~ collinear J L M ->
              Convex J K L M ->
              First_circumscribed_rectangle J L K A B ->
              First_circumscribed_rectangle J L M D C ->
              A <> B /\ B <> C /\ rectangle A B C D).
  {
  clear J K L M A B C D; intros J K L M A B C D HNCE HConvex HR1 HR2.
  assert (HJL : J <> L)
    by (intro; subst; destruct HNCE as [HF|HF]; apply HF; Col).
  destruct (circumscribed_rectangle__bet J K L M A B C D) as [_ HB]; auto.
  destruct HR1 as [HR1 HC1]; destruct HR2 as [HR2 HC2].
  assert (HAB : A <> B).
    {
    intro H; treat_equalities.
    apply rectNS_permut, degenerated_rectNS_eq in HR1; treat_equalities; auto.
    }
  assert (HBC : B <> C).
    {
    intro H; treat_equalities.
    apply rectNS_permut, rectNS_permut, degenerated_rectNS_eq in HR1.
    apply rectNS_permut, rectNS_permut, degenerated_rectNS_eq in HR2.
    treat_equalities; destruct HNCE as [HF|HF]; apply HF; Col.
    }
  split; [assumption|split; [assumption|]].
  apply rectNS__rect; [|assumption..].
  apply extent_rectNS with J L; [assumption| |RectNS].
  RectNS.
  }
intros HNCE [HConvex [[HR1 HR2]|[HR1 HR2]]]; [apply (H J K L M); assumption|].
apply (H K J M L); [apply convex_ncol__ncol; assumption| |assumption..].
destruct HConvex as [I []]; exists I; split; Between.
Qed.

Lemma EqF_sum_deg X1 Y1 Z1 X2 Y2 Z2 U1 V1 U2 V2 :
  betweenNonStrict X1 Y1 Z1 -> betweenNonStrict X2 Y2 Z2 -> X1 <> Z1 ->
  X1 = Y1 /\ X2 = Y2 \/ EqF X1 Y1 U1 V1 X2 Y2 U2 V2 ->
  Y1 = Z1 /\ Y2 = Z2 \/ EqF Y1 Z1 U1 V1 Y2 Z2 U2 V2 ->
  EqF X1 Z1 U1 V1 X2 Z2 U2 V2.
Proof.
intros HB1 HB2 HD [[]|HE1] [[]|HE2]; subst; [contradiction|assumption..|].
apply EqF_sum with Y1 Y2; assumption.
Qed.

Lemma FCR2__EqF I Q P X Y X' Y' :
  ~ collinear I Q P ->
  First_circumscribed_rectangle I Q P X Y ->
  First_circumscribed_rectangle I P Q X' Y' ->
  EqF Q X P X' I P I Q.
Proof.
intros HNC HF1 HF2.
assert (HE : EqR I Q X Y I P X' Y').
  {
  apply (EqT_FCR__EqR I Q P I P Q);
  [assert_diffs; auto|assert_diffs; auto| |assumption|assumption].
  destruct (B6_3 I Q P HNC) as [_ [_ [_ [HE _]]]]; exact HE.
  }
assert (HNC2 : ~ collinear I P Q) by Col.
apply (B5_2_1 _ _ _ _ _ _ _ _ (FCR_ncol__rect _ _ _ _ _ HNC HF1)
                             (FCR_ncol__rect _ _ _ _ _ HNC2 HF2)) in HE.
apply EqF_sym, EqF_abcd_badc; assumption.
Qed.

Lemma quarter__EqF J L K M I a b A B :
  betweenNonStrict J I L -> betweenNonStrict K I M -> ~ collinear I J K ->
  First_circumscribed_rectangle J L K a b ->
  First_circumscribed_rectangle K M J A B ->
  EqF J b K B I K I J.
Proof.
intros HB1 HB2 HNC HF1 HF2; assert_diffs.
assert (HJL : J <> L) by (intro; treat_equalities; apply HNC; Col).
assert (HKM : K <> M) by (intro; treat_equalities; apply HNC; Col).
assert (HNC1 : ~ collinear J L K) by (intro; apply HNC; ColR).
assert (HNC2 : ~ collinear K M J) by (intro; apply HNC; ColR).
destruct (FCR_ncol__rect_diffs J L K a b HNC1 HF1) as [HR1 [HLa [Hab _]]].
destruct (FCR_ncol__rect_diffs K M J A B HNC2 HF2) as [HR2 [HMA [HAB _]]].
destruct HF1 as [_ HC1]; destruct HF2 as [_ HC2].
destruct (rect_cut_exists' J L a b I) as [Q0 [HC3 HR3]]; [auto..|].
destruct (rect_cut_exists' K M A B I) as [Q1 [HC4 HR4]]; [auto..|].
apply (FCR2__EqF I J K b Q0 B Q1); [assumption|split..].
- apply rect__rectNS, rect_comm2; assumption.
- ColR.
- apply rect__rectNS, rect_comm2; assumption.
- ColR.
Qed.

Lemma circumscribed_rectangle_EqR_same J K L M A B C D a b c d :
  ~ collinear J L K \/ ~ collinear J L M -> Convex J K L M -> J <> L ->
  First_circumscribed_rectangle J L K A B ->
  First_circumscribed_rectangle J L M D C ->
  First_circumscribed_rectangle J L K a b ->
  First_circumscribed_rectangle J L M d c ->
  EqR A B C D a b c d.
Proof.
intros HNCE HConvex HJL HR1 HR2 HR3 HR4.
destruct (Circumscribed_rectangle_unique J L K A B a b HJL HR1 HR3).
destruct (Circumscribed_rectangle_unique J L M D C d c HJL HR2 HR4).
subst a b c d; apply EqR_refl.
apply (circumscribed_rectangle__rectangle J K L M A B C D HNCE).
split; [exact HConvex|left; split; assumption].
Qed.

Lemma circumscribed_rectangle_EqR_diag J K L M A B C D a b c d :
  ~ collinear J L K \/ ~ collinear J L M ->
  ~ collinear K M J \/ ~ collinear K M L ->
  First_circumscribed_rectangle K M J A B ->
  First_circumscribed_rectangle K M L D C ->
  Convex J K L M -> J <> L -> K <> M ->
  First_circumscribed_rectangle J L K a b ->
  First_circumscribed_rectangle J L M d c ->
  EqR A B C D a b c d.
Proof.
intros HNCE1 HNCE2 HR1 HR2 HConvex HJL HKM HR3 HR4.
assert (HRect1 : rectangle A B C D)
  by (apply (circumscribed_rectangle__rectangle J K L M A B C D);
      [assumption|split; [assumption|right; split; assumption]]).
destruct (rectangle_diffs _ _ _ _ HRect1) as [HAB [_ [_ [HBC _]]]].
assert (HRect2 : rectangle a b c d)
  by (apply (circumscribed_rectangle__rectangle J K L M a b c d);
      [assumption|split; [assumption|left; split; assumption]]).
destruct (rectangle_diffs _ _ _ _ HRect2) as [Hab [_ [_ [Hbc _]]]].
destruct (circumscribed_rectangle__bet J K L M a b c d) as [_ HB1];
[assumption..|destruct HConvex as [I [HB3 HB4]]].
destruct (circumscribed_rectangle__bet K J M L A B C D) as [_ HB2];
  [assumption|exists I; split; Between|assumption..|].
assert (HNC : forall P Q, collinear J L Q -> collinear K M P -> P <> I ->
                        Q <> I -> ~ collinear I Q P).
  {
  intros P Q HC1 HC2 HPI HQI HC3.
  destruct HNCE1 as [HF|HF]; apply HF; ColR.
  }
assert (HC : congruent J L a b /\ congruent L a b J /\ congruent L d J c /\
             congruent K M A B /\ congruent M A B K /\ congruent M D K C).
  {
  destruct HR1 as [HR1 _]; destruct HR2 as [HR2 _].
  destruct HR3 as [HR3 _]; destruct HR4 as [HR4 _].
  apply rectNS_cong in HR1.
  apply rectNS_cong in HR2.
  apply rectNS_cong in HR3.
  apply rectNS_cong in HR4; spliter; repeat split; Cong.
  }
destruct HC as [HC1 [HC2 [HC3 [HC4 [HC5 HC6]]]]].
apply B5_2_1; [assumption..|].
apply EqF_sym, EqF_abcd_badc, EqF_cong with B C b c J L K M; Cong.
apply (EqF_sum_deg B K C J I L); [assumption..| |].
- destruct (eq_dec_points J I) as [|HJI]; [left; subst|right].
    {
    destruct (FCR_Col__eq K M I A B); [assumption|Col|assumption|auto].
    }
  apply EqF_abcd_badc, (EqF_sum_deg b J c K I M); [assumption..| |].
  + destruct (eq_dec_points K I) as [|HKI]; [left; subst|right].
      {
      destruct (FCR_Col__eq J L I a b); [assumption|Col|assumption|auto].
      }
    apply EqF_cong with J b K B I K I J; [|Cong..].
    apply (quarter__EqF J L K M I a b A B);
    [Between|Between|apply HNC; Col|
     first [assumption|apply FCR_ABCDK_BACKD; assumption]..].
  + destruct (eq_dec_points M I) as [|HMI]; [left; subst|right].
      {
      destruct (FCR_Col__eq J L I d c); [assumption|Col|assumption|auto].
      }
    apply EqF_cong with J c M A I M I J; [|Cong..].
    apply (quarter__EqF J L M K I d c B A);
    [Between|Between|apply HNC; Col|
     first [assumption|apply FCR_ABCDK_BACKD; assumption]..].
- destruct (eq_dec_points L I) as [|HLI]; [left; subst|right].
    {
    destruct (FCR_Col__eq K M I D C); [assumption|Col|assumption|auto].
    }
  apply EqF_abcd_badc, (EqF_sum_deg b J c K I M); [assumption..| |].
  + destruct (eq_dec_points K I) as [|HKI]; [left; subst|right].
      {
      destruct (FCR_Col__eq J L I a b); [assumption|Col|assumption|auto].
      }
    apply EqF_cong with L a K C I K I L; [|Cong..].
    apply (quarter__EqF L J K M I b a D C);
    [Between|Between|apply HNC; Col|
     first [assumption|apply FCR_ABCDK_BACKD; assumption]..].
  + destruct (eq_dec_points M I) as [|HMI]; [left; subst|right].
      {
      destruct (FCR_Col__eq J L I d c); [assumption|Col|assumption|auto].
      }
    apply EqF_cong with L d M D I M I L; [|Cong..].
    apply (quarter__EqF L J M K I c d C D);
    [Between|Between|apply HNC; Col|
     first [assumption|apply FCR_ABCDK_BACKD; assumption]..].
Qed.

Lemma circumscribed_rectangle_EqR J K L M A B C D a b c d :
  ~ collinear J L K \/ ~ collinear J L M ->
  circumscribed_rectangle J K L M A B C D ->
  circumscribed_rectangle J K L M a b c d ->
  EqR A B C D a b c d.
Proof.
intros HNCE1 HR1 HR2.
assert (HConvex1 : Convex J K L M) by (destruct HR1 as [HC _]; assumption).
assert (HConvex2 : Convex K J M L)
  by (destruct HConvex1 as [I []]; exists I; split; Between).
assert (HNE : J <> L /\ K <> M); [|destruct HNE as [HJL HKM]].
  {
  destruct HConvex1 as [I []]; split; intro; treat_equalities;
  destruct HNCE1 as [HF|HF]; apply HF; Col.
  }
assert (HNCE2 : ~ collinear K M J \/ ~ collinear K M L)
  by (apply convex_ncol__ncol; assumption).
destruct HR1 as [_ [[HF1 HF2]|[HF1 HF2]]];
destruct HR2 as [_ [[HF3 HF4]|[HF3 HF4]]].
- apply (circumscribed_rectangle_EqR_same J K L M); assumption.
- apply (circumscribed_rectangle_EqR_diag K J M L); assumption.
- apply (circumscribed_rectangle_EqR_diag J K L M); assumption.
- apply (circumscribed_rectangle_EqR_same K J M L); assumption.
Qed.

Definition EqQ J K L M j k l m :=
  exists A B C D a b c d,
    circumscribed_rectangle J K L M A B C D /\
    circumscribed_rectangle j k l m a b c d /\
    EqR A B C D a b c d.

Lemma EqQ_sym J K L M j k l m :
  EqQ J K L M j k l m <-> EqQ j k l m J K L M.
Proof.
split.
- intro HEqQ.
  destruct HEqQ as [A [B [ C [D [a [b [c [d H]]]]]]]]; spliter.
  exists a, b, c, d, A, B, C, D; do 2 (split; auto); apply EqR_sym; auto.
- intro HEqQ.
  destruct HEqQ as [A [B [ C [D [a [b [c [d H]]]]]]]]; spliter.
  exists a, b, c, d, A, B, C, D; do 2 (split; auto); apply EqR_sym; auto.
Qed.

Lemma convex_ncol2_FCR2__rect A B C D F G I H :
  Convex A B C D -> ~ collinear A B C -> ~ collinear A C D ->
  First_circumscribed_rectangle A C D F G ->
  First_circumscribed_rectangle A C B I H ->
  rectangle I H G F.
Proof.
intros HCV HNC1 HNC2 H1 H2.
cut (I <> H /\ H <> G /\ rectangle I H G F); [intros [_ [_ HR]]; exact HR|].
destruct HCV as [E [HB1 HB2]].
assert (HCV : Convex A B C D) by (exists E; auto).
apply not_col_distincts in HNC1; apply not_col_distincts in HNC2.
destruct HNC1 as [HNC1 [HNAC [HNBC HNAB]]];
destruct HNC2 as [HNC2 [_ [HNCD HNAD]]].
destruct (FCR_ncol__rect_diffs A C D F G HNC2 H1) as [HR1 [HNCF _]].
destruct (FCR_ncol__rect_diffs A C B I H ltac:(Col) H2) as [HR2 [HNCI _]].
assert (HC1 : collinear D F G) by (destruct H1; auto).
assert (HC2 : collinear B I H) by (destruct H2; auto).
assert (HNIH :  I <> H).
  {
  intro H0; treat_equalities; apply rect_permut in HR2.
  apply degenerated_rect_eq in HR2; auto.
  }
assert (HNCol : ~ collinear G A C)
  by (destruct (FCR_ncol__ncol A C D F G); Col).
assert (HNCol2 : ~ collinear A C I)
  by (destruct (FCR_ncol__ncol A C B I H); Col).
assert (HPS1 : parallelogramNdg F G A C).
  {
  do 2 (apply rect_permut in HR1); apply Rectangle_Parallelogram in HR1.
  apply ncol234_plg__plgs; auto.
  }
assert (HPS2 : parallelogramNdg H A C I).
  {
  do 3 (apply rect_permut in HR2) ;apply Rectangle_Parallelogram in HR2.
  apply ncol234_plg__plgs; auto.
  }
apply plgs_permut in HPS2.
assert (HP : parallelogram F G H I) by (apply plgs_pseudo_trans with A C; auto).
assert (HPerp1 : rightAngle I C A) by (apply rect_per2 in HR2; Perp).
assert (HPerp2 : rightAngle F C A) by (apply rect_per2 in HR1; Perp).
assert (HCop1 : Coplanar A F I C).
  {
  apply coplanar_pseudo_trans with A C D; Cop.
  - elim (eq_dec_points D F); [intro; treat_equalities; Cop|intro HDF].
    cut (parallel A C D F); [Cop|destruct H1 as [_ H1]].
    apply par_col4__par with A C F G; Col.
    apply rect_par in HR1; spliter; Par.
  - keep HNC1 HNAC HNBC HNAB HNC2 HNCD HNAD HCV
         H2 HR2 HC2 HNIH HNCI HNCol2 HPS2 HPerp1.
    apply coplanar_pseudo_trans with A C B; Col; Cop.
    + destruct HCV as [M []].
      elim (eq_dec_points B M); [intro; treat_equalities; Cop|intro HBM].
      apply col_cop__cop with M; Col; Cop.
    + elim (eq_dec_points B I); [intro; treat_equalities; Cop|intro HBI].
      cut (parallel A C B I); [Cop|destruct H2 as [_ H2]].
      apply par_col4__par with A C H I; Col.
      apply rect_par in HR2; spliter; Par.
  }
assert (HC3 : collinear F I C) by (apply cop_per2__col with A; auto).
assert (HPerp3 : rightAngle G F C) by (apply rect_per3 in HR1; Perp).
assert (HPerp4 : rightAngle G F I) by (apply per_col with C; Col).
assert (HR3 : rectangleNonStrict F G H I)
  by (unfold rectangleNonStrict; apply plg_per_rect1_aux;
  [assumption|apply l8_2; assumption]).
apply rectNS_comm2 in HR3; do 2 (apply rectNS_permut in HR3).
assert (HNBD : B <> D) by (intro; treat_equalities; apply bet_col in HB1; Col).
assert (HNGH :  H <> G).
  {
  intro H0; treat_equalities.
  apply degenerated_rectNS_eq in HR3; treat_equalities.
  assert (HCol : collinear H B D) by (apply col_transitivity_1 with I; Col).
  assert (HCol2 : collinear I B D) by (apply col_transitivity_1 with H; Col).
  assert (HPar : parallel A C I H)
    by (apply Rectangle_Parallelogram in HR1; apply plg_par_1 in HR1; auto).
  assert (HPar2 : parallel A C B D).
    {
    elim (eq_dec_points H B).
    +intro H0; apply par_col_par with I; Col; treat_equalities; Par.
    +intro H0.
     elim (eq_dec_points I B).
     -intro H3; treat_equalities; apply par_col_par with H; Col.
     -intro H3.
      apply par_col_par with I; Col.
      apply par_right_comm.
      apply par_col_par with H; Col.
    }
  apply bet_col in HB1; apply bet_col in HB2.
  assert (HCol3 : collinear A C B) by (apply not_strict_par1 with D E; Col).
  Col.
  }
split; [assumption|split; [assumption|apply rectNS__rect; assumption]].
Qed.

Lemma EqQ_abcd_bcda_adcb A B C D :
  Convex A B C D -> ~ collinear A B C \/ ~ collinear A C D ->
  EqQ A B C D B C D A /\ EqQ A B C D A D C B.
Proof.
intros HCV HNC.
assert (HCV2 : Convex B C D A) by (destruct HCV as [E []]; exists E; Between).
assert (HCV3 : Convex A D C B) by (destruct HCV as [E []]; exists E; Between).
assert (HAC : A <> C) by (destruct HNC; assert_diffs; auto).
destruct (col_dec A B C) as [HC1|HNC1];
[|destruct (col_dec A C D) as [HC2|HNC2]].
- destruct HNC as [|HNC2]; [contradiction|].
  destruct (Circumscribed_rectangle_exists A C D) as [F [G HF]];
  [assert_diffs; auto|].
  destruct (FCR_ncol__diffs A C D F G) as [HCF [HFG HGA]]; Col.
  assert (HB : First_circumscribed_rectangle A C B C A)
    by (apply FCR_triv; Col; assert_diffs; auto).
  assert (HR : rectangle C A G F)
    by (apply rect_comm2; eapply FCR_ncol__rect; [|eassumption]; Col).
    assert (HRNS := rect__rectNS _ _ _ _ HR).
  split.
  + exists C, A, G, F, A, C, F, G; split; [split; auto|].
    split; [split; auto; right; split; apply FCR_ABCDK_BACKD; auto|].
    apply EqR_perm; auto.
  + exists C, A, G, F, F, G, A, C; split; [split; auto|].
    split; [split; auto|apply EqR_perm; auto].
- destruct (Circumscribed_rectangle_exists A C B) as [F [G HF]];
  [assert_diffs; auto|].
  destruct (FCR_ncol__diffs A C B F G) as [HCF [HFG HGA]]; Col.
  assert (HD : First_circumscribed_rectangle A C D C A)
    by (apply FCR_triv; Col; assert_diffs; auto).
  assert (HR : rectangle F G A C)
    by (do 2 apply rect_permut; eapply FCR_ncol__rect; [|eassumption]; Col).
  assert (HRNS := rect__rectNS _ _ _ _ HR).
  split.
  + exists F, G, A, C, G, F, C, A; split; [split; auto|].
    split; [split; auto; right; split; apply FCR_ABCDK_BACKD; auto|].
    apply EqR_perm; auto.
  + exists F, G, A, C, C, A, G, F; split; [split; auto|].
    split; [split; auto|apply EqR_perm; auto].
- destruct (Circumscribed_rectangle_exists A C D) as [F [G H1]];
  [assert_diffs; auto|].
  destruct (Circumscribed_rectangle_exists A C B) as [I [H H2]];
  [assert_diffs; auto|].
  assert (HR : rectangle I H G F)
    by (apply (convex_ncol2_FCR2__rect A B C D F G I H); auto).
  destruct (rectangle_diffs _ _ _ _ HR) as [HIH [_ [_ [HHG _]]]].
  split.
  + exists I, H, G, F, H, I, F, G; split; [split; auto|].
    split; [split; auto; right; split; apply FCR_ABCDK_BACKD; auto|].
    apply EqR_perm; auto.
  + exists I, H, G, F, F, G, H, I; split; [split; auto|].
    split; [split; auto|apply EqR_perm; auto].
Qed.

Lemma EqQ_abcd_bcda A B C D :
  Convex A B C D -> ~ collinear A B C \/ ~ collinear A C D ->
  EqQ A B C D B C D A.
Proof. intros H H0; apply EqQ_abcd_bcda_adcb; auto. Qed.

Lemma EqQ_abcd_adcb A B C D :
  Convex A B C D -> ~ collinear A B C \/ ~ collinear A C D ->
    EqQ A B C D A D C B.
Proof. intros H H0; apply EqQ_abcd_bcda_adcb; auto. Qed.

Lemma EqQ_trans A B C D E F G H I J K L :
  EqQ A B C D E F G H ->
  EqQ E F G H I J K L ->
  EqQ A B C D I J K L.
Proof.
intros [a [b [c [d [e [f [g [h [HR1 [HR2 ER1]]]]]]]]]].
intros [m [n [o [p [i [j [k [l [HR3 [HR4 ER2]]]]]]]]]].
exists a, b, c, d, i, j, k, l; do 2 (split; [assumption|]).
apply EqR_trans with e f g h; auto; apply EqR_trans with m n o p; auto.
destruct (col_dec E F G) as [HC1|]; [destruct (col_dec E G H) as [HC2|]|].
- assert (Hd : e <> f /\ h <> g).
    {
    destruct ER1 as [_ [HR _]].
    destruct (rectangle_diffs _ _ _ _ HR) as [Hef' [_ [_ [_ [_ Hgh]]]]].
    split; [assumption|intro; apply Hgh; symmetry; assumption].
    }
  destruct Hd as [Hef Hhg].
  destruct HR2 as [HConvex [[HR2 HR5]|[HR2 HR5]]].
  + destruct (FCR_Col__eq' E G F e f); Col; treat_equalities.
    destruct (FCR_Col__eq' E G H h g); Col; treat_equalities.
    exfalso; destruct ER1 as [_ [HR _]]; rect_diffs; auto.
  + assert (HC3 : collinear E F H /\ collinear F G H).
      {
      destruct (eq_dec_points E G) as [|]; [treat_equalities|split; ColR].
      destruct HConvex as [M []]; treat_equalities; split; Col.
      }
    destruct HC3 as [HC3 HC4].
    destruct (FCR_Col__eq' F H E e f); Col; treat_equalities.
    destruct (FCR_Col__eq' F H G h g); Col; treat_equalities.
    exfalso; destruct ER1 as [_ [HR _]]; rect_diffs; auto.
- apply circumscribed_rectangle_EqR with E F G H; [Col|assumption..].
- apply circumscribed_rectangle_EqR with E F G H; [Col|assumption..].
Qed.

Lemma EqQ_perm J K L M :
  Convex J K L M -> ~ collinear J K M -> ~ collinear J L M ->
  EqQ J K L M K L M J /\ EqQ J K L M L M J K /\
  EqQ J K L M M J K L /\ EqQ J K L M J M L K /\
  EqQ J K L M M L K J /\ EqQ J K L M L K J M /\
  EqQ J K L M K J M L.
Proof.
intros HC1 HNC1 HNC2.
assert (HE : exists E, betweenNonStrict J E L /\ betweenNonStrict K E M)
  by auto; destruct HE as [E [HB1 HB2]].
assert (HC2 : Convex K L M J) by (exists E; split; Between).
assert (HC3 : Convex L M J K) by (exists E; split; Between).
assert (HC4 : Convex J M L K) by (exists E; split; Between).
split; [apply EqQ_abcd_bcda; auto|].
split; [apply EqQ_trans with K L M J; auto; apply EqQ_abcd_bcda; Col|].
split.
apply EqQ_trans with K L M J; auto; [apply EqQ_abcd_bcda; auto|].
apply EqQ_trans with L M J K; auto; apply EqQ_abcd_bcda; Col.
split; [apply EqQ_abcd_adcb; auto|].
split.
apply EqQ_trans with J M L K; auto; [apply EqQ_abcd_adcb; auto|];
apply EqQ_abcd_bcda; Col.
split.
apply EqQ_trans with K L M J; auto; [apply EqQ_abcd_bcda; auto|].
apply EqQ_trans with L M J K; auto; [apply EqQ_abcd_bcda; Col|];
apply EqQ_abcd_adcb; Col.
apply EqQ_trans with K L M J; auto; [apply EqQ_abcd_bcda; Col|];
apply EqQ_abcd_adcb; Col.
Qed.

(* 7.4 *)
Lemma EqF_half A B C D M N :
  A <> B -> C <> D -> midpoint M A B -> midpoint N C D -> EqF A B C D A M C N.
Proof.
intros HAB HCD HM1 HM2.
destruct two_distinct_points as [O [X0 HOX0]].
destruct (perp_exists O O X0 HOX0) as [Y0 HP].
assert (HOY0 : O <> Y0) by (assert_diffs; auto).
destruct (segment_construction_3 O X0 A B) as [X [HO1 HC1]]; auto.
destruct (segment_construction_3 O Y0 C D) as [Y [HO2 HC2]]; auto.
destruct (midpoint_existence O X) as [X' HM3].
destruct (midpoint_existence O Y) as [Y' HM4].
assert (HOX : O <> X) by (assert_diffs; auto).
assert (HOY : O <> Y) by (assert_diffs; auto).
exists O, X, Y, O, X', Y'; split; [Cong|split; [Cong|split]].
- apply cong_cong_half_1 with X B; Cong.
- split; [apply cong_cong_half_1 with Y D; Cong|].
  exists X', Y'; split; [Cong|split; [|split; [Cong|split; [|split]]]].
  + split; [auto|split; [intro; treat_equalities; auto|right; Between]].
  + split; [auto|split; [intro; treat_equalities; auto|right; Between]].
  + apply l8_14_2_1b_bis; Col.
    apply perp_col4 with O X0 O Y0; Col; Perp.
  + apply triangle_mid_par with O; [|Midpoint..].
    intro H; treat_equalities; apply out_col in HO1; apply out_col in HO2.
    destruct (perp_not_col2 _ _ _ _ HP) as [HNC|HNC]; apply HNC; ColR.
Qed.

Lemma rectangle_cut_in_halves A B C D P Q a b c d p q:
  midpoint P A B -> midpoint p a d ->
  midpoint Q C D -> midpoint q b c ->
  EqR A B C D a b c d ->
  EqR P Q C B a b q p.
Proof.
intros HM1 HM2 HM3 HM4 HR.
destruct (EqR_diffs A B C D a b c d HR) as [HAB [HBC [Hab Hbc]]].
assert (HR1 : rectangle A B C D) by (destruct HR as [HR1 _]; auto).
assert (HR2 : rectangle a b c d)
  by (destruct HR as [_ [HR2 _]]; auto).
assert (HR3 : rectangle P Q C B).
  {
  do 2 apply rect_permut; apply (rect_mid2__rect C B A D P Q); Midpoint.
  Rect.
  }
assert (HR4 : rectangle a b q p) by (apply (rect_mid2__rect a b c d); auto).
(* This simplifies the paper's proof of Lemma 7.4, which places the rectangles
   as in Fig. 13 and shows that the intersection of the two midlines lies on
   the diagonal.  By Lemma 5.2 (B5_2_1), it is enough to show
   PQ : ab = bq : QC, that is BC : ab = (bc/2) : (AB/2), which follows from
   AB : ab = bc : BC and x : y = (x/2) : (y/2) (EqF_half). *)
apply B5_2_1; [assumption..|].
apply B5_2_1 in HR; [|assumption..].
apply interchange_theorem, EqF_sym, EqF_abcd_badc in HR.
apply EqF_cong with B C a b b q Q C; Cong.
- apply EqF_trans with b c A B; [assumption|].
  apply EqF_cong with b c A B b q A P; [apply EqF_half; auto|Cong..].
  cut (congruent A P C Q); [Cong|].
  apply cong_cong_half_1 with B D; [assumption..|].
  apply rect_cong in HR1; spliter; Cong.
- apply rect_cong in HR3; spliter; Cong.
Qed.

Lemma EqT_Convex A B C D E F G H:
  Convex A C B D -> ~ collinear A B C -> ~ collinear A B D ->
  First_circumscribed_rectangle A B C E F ->
  First_circumscribed_rectangle A B D H G ->
  betweenNonStrict G A F /\ betweenNonStrict H B E.
Proof.
intros HCV HNC1 HNC2 HF1 HF2.
destruct (circumscribed_rectangle__bet A C B D E F G H);
[left; Col|assumption..|split; Between].
Qed.

(* 7.5 but not used *)
Lemma quadrilateral_cut_in_halves A B C D P Q S T :
  Convex S P T Q ->
  First_circumscribed_rectangle P Q S A D ->
  First_circumscribed_rectangle P Q T B C ->
  EqT P Q S P Q T ->
  EqR P Q A D P Q B C.
Proof.
intros HCV HF1 HF2 HEQT.
assert (HPQ : P <> Q)
  by (destruct (EqT_not_col P Q S P Q T HEQT); assert_diffs; auto).
apply (EqT_FCR__EqR P Q S P Q T); assumption.
Qed.

(* 7.6 *)
Lemma EqR_rect2__cong A C K L N M :
  rectangle A C K L -> rectangle A C N M -> EqR A C K L A C N M ->
  congruent L A A M.
Proof.
intros HR1 HR2 HEQR.
destruct (rect_distincts A C K L HR1) as [HAC [HCK _]].
destruct (rect_distincts A C N M HR2) as [_ [HCN _]].
assert (HKL : K <> L).
  {
  intro; treat_equalities; apply rect_permut in HR1.
  apply degenerated_rect_eq in HR1; auto.
  }
assert (HAL : A <> L).
  {
  intro; treat_equalities; do 2 apply rect_permut in HR1.
  apply degenerated_rect_eq in HR1; auto.
  }
cut (EqR  K L A C N M A C).
- intro HEQR4; apply B5_5 in HEQR4; Cong.
  + Rect.
  + Rect.
  + cut (congruent A C K L /\ congruent A C N M); [intros []; eCong|].
    apply Rectangle_Parallelogram in HR1, HR2.
    apply plg_cong in HR1, HR2; spliter; Cong.
- apply EqR_trans with A C K L; [|eapply EqR_trans; eauto];
  apply EqR_perm; auto; Rect.
Qed.

Lemma halves_of_equals A B C D a b c d :
  oppositeSides A C B D -> oppositeSides a c b d ->
  EqT A C B A C D -> EqT a c b a c d ->
  EqQ A B C D a b c d ->
  EqT A C B a c b.
Proof.
intros HTS1 HTS2 HE1 HE2 HEQ.
assert (HNC1 : ~ collinear A C B /\ ~ collinear A C D)
  by (apply EqT_not_col; auto).
assert (HNC3 : ~ collinear a c b /\ ~ collinear a c d)
  by (apply EqT_not_col; auto).
destruct HNC1 as [HNC1 HNC2].
destruct HNC3 as [HNC3 HNC4].
destruct HEQ as [G [H [I [J [g [h [i [j [HCR1 [HCR2 HEQR1]]]]]]]]]].
destruct HE1 as [K [L [N [M [HF1 [HF2 HEQR2]]]]]].
destruct HE2 as [k [l [n [m [HF3 [HF4 HEQR3]]]]]].
cut (EqR M L K N l k n m).
- assert (HP : A <> C /\ C <> K /\ A <> C /\ C <> N)
    by (apply EqR_diffs with L M; auto); spliter.
  assert (HP : a <> c /\ c <> k /\ a <> c /\ c <> n)
    by (apply EqR_diffs with l m; auto); spliter.
  assert (HR1 : rectangle A C K L)
    by (eapply FCR_ncol__rect; [|eassumption]; Col).
  assert (HR2 : rectangle A C N M)
    by (eapply FCR_ncol__rect; [|eassumption]; Col).
  assert (HR3 : rectangle a c k l)
    by (eapply FCR_ncol__rect; [|eassumption]; Col).
  assert (HR4 : rectangle a c n m)
    by (eapply FCR_ncol__rect; [|eassumption]; Col).
  assert (HCV1 : Convex A B C D) by (destruct HCR1; spliter; auto).
  assert (HCV2 : Convex a b c d) by (destruct HCR2; spliter; auto).
  assert (HB : betweenNonStrict M A L /\ betweenNonStrict N C K)
    by (apply EqT_Convex with B D; auto).
  assert (HB2 : betweenNonStrict m a l /\ betweenNonStrict n c k)
    by (apply EqT_Convex with b d; auto); spliter.
  assert (HCong1 : congruent N C C K) by (apply B5_5 in HEQR2; auto; Cong).
  assert (HM1 : midpoint C K N) by (unfold midpoint; split; Between; Cong).
  assert (HCong2 : congruent k c c n) by (apply B5_5 in HEQR3; auto; Cong).
  assert (HM2 : midpoint c k n) by (unfold midpoint; Between).
  assert (HCong3 : congruent L A A M)
    by (apply (EqR_rect2__cong A C K L N M); auto).
  assert (HM3 : midpoint A M L) by (unfold midpoint; split; Between; Cong).
  assert (HCong4 : congruent l a a m)
    by (apply (EqR_rect2__cong a c k l n m); auto).
  assert (HM4 : midpoint a l m) by (unfold midpoint; split; Between; Cong).
  intro HEQR4; assert (HEQR5 : EqR A C K L l k c a)
    by (apply rectangle_cut_in_halves with M N n m; auto).
  exists K, L, k, l; do 2 (split; auto).
  assert (HNlk : l <> k).
    {
    intro H12; treat_equalities;
    apply rect_permut in HR3; apply degenerated_rect_eq in HR3; auto.
    }
  assert (HR5 : rectangle l k c a)
    by (apply rect_comm2 in HR3; do 2 (apply rect_permut in HR3); auto).
  apply EqR_trans with l k c a; auto.
  apply EqR_perm; auto.
- assert (HCR3 : circumscribed_rectangle A B C D K L M N)
    by (split; [destruct HCR1|]; auto).
  apply (circumscribed_rectangle_EqR _ _ _ _ G H I J) in HCR3; auto.
  assert (HCR4 : circumscribed_rectangle a b c d k l m n)
    by (split; [destruct HCR2|]; auto).
  apply (circumscribed_rectangle_EqR _ _ _ _ g h i j) in HCR4; auto.
  cut (EqR K L M N k l m n).
  + intro HE; apply EqR_trans with K L M N; [|eapply EqR_trans; eauto].
    * destruct HE as [HR _]; apply EqR_perm; auto.
      do 3 apply rect_permut; Rect.
    * destruct HE as [_ [HR _]]; apply EqR_perm; auto.
  + apply (EqR_trans _ _ _ _ G H I J); [apply EqR_sym; auto|].
    apply (EqR_trans _ _ _ _ g h i j); auto.
Qed.

(* 7.7 *)
Lemma paste3 A B C D M a b c d m :
  EqT A B C a b c -> EqT A B D a b d ->
  betweenNonStrict C M D -> betweenNonStrict A M B ->
  betweenNonStrict c m d -> betweenNonStrict a m b ->
  EqQ A C B D a c b d.
Proof.
intros HEQT1 HEQT2 HB1 HB2 HB3 HB4.
assert (HCV1 : Convex A C B D) by (exists M; auto).
assert (HVC2 : Convex a c b d) by (exists m; auto).
assert (HNC : ~ collinear A B C /\ ~ collinear a b c)
  by (apply EqT_not_col; auto).
assert (HNC0 : ~ collinear A B D /\ ~ collinear a b d)
  by (apply EqT_not_col; auto).
destruct HNC as [HNC1 HNC2]; destruct HNC0 as [HNC3 HNC4].
destruct HEQT1 as [G [H [g [h [HF1 [HF2 HEQR1]]]]]].
destruct HEQT2 as [J [I [j [i [HF3 [HF4 HEQR2]]]]]].
assert (HP : A <> B /\ B <> G /\ a <> b /\ b <> g)
  by (apply EqR_diffs with H h; auto); spliter.
assert (HP : A <> B /\ B <> J /\ a <> b /\ b <> j)
  by (apply EqR_diffs with I i; auto); spliter.
assert (HR1 : rectangle A B G H)
  by (eapply FCR_ncol__rect; [|eassumption]; Col).
assert (HR2 : rectangle A B J I)
  by (eapply FCR_ncol__rect; [|eassumption]; Col).
assert (HR3 : rectangle a b g h)
  by (eapply FCR_ncol__rect; [|eassumption]; Col).
assert (HR4 : rectangle a b j i)
  by (eapply FCR_ncol__rect; [|eassumption]; Col).
assert (HNGH : G <> H).
  {
  intro; treat_equalities; apply rect_permut in HR1.
  apply degenerated_rect_eq in HR1; auto.
  }
assert (HNAH : H <> A).
  {
  intro; treat_equalities; do 2 (apply rect_permut in HR1).
  apply degenerated_rect_eq in HR1; auto.
  }
assert (HNAI : A <> I).
  {
  intro; treat_equalities; do 2 (apply rect_permut in HR2).
  apply degenerated_rect_eq in HR2; auto.
  }
assert (HR5 : rectangle G H A B) by (do 2 (apply rect_permut); auto).
assert (HR6 : rectangle B A I J) by (Rect).
assert (HEQR3 : EqR G H A B g h a b).
  {
  apply EqR_trans with A B G H; [apply EqR_perm; auto|].
  apply EqR_trans with a b g h; [auto|apply EqR_perm; auto].
  }
assert (HEQR4 : EqR B A I J b a i j).
apply EqR_trans with A B J I; [apply EqR_perm; auto|].
apply EqR_trans with a b j i; [auto|apply EqR_perm; auto].
assert (HB5 : betweenNonStrict I A H /\ betweenNonStrict J B G)
  by (apply EqT_Convex with C D; auto).
assert (HB6 : betweenNonStrict i a h /\ betweenNonStrict j b g)
  by (apply EqT_Convex with c d; auto); spliter.
assert (HEQR5 : EqR G H I J g h i j) by (apply B5_8 with A B a b; Between).
exists G, H, I, J, g, h, i, j; split; split; auto; split; auto.
Qed.

Lemma EqR__EqQ A B C D a b c d :
  EqR A B C D a b c d -> EqQ A B C D a b c d.
Proof.
intro HEQR.
assert (HP := HEQR); destruct HP as [HR1 [HR2 _]].
destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQR) as [HAB [HBC [Hab Hbc]]].
assert (HT1 : EqT A B D a b d).
  {
  exists C, D, c, d; split;
  [split; [auto|Col]|split; [split; [auto|Col]|auto]].
  }
assert (HT2 : EqT C D B c d b).
  {
  exists A, B, a, b; split; [split; [apply rect__rectNS; Rect|Col]|].
  split; [split; [apply rect__rectNS; Rect|Col]|].
  apply EqR_trans with A B C D; [apply EqR_sym, EqR_perm; auto|].
  apply EqR_trans with a b c d; [auto|apply EqR_perm; auto].
  }
destruct (EqT_not_col A B D a b d HT1) as [HNC1 HNC2].
destruct (EqT_not_col C D B c d b HT2) as [HNC3 HNC4].
assert (HT3 : EqT B D A b d a).
  {
  apply EqT_trans with A B D; [apply EqT_sym, B6_3; auto|].
  apply EqT_trans with a b d; [auto|apply B6_3; auto].
  }
assert (HT4 : EqT B D C b d c).
  {
  apply EqT_trans with C D B; [apply EqT_sym, B6_3; auto|].
  apply EqT_trans with c d b; [auto|apply B6_3; auto].
  }
destruct (plg_mid A B C D) as [M [HM1 HM2]];
[apply Rectangle_Parallelogram; auto|].
destruct (plg_mid a b c d) as [m [Hm1 Hm2]];
[apply Rectangle_Parallelogram; auto|].
assert (HQ : EqQ B A D C b a d c)
  by (apply paste3 with M m; Between).
assert (HNC5 : ~ collinear B A C).
  {
  intro H; apply (per_not_col A B C);
  [auto|auto|apply rect_per2 with D; auto|Col].
  }
assert (HNC6 : ~ collinear b a c).
  {
  intro H; apply (per_not_col a b c);
  [auto|auto|apply rect_per2 with d; auto|Col].
  }
apply EqQ_trans with B A D C.
  {
  apply EqQ_sym, EqQ_perm; Col.
  exists M; split; Between.
  }
apply EqQ_trans with b a d c; [auto|apply EqQ_perm; Col].
exists m; split; Between.
Qed.

Lemma B7_12 A B C D E F O :
  betweenNonStrict A O C -> betweenNonStrict B O D -> B <> O ->
  congruent B O O D -> rectangle A C E F -> collinear F D E ->
  EqQ A B C D A C E F.
Proof.
intros HB1 HB2 HBO HC HR HCol.
destruct (rect_distincts A C E F HR) as [HAC [HCE _]].
assert (HP : parallelogram A C E F) by (apply Rectangle_Parallelogram; auto).
assert (HNC1 : ~ collinear A C E)
  by (apply per_not_col; [auto|auto|apply (rect_per2 A C E F); auto]).
assert (HPS : parallelNonReflexive A C E F).
  {
  apply par_not_col_strict with E; [|Col|auto].
  destruct (plg_par A C E F) as [HPar _]; auto.
  }
assert (HEF : E <> F)
  by (intro; subst; destruct HPS as [_ HN]; apply HN; exists A; split; Col).
assert (HNC2 : ~ collinear A C D)
  by (intro; destruct HPS as [_ HN]; apply HN; exists D; split; Col).
assert (HOD : O <> D) by (apply cong_diff with B O; auto).
assert (HNC3 : ~ collinear A C B) by (intro; apply HNC2; ColR).
assert (HMid : midpoint O B D) by (split; auto).
destruct (midpoint_existence A C) as [M HM].
destruct (symmetric_point_construction B M) as [B' HB'].
assert (HC3 : congruentTriangles A C B C A B').
  {
  repeat split;
  [Cong|apply l7_13 with M; Midpoint|apply l7_13 with M; Midpoint].
  }
assert (HNC4 : ~ collinear C A B').
  {
  intro H; apply HNC3; apply (l4_13 C A B');
  [auto|apply cong_3_sym; auto].
  }
assert (HT1 : EqT A C B A C B').
  {
  apply EqT_trans with C A B';
  [apply Cong_3__EqT; auto|apply EqT_ABC_BAC; auto].
  }
assert (HT2 : EqT A C B' A C D).
  {
  destruct (eq_dec_points M O) as [|HMO].
  - subst; assert (B' = D) by (apply symmetric_point_uniqueness with B O; auto).
    subst; apply EqT_refl; auto.
  - assert (HB'D : B' <> D) by (intro; subst; apply HMO, (l7_17 D B); Midpoint).
    apply B5_12; [Col|].
    apply par_symmetry, par_col2_par with M O;
    [auto|apply triangle_mid_par with B; Midpoint|ColR..].
  }
assert (HT3 : EqT A C D A C E).
  {
  destruct (eq_dec_points D E); [subst; apply EqT_refl; auto|apply B5_12];
  [auto|apply par_col2_par with E F; Col; apply par_strict_par; auto].
  }
assert (HNC5 : ~ collinear E F A)
  by (intro; destruct HPS as [_ HN]; apply HN; exists A; split; Col).
assert (HT4 : EqT A C E A E F).
  {
  destruct (plg_cong A C E F HP) as [HC1 HC2].
  apply EqT_trans with E F A; [apply Cong_3__EqT; [auto|repeat split; Cong]|].
  destruct (B6_3 E F A) as [_ [_ [HT _]]]; auto.
  }
destruct (plg_mid A C E F HP) as [m [Hm1 Hm2]].
apply (paste3 A C B D O A E C F m).
- apply EqT_trans with A C B'; [auto|].
  apply EqT_trans with A C D; [auto|].
  apply EqT_trans with A C E; [auto|].
  destruct (B6_3 A C E) as [_ [_ [_ [HT _]]]]; auto.
- apply EqT_trans with A C E; auto.
- auto.
- auto.
- apply midpoint_bet; auto.
- apply midpoint_bet; auto.
Qed.

Lemma EqR_unit_exists U V A B C D :
  U <> V -> rectangle A B C D ->
  exists X Y P Q R S, congruent P Q U V /\ congruent Q R X Y /\
  EqR A B C D P Q R S.
Proof.
intros HUV HR.
destruct (rect_distincts A B C D HR) as [HAB [HBC _]].
destruct (Fourth_EqF_exists U V A B B C) as [X [Y HF]]; auto.
destruct (EqF_diffs U V A B B C X Y HF) as [_ [_ [_ HXY]]].
destruct (not_col_exists U V HUV) as [W HW].
destruct (ex_per_cong U V V W X Y) as [R [HPer [HCong _]]]; Col.
assert (HRV : R <> V) by (intro; treat_equalities; auto).
assert (HUR : U <> R) by (intro; treat_equalities; apply HUV, l8_8; Perp).
destruct (midpoint_existence U R) as [M HM].
destruct (symmetric_point_construction V M) as [S HS].
assert (HR2 : rectangle U V R S)
  by (apply plg_per_rect2_neq;
  [split; [left; auto|exists M; split; auto]|assert_diffs; auto|assert_diffs;
           auto|auto]).
exists X, Y, U, V, R, S; split; [Cong|split; [Cong|]].
apply EqR_sym, B5_2_1_2; auto.
apply EqF_cong with U V A B B C X Y; Cong.
Qed.

Lemma EqR_unit_unique U V A B C D P Q R S p q r s :
  congruent P Q U V -> congruent p q U V ->
  EqR A B C D P Q R S -> EqR A B C D p q r s ->
  congruent Q R q r.
Proof.
intros HPQ Hpq HEQR1 HEQR2.
assert (HEQR3 : EqR P Q R S p q r s)
  by (apply EqR_trans with A B C D; [apply EqR_sym|]; auto).
destruct HEQR3 as [HPQ' [HQR' [HR1 [_ [_ [HR2 _]]]]]].
apply (B5_5 P Q R S p q r s); [auto..|CongR|].
apply EqR_trans with A B C D; [apply EqR_sym|]; auto.
Qed.

Lemma EqR_unit_iff U V A B C D a b c d P Q R S p q r s :
  congruent P Q U V -> congruent p q U V ->
  EqR A B C D P Q R S -> EqR a b c d p q r s ->
  EqR A B C D a b c d <-> congruent Q R q r.
Proof.
intros HPQ Hpq HEQR1 HEQR2; split; intro H.
- apply EqR_unit_unique with U V A B C D P S p s; auto.
  apply EqR_trans with a b c d; auto.
- assert (HEQR3 : EqR P Q R S p q r s).
    {
    destruct HEQR1 as [_ [HR1 _]].
    destruct HEQR2 as [_ [HR2 _]].
    apply (B5_5 P Q R S p q r s); auto; CongR.
    }
  apply EqR_trans with P Q R S; [auto|].
  apply EqR_trans with p q r s; [auto|apply EqR_sym; auto].
Qed.

Lemma EqR_halves A B C D a b c d M N m n :
  rectangle A B C D -> rectangle a b c d -> midpoint M B C -> midpoint N A D ->
  midpoint m b c -> midpoint n a d ->
  EqR A B C D a b c d <-> EqR A B M N a b m n.
Proof.
intros HR Hr HM HN Hm Hn.
destruct (rect_distincts A B C D HR) as [HAB [HBC _]].
destruct (rect_distincts a b c d Hr) as [Hab [Hbc _]].
assert (HR1 : rectangle A B M N) by (apply rect_mid2__rect with C D; auto).
assert (HR2 : rectangle a b m n) by (apply rect_mid2__rect with c d; auto).
assert (HBM : B <> M) by (intro; treat_equalities; auto).
assert (Hbm : b <> m) by (intro; treat_equalities; auto).
split; intro HEQ.
- assert (HEQ' : EqR D A B C a b c d)
    by (apply EqR_trans with A B C D; [apply EqR_sym, EqR_perm|]; auto).
  assert (HEQ'' : EqR N M B A a b m n).
    {
    apply (rectangle_cut_in_halves D A B C N M a b c d n m);
    [apply l7_2|..]; auto.
    }
  apply EqR_trans with N M B A; [apply EqR_perm|]; auto.
- assert (HCD : C <> D /\ D <> A).
    {
    assert (congruent A B C D /\ congruent A D B C)
      by (apply rect_cong in HR; spliter; split; Cong).
    spliter; split; intro; treat_equalities; auto.
    }
  assert (Hcd : c <> d /\ d <> a).
    {
    assert (congruent a b c d /\ congruent a d b c)
      by (apply rect_cong in Hr; spliter; split; Cong).
    spliter; split; intro; treat_equalities; auto.
    }
  spliter.
  assert (HR3 : rectangle N M C D).
    {
    do 2 apply rect_permut; apply rect_mid2__rect with A B;
    [Rect|Midpoint|Midpoint].
    }
  assert (HR4 : rectangle n m c d).
    {
    do 2 apply rect_permut; apply rect_mid2__rect with a b;
    [Rect|Midpoint|Midpoint].
    }
  assert (HEQ1 : EqR A B M N N M C D).
    {
    apply (B5_5 A B M N N M C D); [auto..| |Cong].
    apply rect_cong in HR1; spliter; Cong.
    }
  assert (HEQ2 : EqR a b m n n m c d).
    {
    apply (B5_5 a b m n n m c d); [auto..| |Cong].
    apply rect_cong in HR2; spliter; Cong.
    }
  apply B5_8 with M N m n; Between.
  apply EqR_trans with A B M N; [apply EqR_sym; auto|].
  apply EqR_trans with a b m n; auto.
Qed.

Definition AreaT U V A B C X Y :=
  exists D K D' K' P Q R S,
    First_circumscribed_rectangle A B C D K /\
    midpoint D' B D /\ midpoint K' A K /\
    congruent P Q U V /\ congruent Q R X Y /\ EqR A B D' K' P Q R S.

Lemma AreaT_exists U V A B C :
  U <> V -> ~ collinear A B C -> exists X Y, AreaT U V A B C X Y.
Proof.
intros HUV HNC.
destruct (Circumscribed_rectangle_exists A B C) as [D [K HF]];
[left; assert_diffs; auto|].
destruct (FCR_ncol__rect_diffs A B C D K HNC HF) as [HR [HBD _]].
assert (HAB : A <> B) by (assert_diffs; auto).
destruct (midpoint_existence B D) as [D' HD'].
destruct (midpoint_existence A K) as [K' HK'].
assert (HR' : rectangle A B D' K') by (apply rect_mid2__rect with D K; auto).
assert (HBD' : B <> D') by (intro; treat_equalities; auto).
destruct (EqR_unit_exists U V A B D' K') as [X [Y [P [Q [R [S HPQRS]]]]]]; auto.
exists X, Y, D, K, D', K', P, Q, R, S; auto.
Qed.

Definition AreaQ U V J K L M X Y :=
  exists A B C D M' N' P Q R S,
    circumscribed_rectangle J K L M A B C D /\
    midpoint M' B C /\ midpoint N' A D /\
    congruent P Q U V /\ congruent Q R X Y /\ EqR A B M' N' P Q R S.

Lemma AreaQ_exists U V J K L M :
  U <> V -> Convex J K L M -> ~ collinear J L K \/ ~ collinear J L M ->
  exists X Y, AreaQ U V J K L M X Y.
Proof.
intros HUV HC HNC.
assert (HJL : J <> L) by (destruct HNC; assert_diffs; auto).
destruct (Circumscribed_rectangle_exists J L K) as [A [B HF1]]; [left; auto|].
destruct (Circumscribed_rectangle_exists J L M) as [D [C HF2]]; [left; auto|].
assert (HCR : circumscribed_rectangle J K L M A B C D)
  by (split; [auto|left; split; auto]).
assert (HR : rectangle A B C D)
  by (apply (circumscribed_rectangle__rectangle J K L M A B C D); auto).
destruct (rectangle_diffs _ _ _ _ HR) as [HAB [_ [_ [HBC _]]]].
destruct (midpoint_existence B C) as [M' HM'].
destruct (midpoint_existence A D) as [N' HN'].
assert (HR' : rectangle A B M' N') by (apply rect_mid2__rect with C D; auto).
assert (HBM' : B <> M') by (intro; treat_equalities; auto).
destruct (EqR_unit_exists U V A B M' N') as [X [Y [P [Q [R [S HPQRS]]]]]]; auto.
exists X, Y, A, B, C, D, M', N', P, Q; exists R, S; auto.
Qed.

Lemma B8_3_T U V A B C a b c X Y x y :
  AreaT U V A B C X Y -> AreaT U V a b c x y ->
  EqT A B C a b c <-> congruent X Y x y.
Proof.
intros [D [K [D' [K' [P [Q [R [S [HF [HD' [HK' [HPQ [HQR HEQR]]]]]]]]]]]]].
intros [d [k [d' [k' [p [q [r [s [Hf [Hd' [Hk' [Hpq [Hqr HEQr]]]]]]]]]]]]].
destruct (EqR_diffs A B D' K' P Q R S HEQR) as [HAB [HBD' _]].
destruct (EqR_diffs a b d' k' p q r s HEQr) as [Hab [Hbd' _]].
assert (HBD : B <> D) by (intro; treat_equalities; auto).
assert (Hbd : b <> d) by (intro; treat_equalities; auto).
assert (HR : rectangle A B D K)
  by (apply rectNS__rect; [destruct HF; assumption|assumption|assumption]).
assert (Hr : rectangle a b d k)
  by (apply rectNS__rect; [destruct Hf; assumption|assumption|assumption]).
assert (HU := EqR_unit_iff U V A B D' K' a b d' k' P Q R S
                           p q r s HPQ Hpq HEQR HEQr).
assert (HH := EqR_halves A B D K a b d k D' K' d' k'
                         HR Hr HD' HK' Hd' Hk').
split.
- intros [D0 [K0 [d0 [k0 [HF0 [Hf0 HEQ]]]]]].
  destruct (Circumscribed_rectangle_unique A B C D K D0 K0 HAB HF HF0);
  subst D0 K0.
  destruct (Circumscribed_rectangle_unique a b c d k d0 k0 Hab Hf Hf0);
  subst d0 k0.
  assert (congruent Q R q r) by (apply HU, HH; auto).
  CongR.
- intro HC; exists D, K, d, k; split; [auto|split; [auto|]].
  apply HH, HU; CongR.
Qed.

Lemma B8_3_Q U V J K L M j k l m X Y x y :
  ~ collinear J L K \/ ~ collinear J L M ->
  ~ collinear j l k \/ ~ collinear j l m ->
  AreaQ U V J K L M X Y -> AreaQ U V j k l m x y ->
  EqQ J K L M j k l m <-> congruent X Y x y.
Proof.
intros HNC Hnc.
intros [A [B [C [D [M' [N' [P [Q [R [S [HCR [HM' [HN' [HPQ HE1]]]]]]]]]]]]]].
intros [a [b [c [d [m' [n' [p [q [r [s [Hcr [Hm' [Hn' [Hpq HE2]]]]]]]]]]]]]].
destruct HE1 as [HQR HEQR]; destruct HE2 as [Hqr HEQr].
assert (HR : rectangle A B C D)
  by (apply (circumscribed_rectangle__rectangle J K L M A B C D); auto).
destruct (rectangle_diffs _ _ _ _ HR) as [HAB [_ [_ [HBC _]]]].
assert (Hr : rectangle a b c d)
  by (apply (circumscribed_rectangle__rectangle j k l m a b c d); auto).
destruct (rectangle_diffs _ _ _ _ Hr) as [Hab [_ [_ [Hbc _]]]].
assert (HU := EqR_unit_iff U V A B M' N' a b m' n' P Q R S
                           p q r s HPQ Hpq HEQR HEQr).
assert (HH := EqR_halves A B C D a b c d M' N' m' n'
                         HR Hr HM' HN' Hm' Hn').
split.
- intros [A0 [B0 [C0 [D0 [a0 [b0 [c0 [d0 [HCR0 [Hcr0 HEQ]]]]]]]]]].
  assert (HEQ' : EqR A B C D a b c d).
    {
    apply EqR_trans with A0 B0 C0 D0;
    [apply circumscribed_rectangle_EqR with J K L M; auto|].
    apply EqR_trans with a0 b0 c0 d0;
    [auto|apply circumscribed_rectangle_EqR with j k l m; auto].
    }
  assert (congruent Q R q r) by (apply HU, HH; auto).
  CongR.
- intro HC; exists A, B, C, D, a, b, c, d; split; [auto|split; [auto|]].
  apply HH, HU; CongR.
Qed.

Lemma AreaT_unique U V A B C X Y X' Y' :
  AreaT U V A B C X Y -> AreaT U V A B C X' Y' -> congruent X Y X' Y'.
Proof.
intros HA1 HA2; apply (B8_3_T U V A B C A B C X Y X' Y' HA1 HA2).
apply (B8_3_T U V A B C A B C X Y X Y HA1 HA1); Cong.
Qed.

Lemma AreaQ_unique U V J K L M X Y X' Y' :
  ~ collinear J L K \/ ~ collinear J L M ->
  AreaQ U V J K L M X Y -> AreaQ U V J K L M X' Y' -> congruent X Y X' Y'.
Proof.
intros HNC HA1 HA2; apply (B8_3_Q U V J K L M J K L M X Y X' Y'); auto.
apply (B8_3_Q U V J K L M J K L M X Y X Y); Cong.
Qed.

Lemma bet_mid2__mid_cong A B C P Q :
  betweenNonStrict A B C -> A <> B -> B <> C -> midpoint P B A ->
  midpoint Q B C ->
  exists M, midpoint M A C /\ betweenNonStrict A P M /\ congruent P M B Q.
Proof.
intros HB HAB HBC HP HQ.
destruct (midpoint_existence P Q) as [O HO].
destruct (symmetric_point_construction B O) as [M HM].
assert (HPBQ : betweenNonStrict P B Q).
  {
  apply between_inner_transitivity with C;
  [apply between_exchange3 with A|]; Between.
  }
assert (HQMP : betweenNonStrict Q M P) by (apply l7_15 with P B Q O; Midpoint).
assert (HC1 : congruent P M Q B) by (apply l7_13 with O; Midpoint).
assert (HC2 : congruent Q M P B) by (apply l7_13 with O; Midpoint).
assert (HPB : P <> B) by (intro; treat_equalities; auto).
assert (HBQ : B <> Q) by (intro; treat_equalities; auto).
assert (HAPQ : betweenNonStrict A P Q)
  by (apply outer_transitivity_between with B; Between).
assert (HAPM : betweenNonStrict A P M)
  by (apply between_inner_transitivity with Q; Between).
assert (HPQC : betweenNonStrict P Q C)
  by (apply outer_transitivity_between2 with B; Between).
assert (HMQC : betweenNonStrict M Q C)
  by (apply between_exchange3 with P; Between).
assert (HMQ : M <> Q) by (intro; treat_equalities; auto).
assert (HAMQ : betweenNonStrict A M Q)
  by (apply between_exchange2 with P; Between).
assert (HAMC : betweenNonStrict A M C)
  by (apply outer_transitivity_between with Q; auto).
exists M; split; [|split; [auto|CongR]].
split; [auto|].
apply l2_11 with P Q; Between.
- apply cong_transitivity with P B; [Cong|CongR].
- apply cong_transitivity with B Q; Cong.
Qed.

Lemma B8_4 U V J K L M X Y Z :
  Convex J K L M -> ~ collinear J L K -> ~ collinear J L M ->
  AreaT U V J L K X Y -> AreaT U V J L M Y Z -> betweenNonStrict X Y Z ->
  AreaQ U V J K L M X Z.
Proof.
(* This simplifies the paper's proof of Theorem 8.4: Lemma 7.13 is not needed,
   since the circumscribed rectangle of J K L M along J L is the paste of
   those of J L K and J L M (B5_8). *)
intros HC HNC1 HNC2.
intros [D1 [K1 [D1' [K1' [P1 [Q1 [R1 [S1 [HF1 [HD1' [HK1' [HPQ1 HE1]]]]]]]]]]]].
intros [D2 [K2 [D2' [K2' [P2 [Q2 [R2 [S2 [HF2 [HD2' [HK2' [HPQ2 HE2]]]]]]]]]]]].
destruct HE1 as [HQR1 HEQ1]; destruct HE2 as [HQR2 HEQ2]; intro HB.
assert (HCR : circumscribed_rectangle J K L M D1 K1 K2 D2)
 by (split; [auto|left; split; auto]).
destruct (circumscribed_rectangle__bet J K L M D1 K1 K2 D2) as [HB1 HB2]; auto.
assert (HR : rectangle D1 K1 K2 D2)
  by (apply (circumscribed_rectangle__rectangle J K L M D1 K1 K2 D2); auto).
destruct (rectangle_diffs _ _ _ _ HR) as [HD1K1 [_ [_ [HK1K2 _]]]].
destruct (FCR_ncol__rect_diffs J L K D1 K1 HNC1 HF1) as [HR1 [HLD1 [_ HK1J]]].
destruct (FCR_ncol__rect_diffs J L M D2 K2 HNC2 HF2)
  as [HR2 [HLD2 [HD2K2 HK2J]]].
destruct (EqR_diffs J L D1' K1' P1 Q1 R1 S1 HEQ1)
  as [HJL [HLD1' [HP1Q1 HQ1R1]]].
destruct (EqR_diffs J L D2' K2' P2 Q2 R2 S2 HEQ2) as [_ [HLD2' [HP2Q2 HQ2R2]]].
assert (HXY : X <> Y) by (intro; treat_equalities; auto).
assert (HYZ : Y <> Z) by (intro; treat_equalities; auto).
destruct (bet_mid2__mid_cong K1 J K2 K1' K2') as [M' [HM' [HB3 HC3]]]; auto.
destruct (midpoint_existence D1 D2) as [N' HN'].
assert (HR3 : rectangle D1 K1 M' N')
  by (apply rect_mid2__rect with K2 D2; auto).
assert (HK1M' : K1 <> M') by (intro; treat_equalities; auto).
assert (HK1K1' : K1 <> K1') by (intro; treat_equalities; auto).
assert (HK1'M' : K1' <> M') by (intro; treat_equalities; auto).
assert (HR3' : rectangle K1 M' N' D1) by (Rect).
assert (HM'N' : M' <> N')
  by (intro; treat_equalities; apply degenerated_rect_eq in HR3'; auto).
assert (HEx : exists Q, betweenNonStrict D1 Q N' /\ rectangle K1 K1' Q D1 /\
                        rectangle K1' M' N' Q)
  by (apply rect_cut_exists; auto).
destruct HEx as [Q [_ [HR4 HR5]]].
assert (HCJL : congruent J L D1 K1)
  by (apply rect_cong in HR1; spliter; auto).
assert (HCJK1 : congruent J K1 L D1)
  by (apply rect_cong in HR1; spliter; Cong).
assert (HCJK2 : congruent J K2 L D2)
  by (apply rect_cong in HR2; spliter; Cong).
assert (HCQK1' : congruent Q K1' D1 K1)
  by (apply rect_cong in HR4; spliter; Cong).
assert (HRJ1 : rectangle J L D1' K1')
  by (apply rect_mid2__rect with D1 K1; auto).
assert (HRJ2 : rectangle J L D2' K2')
  by (apply rect_mid2__rect with D2 K2; auto).
assert (HR4' : rectangle D1 K1 K1' Q) by (Rect).
assert (HR5' : rectangle Q K1' M' N') by (Rect).
assert (HC4 : congruent K1 K1' L D1')
  by (apply cong_cong_half_1 with J D1; Midpoint; Cong).
assert (HC5 : congruent J K2' L D2')
  by (apply cong_cong_half_1 with K2 D2; auto).
assert (HQK1' : Q <> K1') by (intro; treat_equalities; auto).
assert (HEQ3 : EqR D1 K1 K1' Q J L D1' K1')
  by (apply (B5_5 D1 K1 K1' Q J L D1' K1'); auto; CongR).
assert (HEQ4 : EqR Q K1' M' N' J L D2' K2')
  by (apply (B5_5 Q K1' M' N' J L D2' K2'); auto; CongR).
assert (HUV : U <> V) by (intro; treat_equalities; auto).
destruct (not_col_exists U V HUV) as [W HW].
destruct (ex_per_cong U V V W X Y) as [c [HPer [HCc _]]]; Col.
assert (HcV : c <> V) by (intro; treat_equalities; auto).
assert (HUc : U <> c) by (intro; treat_equalities; apply HUV, l8_8; Perp).
destruct (segment_construction V c Y Z) as [e [HVce HCe]].
assert (Hce : c <> e) by (intro; treat_equalities; auto).
destruct (per_rect_exists U V c) as [d HRu]; [auto|auto|Perp|].
destruct (rect_distincts U V c d HRu) as [_ [_ [Hcd _]]].
assert (HPer2 : rightAngle d c e)
  by (apply per_col with V; [auto|apply rect_per3 with U; Rect|Col]).
destruct (per_rect_exists d c e) as [f HRl]; [auto|auto|auto|].
assert (HCUV : congruent U V d c)
  by (apply rect_cong in HRu; spliter; Cong).
assert (HEQ5 : EqR P1 Q1 R1 S1 U V c d).
  {
  destruct HEQ1 as [_ [HRP1 _]].
  apply (B5_5 P1 Q1 R1 S1 U V c d); auto; CongR.
  }
assert (HEQ6 : EqR P2 Q2 R2 S2 d c e f).
  {
  destruct HEQ2 as [_ [HRP2 _]].
  apply (B5_5 P2 Q2 R2 S2 d c e f); auto; CongR.
  }
assert (HEQ7 : EqR D1 K1 K1' Q U V c d).
  {
  apply EqR_trans with J L D1' K1';
  [|apply EqR_trans with P1 Q1 R1 S1]; auto.
  }
assert (HEQ8 : EqR Q K1' M' N' d c e f).
  {
  apply EqR_trans with J L D2' K2';
  [|apply EqR_trans with P2 Q2 R2 S2]; auto.
  }
assert (HEQ9 : EqR D1 K1 M' N' U V e f) by (apply B5_8 with K1' Q c d; auto).
assert (HCVe : congruent X Z V e) by (apply l2_11 with Y c; Cong).
exists D1, K1, K2, D2, M', N', U, V, e, f.
split; [auto|split; [auto|split; [auto|split; [Cong|split; [Cong|auto]]]]].
Qed.

Lemma AreaT_cong U V A B C X Y X' Y' :
  AreaT U V A B C X Y -> congruent X Y X' Y' -> AreaT U V A B C X' Y'.
Proof.
intros [D [K [D' [K' [P [Q [R [S [HF [HD' [HK' [HPQ [HQR HEQR]]]]]]]]]]]]] HC.
exists D, K, D', K', P, Q, R, S.
split; [auto|split; [auto|split; [auto|split; [auto|split; [CongR|auto]]]]].
Qed.

Lemma AreaT__AreaQ U V A B m D X Y :
  ~ collinear B D A -> betweenNonStrict B m D -> AreaT U V B D A X Y ->
  AreaQ U V A B m D X Y.
Proof.
intros HNC HBet [D0 [K0 [D0' [K0' [P [Q [R [S [HF [HD0' [HK0' HE]]]]]]]]]]].
destruct HE as [HPQ [HQR HEQR]].
destruct (FCR_ncol__rect_diffs B D A D0 K0 HNC HF) as [HR [HDD0 [HD0K0 HK0B]]].
assert (HBD : B <> D) by (assert_diffs; auto).
assert (HR1 : rectangle B D D0' K0')
  by (apply rect_mid2__rect with D0 K0; auto).
assert (HR2 : rectangle D0 K0 K0' D0').
  {
  apply rect_mid2__rect with B D;
  [Rect|Midpoint|Midpoint].
  }
assert (HK0K0' : K0 <> K0') by (intro; treat_equalities; auto).
assert (HC1 : congruent D0 K0 B D)
  by (apply rect_cong in HR; spliter; Cong).
assert (HC2 : congruent K0 K0' D D0').
  {
  apply cong_cong_half_1 with B D0; [Midpoint|Midpoint|].
  apply rect_cong in HR; spliter; Cong.
  }
assert (HEQ : EqR D0 K0 K0' D0' B D D0' K0')
  by (apply (B5_5 D0 K0 K0' D0' B D D0' K0'); auto; CongR).
exists D0, K0, B, D, K0', D0', P, Q; exists R, S.
split; [split; [exists m; split; Between|
                right; split; [auto|apply FCR_triv; Col]]|].
split; [Midpoint|split; [Midpoint|split; [auto|split; [auto|]]]].
apply EqR_trans with B D D0' K0'; auto.
Qed.

Lemma AreaQ_AreaT U V A B m D X Y :
  ~ collinear B D A -> betweenNonStrict B m D ->
  AreaQ U V A B m D X Y <-> AreaT U V B D A X Y.
Proof.
intros HNC HBet; split; [|apply AreaT__AreaQ; auto].
intro HQ.
assert (HUV : U <> V).
  {
  destruct HQ as [A0 [B0 [C0 [D0 [M0 [N0 [P [Q [R HE]]]]]]]]].
  destruct HE as [S [_ [_ [_ [HPQ [_ HEQ]]]]]].
  destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQ) as [_ [_ [HPQ' _]]].
  intro H; treat_equalities; auto.
  }
destruct (AreaT_exists U V B D A) as [X' [Y' HT]]; [auto|Col|].
apply AreaT_cong with X' Y'; [auto|].
apply AreaQ_unique with U V A B m D; [|apply AreaT__AreaQ; auto|auto].
destruct (eq_dec_points m B); [subst; right; Col|left].
intro H0; apply HNC; ColR.
Qed.

Lemma AreaT_diffs U V A B C X Y :
  AreaT U V A B C X Y -> U <> V /\ X <> Y.
Proof.
intros [D [K [D' [K' [P [Q [R [S [_ [_ [_ [HPQ [HQR HEQR]]]]]]]]]]]]].
destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQR) as [_ [_ [HPQ' HQR']]].
split; intro; treat_equalities; auto.
Qed.

Lemma AreaT_EqT U V A B C a b c X Y :
  AreaT U V A B C X Y -> EqT A B C a b c -> AreaT U V a b c X Y.
Proof.
intros HA HE.
destruct (AreaT_diffs U V A B C X Y HA) as [HUV _].
destruct (EqT_not_col _ _ _ _ _ _ HE) as [_ HNC].
destruct (AreaT_exists U V a b c HUV HNC) as [X' [Y' HA']].
apply AreaT_cong with X' Y'; [auto|].
assert (congruent X Y X' Y')
  by (apply (B8_3_T U V A B C a b c X Y X' Y'); auto).
Cong.
Qed.

Lemma AreaT_perms U V A B C X Y :
  ~ collinear A B C -> AreaT U V A B C X Y ->
  AreaT U V A B C X Y /\ AreaT U V B C A X Y /\ AreaT U V C A B X Y /\
  AreaT U V B A C X Y /\ AreaT U V A C B X Y /\ AreaT U V C B A X Y.
Proof.
intros HNC HA; destruct (B6_3 A B C HNC) as [HE1 [HE2 [HE3 [HE4 HE5]]]].
repeat split; [assumption|apply (AreaT_EqT U V A B C); assumption..].
Qed.

(** Closes a goal AreaT U V a b c X Y from a hypothesis AreaT U V A B C X Y,
    where a b c is a permutation of the non collinear points A B C. *)
Ltac AreaT :=
  solve [assumption
        |match goal with
         | H : AreaT ?U ?V ?A ?B ?C ?X ?Y |- AreaT ?U ?V _ _ _ ?X ?Y =>
             let HNC := fresh in
             let HP := fresh in
             assert (HNC : ~ collinear A B C) by Col;
             pose proof (AreaT_perms U V A B C X Y HNC H) as HP;
             decompose [and] HP; assumption
         end].

Lemma AreaT_extend U V A B C P Q W X :
  AreaT U V A B C P Q ->
  exists Y, betweenNonStrict W X Y /\ AreaT U V A B C X Y.
Proof.
intros HA.
destruct (segment_construction W X P Q) as [Y [HBet HC]].
exists Y; split; [exact HBet|].
apply AreaT_cong with P Q; [exact HA|Cong].
Qed.

Lemma AreaT_extend3 U V A B C P Q W X :
  AreaT U V A B C P Q ->
  exists Y, betweenNonStrict W X Y /\ congruent X Y P Q /\ AreaT U V A B C X Y.
Proof.
intros HA.
destruct (segment_construction W X P Q) as [Y [HBet HC]].
exists Y; split; [exact HBet|split; [exact HC|]].
apply AreaT_cong with P Q; [exact HA|Cong].
Qed.

Lemma B8_4_paste1 U V A B C D E X Y W :
  ~ collinear A C E -> betweenNonStrict A B C -> betweenNonStrict E D C ->
  A <> B -> B <> C -> E <> D -> D <> C ->
  AreaT U V B C D X Y -> AreaQ U V A B D E Y W -> betweenNonStrict X Y W ->
  AreaT U V A C E X W.
Proof.
intros HNC HB1 HB2 HAB HBC HED HDC HT HQ HB.
destruct (AreaT_diffs U V B C D X Y HT) as [HUV HXY].
assert (HNC1 : ~ collinear B C D) by (intro; apply HNC; ColR).
assert (HNC2 : ~ collinear D B A) by (intro; apply HNC; ColR).
assert (HNC3 : ~ collinear A D E) by (intro; apply HNC; ColR).
assert (HNC4 : ~ collinear C A D) by (intro; apply HNC; ColR).
assert (HNC5 : ~ collinear C E A) by Col.
assert (HT1 : AreaT U V D B C X Y) by AreaT.
destruct (AreaT_exists U V D B A) as [P [Q HPQ]]; auto.
destruct (AreaT_extend U V D B A P Q X Y HPQ) as [Z [HXYZ HT2]].
destruct (AreaT_diffs U V D B A Y Z HT2) as [_ HYZ'].
destruct (AreaT_exists U V A D E) as [R [S HRS]]; auto.
destruct (AreaT_extend U V A D E R S Y Z HRS) as [W' [HYZW' HT3]].
assert (HQ1 : AreaQ U V D C B A X Z)
  by (apply B8_4 with Y; [exists B; split; Between|Col|Col|auto..]).
assert (HT4 : AreaT U V C A D X Z)
  by (apply (AreaQ_AreaT U V D C B A X Z); Between).
assert (HT5 : AreaT U V A D C X Z) by AreaT.
assert (HXZW' : betweenNonStrict X Z W')
  by (apply outer_transitivity_between2 with Y; auto).
assert (HQ2 : AreaQ U V A C D E X W').
  {
  apply B8_4 with Z;
  [exists D; split; Between|intro; apply HNC; ColR|auto..].
  }
assert (HT6 : AreaT U V C E A X W')
  by (apply (AreaQ_AreaT U V A C D E X W'); [Col|Between|auto]).
assert (HT7 : AreaT U V A C E X W') by AreaT.
assert (HT8 : AreaT U V A D B Y Z) by AreaT.
destruct (inner_pasch A E C B D) as [I [HI1 HI2]]; [auto|auto|].
assert (HQ3 : AreaQ U V A B D E Y W')
  by (apply B8_4 with Z; [exists I; split; Between|Col|auto..]).
assert (HC : congruent Y W Y W')
  by (apply AreaQ_unique with U V A B D E; [left; Col|auto..]).
apply AreaT_cong with X W'; [auto|].
apply l2_11 with Y Y;
[apply outer_transitivity_between with Z; auto|auto|Cong|Cong].
Qed.

Lemma AreaQ_cong U V J K L M X Y X' Y' :
  AreaQ U V J K L M X Y -> congruent X Y X' Y' -> AreaQ U V J K L M X' Y'.
Proof.
intros [A [B [C [D [M' [N' [P [Q [R [S [HCR [HM' [HN' [HPQ HE]]]]]]]]]]]]]] HC.
destruct HE as [HQR HEQR]; exists A, B, C, D, M', N', P, Q; exists R, S.
split; [auto|split; [auto|split; [auto|split; [auto|split; [CongR|auto]]]]].
Qed.

Lemma AreaQ_extend U V J K L M P Q W X :
  AreaQ U V J K L M P Q ->
  exists Y, betweenNonStrict W X Y /\ AreaQ U V J K L M X Y.
Proof.
intros HA.
destruct (segment_construction W X P Q) as [Y [HBet HC]].
exists Y; split; [exact HBet|].
apply AreaQ_cong with P Q; [exact HA|Cong].
Qed.

Lemma B8_4_paste2 U V A B C D E M X Y W :
  ~ collinear A B D -> ~ collinear C D E -> ~ collinear A C E ->
  ~ collinear A D E ->
  betweenNonStrict A M D -> betweenNonStrict B M E -> betweenNonStrict B C D ->
  B <> C -> C <> D ->
  AreaQ U V A B C E X Y -> AreaT U V C D E Y W -> betweenNonStrict X Y W ->
  AreaQ U V A B D E X W.
Proof.
intros HNC1 HNC2 HNC3 HNC4 HB1 HB2 HB3 HBC HCD HQ HT HB.
destruct (AreaT_diffs U V C D E Y W HT) as [HUV HYW].
assert (HNC5 : ~ collinear A C B) by (intro; apply HNC1; ColR).
assert (HNC6 : ~ collinear A C D) by (intro; apply HNC1; ColR).
assert (HNC7 : ~ collinear B D A) by Col.
assert (HNC8 : ~ collinear C E A) by Col.
destruct (AreaT_exists U V A C B) as [P1 [Q1' HT1]]; auto.
destruct (AreaT_extend U V A C B P1 Q1' W X HT1) as [Z [_ HT1']].
destruct (AreaT_exists U V A C E) as [P2 [Q2' HT2]]; auto.
destruct (AreaT_extend U V A C E P2 Q2' X Z HT2) as [Y' [HXZY' HT2']].
destruct (AreaT_exists U V A C D) as [P3 [Q3' HT3]]; auto.
destruct (AreaT_extend U V A C D P3 Q3' X Z HT3) as [Q1 [HXZQ1 HT3']].
destruct (AreaT_exists U V A D E) as [P4 [Q4' HT4]]; auto.
destruct (AreaT_extend U V A D E P4 Q4' Z Q1 HT4) as [Q2 [HZQ1Q2 HT4']].
destruct (segment_construction Z Y' Y W) as [W' [HZY'W' HY'W']].
destruct (AreaT_diffs U V A C B X Z HT1') as [_ HXZ'].
destruct (AreaT_diffs U V A C E Z Y' HT2') as [_ HZY''].
destruct (AreaT_diffs U V A C D Z Q1 HT3') as [_ HZQ1'].
destruct (inner_pasch B A D C M) as [I [HI1 HI2]]; [auto|auto|].
assert (HBIE : betweenNonStrict B I E)
  by (apply between_exchange4 with M; Between).
destruct (inner_pasch E D B M C) as [J [HJ1 HJ2]]; [Between|Between|].
assert (HAJD : betweenNonStrict A J D)
  by (apply between_exchange2 with M; auto).
assert (HQ1 : AreaQ U V A B C E X Y')
  by (apply B8_4 with Z; [exists I; split; Between|auto..]).
assert (HC1 : congruent X Y X Y')
  by (apply AreaQ_unique with U V A B C E; [left; auto|auto..]).
assert (HQ2 : AreaQ U V A B C D X Q1)
  by (apply B8_4 with Z; [exists C; split; Between|auto..]).
assert (HT5 : AreaT U V B D A X Q1)
  by (apply (AreaQ_AreaT U V A B C D X Q1); auto).
assert (HT6 : AreaT U V A D B X Q1) by AreaT.
assert (HT7 : AreaT U V A D C Z Q1) by AreaT.
assert (HQ3 : AreaQ U V A C D E Z Q2)
  by (apply B8_4 with Q1; [exists J; split; Between|Col|auto..]).
assert (HT8 : AreaT U V C E A Z Y') by AreaT.
assert (HT9 : AreaT U V C E D Y' W').
  {
  apply AreaT_EqT with C D E; [apply AreaT_cong with Y W; Cong|].
  destruct (B6_3 C D E); spliter; auto.
  }
assert (HQ4 : AreaQ U V C A E D Z W').
  {
  apply B8_4 with Y';
  [exists J; split; Between|auto|intro; apply HNC2; Col|auto..].
  }
assert (HC2 : congruent Z Q2 Z W').
  {
  apply (B8_3_Q U V A C D E C A E D Z Q2 Z W');
  [left; Col|left; auto|auto|auto|].
  apply EqQ_perm; [exists J; split; Between|auto|auto].
  }
assert (HXQ1Q2 : betweenNonStrict X Q1 Q2)
  by (apply outer_transitivity_between2 with Z; auto).
assert (HQ5 : AreaQ U V A B D E X Q2)
  by (apply B8_4 with Q1; [exists M; split; auto|Col|auto..]).
apply AreaQ_cong with X Q2; [auto|].
apply cong_transitivity with X W'.
- apply l2_11 with Z Z; [apply outer_transitivity_between with Q1; auto|
                         apply outer_transitivity_between with Y'; auto|
                         Cong|auto].
- apply l2_11 with Y' Y;
  [apply outer_transitivity_between2 with Z; auto|auto|Cong|Cong].
Qed.

Lemma AreaQ_EqQ U V J K L M j k l m X Y :
  ~ collinear J L K \/ ~ collinear J L M ->
  ~ collinear j l k \/ ~ collinear j l m ->
  AreaQ U V J K L M X Y -> EqQ J K L M j k l m -> AreaQ U V j k l m X Y.
Proof.
intros HNC Hnc HA HE.
assert (HUV : U <> V).
  {
  destruct HA as [A [B [C [D [M' [N' [P [Q [R [S H]]]]]]]]]].
  destruct H as [_ [_ [_ [HPQ [_ HEQ]]]]].
  destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQ) as [_ [_ [HPQ' _]]].
  intro H; treat_equalities; auto.
  }
assert (HC : Convex j k l m)
  by (destruct HE as [A [B [C [D [a [b [c [d [_ [[HCv _] _]]]]]]]]]]; auto).
destruct (AreaQ_exists U V j k l m) as [X' [Y' HA']]; auto.
apply AreaQ_cong with X' Y'; [auto|].
assert (congruent X Y X' Y')
  by (apply (B8_3_Q U V J K L M j k l m X Y X' Y'); auto).
Cong.
Qed.

Lemma paste1 A B C D E a b c d e :
  betweenNonStrict A B C -> A <> B -> B <> C -> betweenNonStrict a b c ->
  a <> b -> b <> c ->
  betweenNonStrict E D C -> E <> D -> D <> C -> betweenNonStrict e d c ->
  e <> d -> d <> c ->
  EqT B C D b c d -> EqQ A B D E a b d e -> EqT A C E a c e.
Proof.
intros HB1 HAB HBC Hb1 Hab Hbc HB2 HED HDC Hb2 Hed Hdc HT HQ.
destruct (EqT_not_col B C D b c d HT) as [HNC1 HNC2].
assert (HNC3 : ~ collinear A C E) by (intro; apply HNC1; ColR).
assert (HNC4 : ~ collinear a c e) by (intro; apply HNC2; ColR).
assert (HNC5 : ~ collinear A D B) by (intro; apply HNC1; ColR).
assert (HNC6 : ~ collinear a d b) by (intro; apply HNC2; ColR).
destruct (AreaT_exists B C B C D) as [X [Y HT1]]; auto.
destruct (inner_pasch A E C B D) as [I [HI1 HI2]]; auto.
destruct (AreaQ_exists B C A B D E) as [P [Q HQ1]];
[auto|exists I; split; Between|left; auto|].
destruct (AreaQ_extend B C A B D E P Q X Y HQ1) as [W [HXYW HQ2]].
assert (HT2 : AreaT B C A C E X W)
  by (apply (B8_4_paste1 B C A B C D E X Y W); auto).
assert (HT3 : AreaT B C b c d X Y) by (apply AreaT_EqT with B C D; auto).
assert (HQ3 : AreaQ B C a b d e Y W)
  by (apply AreaQ_EqQ with A B D E; [left|left|..]; auto).
assert (HT4 : AreaT B C a c e X W)
  by (apply (B8_4_paste1 B C a b c d e X Y W); auto).
apply (B8_3_T B C A C E a c e X W X W); Cong.
Qed.

Lemma paste2_ncol A B C D E M :
  betweenNonStrict B C D -> B <> C -> C <> D ->
  betweenNonStrict A M D -> A <> M -> M <> D -> betweenNonStrict B M E ->
  B <> M -> M <> E ->
  ~ collinear C D E ->
  ~ collinear A B D /\ ~ collinear A D E /\ ~ collinear A C E.
Proof.
intros HB1 HBC HCD HB2 HAM HMD HB3 HBM HME HNC.
assert (HBD : B <> D) by (intro; treat_equalities; auto).
assert (HAD : A <> D) by (intro; treat_equalities; auto).
assert (HBE : B <> E) by (intro; treat_equalities; auto).
assert (HNC1 : ~ collinear B D E) by (intro; apply HNC; ColR).
assert (HNC2 : ~ collinear A B D).
  {
  intro HCol; apply HBM.
  apply (l6_21 B D E B B M); Col; ColR.
  }
assert (HNC3 : ~ collinear A D E) by (intro; apply HNC2; ColR).
split; [auto|split; [auto|]].
assert (HNC4 : ~ collinear A E B) by (intro; apply HNC3; ColR).
assert (HOS1 : sameSide A E D M)
  by (apply out_one_side; [left; Col|apply l6_6, bet_out; Between]).
assert (HOS2 : sameSide E A B M)
  by (apply out_one_side; [left; Col|apply l6_6, bet_out; Between]).
assert (HOS3 : sameSide A E B D).
  {
  apply one_side_transitivity with M;
  [apply invert_one_side; auto|apply one_side_symmetry; auto].
  }
assert (HOS4 : sameSide A E B C) by (apply l9_17 with D; auto).
intro H; apply (one_side_not_col124 A E B C HOS4); Col.
Qed.

Lemma paste2 A B C D E M a b c d e m :
  betweenNonStrict B C D -> B <> C -> C <> D -> betweenNonStrict b c d ->
  b <> c -> c <> d ->
  EqT C D E c d e -> EqQ A B C E a b c e ->
  betweenNonStrict A M D -> A <> M -> M <> D -> betweenNonStrict B M E ->
  B <> M -> M <> E ->
  betweenNonStrict a m d -> a <> m -> m <> d -> betweenNonStrict b m e ->
  b <> m -> m <> e ->
  EqQ A B D E a b d e.
Proof.
intros HB1 HBC HCD Hb1 Hbc Hcd HT HQ HB2
       HAM HMD HB3 HBM HME Hb2 Ham Hmd Hb3 Hbm Hme.
destruct (EqT_not_col C D E c d e HT) as [HNC1 HNC2].
destruct (paste2_ncol A B C D E M) as [HNC3 [HNC4 HNC5]]; auto.
destruct (paste2_ncol a b c d e m) as [HNC6 [HNC7 HNC8]]; auto.
assert (HNC9 : ~ collinear A C B) by (intro; apply HNC3; ColR).
assert (HNC10 : ~ collinear a c b) by (intro; apply HNC6; ColR).
destruct (inner_pasch B A D C M) as [I [HI1 HI2]]; auto.
assert (HBIE : betweenNonStrict B I E)
  by (apply between_exchange4 with M; Between).
destruct (AreaQ_exists B C A B C E) as [X [Y HQ1]];
[auto|exists I; split; Between|left; auto|].
destruct (AreaT_exists B C C D E) as [P [Q HT1]]; auto.
destruct (AreaT_extend B C C D E P Q X Y HT1) as [W [HXYW HT2]].
assert (HQ2 : AreaQ B C A B D E X W)
  by (apply (B8_4_paste2 B C A B C D E M X Y W); auto).
assert (HQ3 : AreaQ B C a b c e X Y)
  by (apply AreaQ_EqQ with A B C E; [left|left|..]; auto).
assert (HT3 : AreaT B C c d e Y W) by (apply AreaT_EqT with C D E; auto).
assert (HQ4 : AreaQ B C a b d e X W)
  by (apply (B8_4_paste2 B C a b c d e m X Y W); auto).
apply (B8_3_Q B C A B D E a b d e X W X W);
[left; Col|left; Col|auto|auto|Cong].
Qed.

Lemma cutoff1 A B C D E a b c d e :
  betweenNonStrict A B C -> A <> B -> B <> C -> betweenNonStrict a b c ->
  a <> b -> b <> c ->
  betweenNonStrict E D C -> E <> D -> D <> C -> betweenNonStrict e d c ->
  e <> d -> d <> c ->
  EqT B C D b c d -> EqT A C E a c e -> EqQ A B D E a b d e.
Proof.
intros HB1 HAB HBC Hb1 Hab Hbc HB2 HED HDC Hb2 Hed Hdc HT1 HT2.
destruct (EqT_not_col B C D b c d HT1) as [HNC1 HNC2].
assert (HNC3 : ~ collinear A C E) by (intro; apply HNC1; ColR).
assert (HNC4 : ~ collinear a c e) by (intro; apply HNC2; ColR).
assert (HNC5 : ~ collinear A D B) by (intro; apply HNC1; ColR).
assert (HNC6 : ~ collinear a d b) by (intro; apply HNC2; ColR).
destruct (AreaT_exists B C B C D) as [X [Y HA1]]; auto.
assert (HA2 : AreaT B C b c d X Y) by (apply AreaT_EqT with B C D; auto).
destruct (inner_pasch A E C B D) as [I [HI1 HI2]]; auto.
destruct (inner_pasch a e c b d) as [i [Hi1 Hi2]]; auto.
destruct (AreaQ_exists B C A B D E) as [P [Q HQ]];
[auto|exists I; split; Between|left; auto|].
destruct (AreaQ_exists B C a b d e) as [p [q Hq]];
[auto|exists i; split; Between|left; auto|].
destruct (AreaQ_extend B C A B D E P Q X Y HQ) as [W [HXYW HA3]].
destruct (AreaQ_extend B C a b d e p q X Y Hq) as [w [HXYw HA4]].
assert (HA5 : AreaT B C A C E X W)
  by (apply (B8_4_paste1 B C A B C D E X Y W); auto).
assert (HA6 : AreaT B C a c e X w)
  by (apply (B8_4_paste1 B C a b c d e X Y w); auto).
assert (HC1 : congruent X W X w)
  by (apply (B8_3_T B C A C E a c e X W X w); auto).
assert (HC2 : congruent Y W Y w) by (apply l4_3_1 with X X; Cong).
apply (B8_3_Q B C A B D E a b d e Y W Y w); [left|left|..]; auto.
Qed.

Lemma AreaQ_rot U V A B C D X Y :
  Convex A B C D -> ~ collinear A C B \/ ~ collinear A C D ->
  ~ collinear B D C \/ ~ collinear B D A ->
  AreaQ U V A B C D X Y -> AreaQ U V B C D A X Y.
Proof.
intros HC HNC1 HNC2 HA.
apply AreaQ_EqQ with A B C D; auto.
apply EqQ_abcd_bcda; [auto|destruct HNC1; [left|right]; Col].
Qed.

Lemma cutoff2_side A B C D E M :
  betweenNonStrict B C D -> B <> C -> C <> D -> ~ collinear C D E ->
  betweenNonStrict A M D -> betweenNonStrict B M E ->
  Convex A B C E /\
  (~ collinear A C B \/ ~ collinear A C E) /\ (~ collinear A D B \/
  ~ collinear A D E) /\
  (forall U V X Y W, AreaQ U V A B C E X Y ->
                    AreaT U V C D E Y W ->
                    betweenNonStrict X Y W ->
                    AreaQ U V A B D E X W).
Proof.
intros HB1 HBC HCD HNC HB2 HB3.
assert (HBD : B <> D) by (intro; treat_equalities; auto).
assert (HNC1 : ~ collinear B D E) by (intro; apply HNC; ColR).
assert (HMD : M <> D) by (intro; subst; apply HNC1; Col).
assert (HAD : A <> D) by (intro; treat_equalities; auto).
assert (HNC3 : ~ collinear E C B) by (intro; apply HNC1; ColR).
destruct (inner_pasch B A D C M) as [I [HI1 HI2]]; auto.
assert (HBIE : betweenNonStrict B I E)
  by (apply between_exchange4 with M; Between).
assert (HCv : Convex A B C E) by (exists I; split; Between).
assert (HNC5 : ~ collinear A C B \/ ~ collinear A C E).
  {
  destruct (col_dec A C B) as [HCol|]; [right|left; auto].
  assert (HAC : A <> C).
    {
    intro H; subst A.
    assert (M = B) by (apply (l6_21 B D E B M B);
    [auto|intro; subst; apply HNC1; Col|ColR|Col|Col|Col]).
    subst; apply HBC, between_equality with D; Between.
    }
  intro H; apply HNC1; ColR.
  }
assert (HNC6 : ~ collinear A D B \/ ~ collinear A D E)
  by (destruct (col_dec A D B); [right; intro; apply HNC1; ColR|left; auto]).
split; [auto|split; [auto|split; [auto|]]].
intros U V X Y W HQ HT HXYW.
destruct (AreaT_diffs U V C D E Y W HT) as [HUV HYW].
assert (HCvEBCD : Convex E B C D) by (exists C; split; Between).
destruct (AreaT_exists U V E B C) as [P1 [Q1 HT1]]; Col.
destruct (eq_dec_points M A) as [HMA|HMA].
- subst M.
  destruct (segment_construction W X P1 Q1) as [Y' [_ HXY']].
  destruct (segment_construction X Y' Y W) as [W' [HXY'W' HY'W']].
  assert (HT2 : AreaT U V E C B X Y')
    by (apply AreaT_cong with P1 Q1; [AreaT|Cong]).
  assert (HT3 : AreaT U V E C D Y' W')
    by (apply AreaT_cong with Y W; [AreaT|Cong]).
  assert (HQ1 : AreaQ U V E B C D X W') by (apply B8_4 with Y'; Col).
  assert (HT4 : AreaT U V B D E X W')
    by (apply (AreaQ_AreaT U V E B C D X W'); auto).
  assert (HT5 : AreaT U V E B D X W') by AreaT.
  assert (HQ2 : AreaQ U V D E A B X W')
    by (apply (AreaQ_AreaT U V D E A B X W'); [Col|Between|auto]).
  assert (HNC7 : ~ collinear D A E \/ ~ collinear D A B).
    {
    destruct (eq_dec_points A E);
    [subst; right; Col|left; intro; apply HNC1; ColR].
    }
  assert (HQ3 : AreaQ U V E A B D X W')
    by (apply AreaQ_rot; [exists A; split; Between|auto|right; Col|auto]).
  assert (HQ4 : AreaQ U V A B D E X W')
    by (apply AreaQ_rot; [exists A; split; Between|right; Col|auto|auto]).
  assert (HQ5 : AreaQ U V B C E A X Y)
    by (apply AreaQ_rot; [auto|auto|left; Col|auto]).
  assert (HQ6 : AreaQ U V C E A B X Y).
    {
    apply AreaQ_rot;
    [exists I; split; Between|left; Col|destruct HNC5; [right|left]; Col|auto].
    }
  assert (HT6 : AreaT U V E B C X Y)
    by (apply (AreaQ_AreaT U V C E A B X Y); [Col|Between|auto]).
  assert (HT7 : AreaT U V E B C X Y') by (apply AreaT_cong with P1 Q1; Cong).
  assert (HC : congruent X Y X Y') by (apply AreaT_unique with U V E B C; auto).
  apply AreaQ_cong with X W'; [auto|].
  apply l2_11 with Y' Y; [auto|auto|Cong|Cong].
- assert (HNC7 : ~ collinear E B A) by (intro; apply HNC1; ColR).
  destruct (AreaT_exists U V E B A) as [P0 [Q0 HT0]]; auto.
  destruct (segment_construction W X P0 Q0) as [Z [_ HXZ]].
  destruct (segment_construction X Z P1 Q1) as [Y' [HXZY' HZY']].
  destruct (segment_construction Z Y' Y W) as [W' [HZY'W' HY'W']].
  assert (HT1' : AreaT U V E B A X Z) by (apply AreaT_cong with P0 Q0; Cong).
  assert (HT2 : AreaT U V E B C Z Y') by (apply AreaT_cong with P1 Q1; Cong).
  assert (HT2' : AreaT U V E C B Z Y') by AreaT.
  assert (HT3 : AreaT U V E C D Y' W')
    by (apply AreaT_cong with Y W; [AreaT|Cong]).
  destruct (AreaT_diffs U V E B C Z Y' HT2) as [_ HZY''].
  assert (HQ1 : AreaQ U V E B C D Z W') by (apply B8_4 with Y'; Col).
  assert (HT4 : AreaT U V B D E Z W')
    by (apply (AreaQ_AreaT U V E B C D Z W'); auto).
  assert (HT5 : AreaT U V E B D Z W') by AreaT.
  assert (HXZW' : betweenNonStrict X Z W')
    by (apply outer_transitivity_between with Y'; auto).
  assert (HQ2 : AreaQ U V E A B D X W')
    by (apply B8_4 with Z; [exists M; split; Between|auto|Col|auto..]).
  assert (HQ3 : AreaQ U V A B D E X W')
    by (apply AreaQ_rot; [exists M; split; Between|left; auto|auto|auto]).
  assert (HQ4 : AreaQ U V E A B C X Y')
    by (apply B8_4 with Z; [exists I; split; Between|auto|Col|auto..]).
  assert (HQ5 : AreaQ U V A B C E X Y')
    by (apply AreaQ_rot; [exists I; split; Between|left; auto|auto|auto]).
  assert (HC : congruent X Y X Y')
    by (apply AreaQ_unique with U V A B C E; auto).
  apply AreaQ_cong with X W'; [auto|].
  apply l2_11 with Y' Y;
  [apply outer_transitivity_between2 with Z; auto|auto|Cong|Cong].
Qed.

Lemma cutoff2 A B C D E a b c d e :
  betweenNonStrict B C D -> B <> C -> C <> D -> betweenNonStrict b c d ->
  b <> c -> c <> d ->
  EqT C D E c d e -> EqQ A B D E a b d e -> EqQ A B C E a b c e.
Proof.
intros HB1 HBC HCD Hb1 Hbc Hcd HT HQ.
destruct (EqT_not_col C D E c d e HT) as [HNC1 HNC2].
assert (HQ' := HQ).
destruct HQ' as [A0 [B0 [C0 [D0 [a0 [b0 [c0 [d0 HE]]]]]]]].
destruct HE as [[[M [HM1 HM2]] _] [[[m [Hm1 Hm2]] _] _]].
destruct (cutoff2_side A B C D E M) as [HCv [HNC3 [HNC4 HAdd]]]; auto.
destruct (cutoff2_side a b c d e m) as [Hcv [HNC5 [HNC6 Hadd]]]; auto.
destruct (AreaQ_exists C D A B C E) as [X [Y HA1]]; auto.
destruct (AreaQ_exists C D a b c e) as [x [y HA2]]; auto.
destruct (AreaT_exists C D C D E) as [P [Q HA3]]; auto.
assert (HA4 : AreaT C D c d e P Q) by (apply AreaT_EqT with C D E; auto).
destruct (AreaT_extend3 C D C D E P Q X Y HA3) as [W [HXYW [HYW HTW]]].
destruct (AreaT_extend3 C D c d e P Q x y HA4) as [w [Hxyw [Hyw HTw]]].
assert (HA5 : AreaQ C D A B D E X W)
  by (apply HAdd with Y; [auto|exact HTW|auto]).
assert (HA6 : AreaQ C D a b d e x w)
  by (apply Hadd with y; [auto|exact HTw|auto]).
assert (HC1 : congruent X W x w)
  by (apply (B8_3_Q C D A B D E a b d e X W x w); auto).
assert (HC2 : congruent X Y x y)
  by (apply l4_3 with W w; [auto|auto|auto|CongR]).
apply (B8_3_Q C D A B C E a b c e X Y x y); auto.
Qed.

Lemma EqQ_ncol J K L M j k l m :
  EqQ J K L M j k l m -> ~ collinear J L K \/ ~ collinear J L M.
Proof.
intros [A [B [C [D [a [b [c [d [[[E [HE1 HE2]] HCR] [_ HEQR]]]]]]]]]].
destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQR) as [HAB [HBC _]].
destruct (col_dec J L K) as [HC1|]; [|left; auto].
destruct (col_dec J L M) as [HC2|]; [|right; auto].
exfalso.
destruct HCR as [[HF1 HF2]|[HF1 HF2]].
- destruct (FCR_Col__eq' J L K A B) as [HJB HLA]; auto.
  destruct (FCR_Col__eq J L M D C) as [HJC HLD];
  [auto|auto|intro; treat_equalities; auto|].
  subst; auto.
- assert (HC3 : collinear K M J /\ collinear K M L).
    {
    destruct (eq_dec_points J L);
    [subst; treat_equalities; split; Col|split; ColR].
    }
  destruct HC3 as [HC3 HC4].
  destruct (FCR_Col__eq' K M J A B) as [HKB HMA]; auto.
  destruct (FCR_Col__eq K M L D C) as [HKC HMD];
  [auto|auto|intro; treat_equalities; auto|].
  subst; auto.
Qed.

Lemma AreaQ_diffs U V J K L M X Y :
  AreaQ U V J K L M X Y -> U <> V /\ X <> Y.
Proof.
intros [A [B [C [D [M' [N' [P [Q [R [S [_ [_ [_ [HPQ [HQR HEQR]]]]]]]]]]]]]]].
destruct (EqR_diffs _ _ _ _ _ _ _ _ HEQR) as [_ [_ [HPQ' HQR']]].
split; intro; treat_equalities; auto.
Qed.

Lemma B8_4_quad2 U V F G H J K L M X Y Z :
  betweenNonStrict K H M -> K <> H -> H <> M -> betweenNonStrict F G L ->
  F <> G -> G <> L ->
  betweenNonStrict F J M -> F <> J -> J <> M -> betweenNonStrict K J L ->
  K <> J -> J <> L ->
  ~ collinear F K M -> Convex F K H G -> Convex G H M L ->
  AreaQ U V F K H G X Y -> AreaQ U V G H M L Y Z -> betweenNonStrict X Y Z ->
  AreaQ U V F K M L X Z.
Proof.
intros HKHM HKH HHM HFGL HFG HGL HFJM HFJ HJM HKJL HKJ HJL
       HNC1 HCv1 HCv2 HQ1 HQ2 HXYZ.
destruct (AreaQ_diffs U V F K H G X Y HQ1) as [HUV _].
assert (HFM : F <> M) by (intro; treat_equalities; auto).
assert (HKL : K <> L) by (intro; treat_equalities; auto).
assert (HNC2 : ~ collinear K M L) by (intro; apply HNC1; ColR).
assert (HNC3 : ~ collinear F L M) by (intro; apply HNC1; ColR).
assert (HNC4 : ~ collinear K F L) by (intro; apply HNC1; ColR).
assert (HOS1 : sameSide K M F L).
  {
  apply one_side_transitivity with J.
  - apply one_side_symmetry, invert_one_side, out_one_side;
    [left; intro; apply HNC2; ColR|apply bet_out; Between].
  - apply out_one_side; [left; intro; apply HNC2; ColR|apply bet_out; auto].
  }
assert (HOS2 : sameSide F L K M).
  {
  apply one_side_transitivity with J.
  - apply one_side_symmetry, invert_one_side, out_one_side;
    [left; intro; apply HNC3; ColR|apply bet_out; Between].
  - apply out_one_side; [left; intro; apply HNC3; ColR|apply bet_out; auto].
  }
assert (HNC5 : ~ collinear F L H)
  by (apply (one_side_not_col124 F L K H), l9_17 with M; auto).
assert (HNC6 : ~ collinear K M G)
  by (apply (one_side_not_col124 K M F G), l9_17 with L; auto).
assert (HT1 : ~ collinear F H G) by (intro; apply HNC5; ColR).
assert (HT2 : ~ collinear G M H) by (intro; apply HNC6; ColR).
assert (HT3 : ~ collinear G M L) by (intro; apply HNC3; ColR).
assert (HT4 : ~ collinear F M G) by (intro; apply HNC3; ColR).
destruct (inner_pasch F K L G J) as [x1 [Hx1 Hx1']]; auto.
assert (HFx1M : betweenNonStrict F x1 M)
  by (apply between_exchange4 with J; Between).
destruct (AreaT_exists U V G M H) as [p1 [q1 Ha]]; auto.
destruct (AreaT_extend3 U V G M H p1 q1 X Y Ha) as [Q [HXYQ [_ HT5]]].
destruct (AreaT_exists U V G M L) as [p2 [q2 Hb]]; auto.
destruct (AreaT_extend3 U V G M L p2 q2 Y Q Hb) as [Z' [HYQZ' [_ HT6]]].
destruct (AreaT_diffs U V G M H Y Q HT5) as [_ HYQ].
assert (HS1 : AreaQ U V F K M G X Q)
  by (apply (B8_4_paste2 U V F K H M G x1 X Y Q);
      try solve [assumption|Col|Between|AreaT]).
assert (HS2 : AreaQ U V K F G M X Q).
  {
  apply AreaQ_EqQ with F K M G; [left; Col|left; intro; apply HNC6; ColR|
                                 assumption|].
  apply EqQ_perm; [exists x1; split; Between|intro; apply HNC4; ColR|Col].
  }
assert (HXQZ' : betweenNonStrict X Q Z')
  by (apply outer_transitivity_between2 with Y; auto).
assert (HS3 : AreaQ U V K F L M X Z')
  by (apply (B8_4_paste2 U V K F G L M J X Q Z');
      try solve [assumption|Col|Between|AreaT]).
assert (HS4 : AreaQ U V G H M L Y Z')
  by (apply B8_4 with Q; try solve [assumption|Col|AreaT]).
apply AreaQ_cong with X Z'.
- apply AreaQ_EqQ with K F L M; [left; Col|left; Col|assumption|].
  apply EqQ_perm; [exists J; split; Between|Col|Col].
- apply l2_11 with Y Y; [apply outer_transitivity_between with Q; assumption|
                         assumption|Cong|].
  apply AreaQ_unique with U V G H M L; [left; Col|assumption|assumption].
Qed.

Lemma paste4 A B C D F G H J K L M P e m :
  EqQ A B m D F K H G -> EqQ D B e C G H M L ->
  betweenNonStrict A P C -> A <> P -> P <> C -> betweenNonStrict B P D ->
  B <> P -> P <> D ->
  betweenNonStrict K H M -> K <> H -> H <> M -> betweenNonStrict F G L ->
  F <> G -> G <> L ->
  betweenNonStrict B m D -> B <> m -> m <> D -> betweenNonStrict B e C ->
  B <> e -> e <> C ->
  betweenNonStrict F J M -> F <> J -> J <> M -> betweenNonStrict K J L ->
  K <> J -> J <> L ->
  EqQ A B C D F K M L.
Proof.
intros HE1 HE2 HAPC HAP HPC HBPD HBP HPD HKHM HKH HHM HFGL HFG HGL
       HBmD HBm HmD HBeC HBe HeC HFJM HFJ HJM HKJL HKJ HJL.
assert (HBD : B <> D) by (intro; treat_equalities; auto).
assert (HBC : B <> C) by (intro; treat_equalities; auto).
assert (HAC : A <> C) by (intro; treat_equalities; auto).
assert (HFM : F <> M) by (intro; treat_equalities; auto).
assert (HKL : K <> L) by (intro; treat_equalities; auto).
assert (HFL : F <> L) by (intro; treat_equalities; auto).
assert (HKM : K <> M) by (intro; treat_equalities; auto).
assert (HN1 := EqQ_ncol A B m D F K H G HE1).
assert (HN2 := EqQ_ncol D B e C G H M L HE2).
assert (HN3 := EqQ_ncol F K H G A B m D (proj1 (EqQ_sym _ _ _ _ _ _ _ _) HE1)).
assert (HN4 := EqQ_ncol G H M L D B e C (proj1 (EqQ_sym _ _ _ _ _ _ _ _) HE2)).
assert (HNC1 : ~ collinear B D A)
  by (destruct HN1 as [HN|HN]; intro; apply HN; ColR).
assert (HNC2 : ~ collinear B C D)
  by (destruct HN2 as [HN|HN]; intro; apply HN; ColR).
assert (HNC3 : ~ collinear F K M)
  by (destruct HN3 as [HN|HN]; intro; apply HN; ColR).
assert (HNC4 : ~ collinear A C B) by (intro; apply HNC1; ColR).
assert (HCv1 : Convex F K H G)
  by (destruct HE1 as [_ [_ [_ [_ [_ [_ [_ [_ [_ [[HCv _] _]]]]]]]]]]; auto).
assert (HCv2 : Convex G H M L)
  by (destruct HE2 as [_ [_ [_ [_ [_ [_ [_ [_ [_ [[HCv _] _]]]]]]]]]]; auto).
destruct (AreaT_exists B D B D A) as [X [Y HT1]]; auto.
destruct (AreaT_exists B D B C D) as [p [q HT2]]; auto.
destruct (AreaT_extend B D B C D p q X Y HT2) as [W [HXYW HT2']].
assert (HQ1  : AreaQ B D A B m D X Y)
  by (apply (AreaQ_AreaT B D A B m D X Y); auto).
assert (HQ2  : AreaQ B D D B e C Y W)
  by (apply (AreaQ_AreaT B D D B e C Y W); auto).
assert (HQ3  : AreaQ B D F K H G X Y) by (apply AreaQ_EqQ with A B m D; auto).
assert (HQ4  : AreaQ B D G H M L Y W) by (apply AreaQ_EqQ with D B e C; auto).
assert (HQ5  : AreaQ B D F K M L X W)
  by (apply (B8_4_quad2 B D F G H J K L M X Y W); auto).
assert (HT3  : AreaT B D D B A X Y) by AreaT.
assert (HT4 : AreaT B D D B C Y W) by AreaT.
assert (HQ6 : AreaQ B D D A B C X W)
  by (apply B8_4 with Y; [exists P; split; Between|Col|Col|auto..]).
assert (HQ7 : AreaQ B D A B C D X W)
  by (apply AreaQ_rot; [exists P; split; Between|left; Col|left; auto|auto]).
apply (B8_3_Q B D A B C D F K M L X W X W);
[left; auto|left; Col|auto|auto|Cong].
Qed.

Lemma EqQ_bet__EqT A B C D a b c d :
  ~ collinear A B D -> ~ collinear a b d -> betweenNonStrict B C D ->
  betweenNonStrict b c d ->
  EqQ A B C D a b c d -> EqT A B D a b d.
Proof.
intros HNC1 HNC2 HB1 HB2 HQ.
assert (HAB : A <> B) by (intro; subst; apply HNC1; Col).
assert (HNC3 : ~ collinear A C B \/ ~ collinear A C D).
  {
  destruct (col_dec A C B) as [HCol|]; [right; intro|left; auto].
  assert (HAC : A <> C) by (intro; subst; apply HNC1; Col).
  apply HNC1; ColR.
  }
assert (HNC4 : ~ collinear a c b \/ ~ collinear a c d).
  {
  destruct (col_dec a c b) as [HCol|]; [right; intro|left; auto].
  assert (Hac : a <> c) by (intro; subst; apply HNC2; Col).
  apply HNC2; ColR.
  }
destruct (AreaQ_exists A B A B C D) as [X [Y HA1]];
[auto|exists C; split; Between|auto|].
assert (HA2 : AreaQ A B a b c d X Y) by (apply AreaQ_EqQ with A B C D; auto).
apply (AreaQ_AreaT A B A B C D X Y) in HA1; [|Col|auto].
apply (AreaQ_AreaT A B a b c d X Y) in HA2; [|Col|auto].
assert (HT : EqT B D A b d a) by (apply (B8_3_T A B B D A b d a X Y X Y); Cong).
assert (HNC5 : ~ collinear B D A) by Col.
assert (HNC6 : ~ collinear b d a) by Col.
apply EqT_trans with B D A; [destruct (B6_3 A B D) as [HT' _]; auto|].
apply EqT_trans with b d a;
[auto|destruct (B6_3 b d a) as [_ [_ [HT' _]]]; auto].
Qed.

End Beeson.