Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.saccheri.
Require Import GeoCoq.Main.Tarski_dev.Ch13_1_projections.
Require Import GeoCoq.Main.Meta_theory.Continuity.grad.

(** This development is inspired by The Foundations of Geometry and the
    Non-Euclidean Plane, by George E Martin, chapter 22 *)

Section Archimedes.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** For every m, there exists n such that A0Dm = A0An - E0En = n(A0A1 - E0E1)
    (m=n) *)

Lemma t22_18_aux1 : forall A0 A1 E0 E1 D1 D,
  betweenNonStrict A0 D1 A1 -> congruent E0 E1 A1 D1 ->
  Grad A0 D1 D ->
  exists A E, Grad2 A0 A1 A E0 E1 E /\ congruent E0 E A D /\
              betweenNonStrict A0 D A.
Proof.
intros A0 A1 E0 E1 D1 D HBet HCong HG.
induction HG as [|A0 C1 C C' HG IH HBet1 HCong1];
[exists A1, E1; repeat split; [apply grad2_init|Cong|assumption]|].
destruct IH as [A [E [HG2 [HCong2 HBet2]]]]; [assumption..|].
destruct (segment_construction A0 A A0 A1) as [A' [HBet3 HCong3]].
destruct (segment_construction E0 E E0 E1) as [E' [HBet4 HCong4]].
exists A', E'.
assert (HBet5 : betweenNonStrict A0 C' A').
  {
  assert (HBet5 : betweenNonStrict A0 C A') by eBetween.
  assert (HBet6 : betweenNonStrict C C' A'); [|eBetween].
  apply grad2__grad123, grad__bet in HG2.
  apply grad__bet in HG.
  destruct (eq_dec_points A0 C); [treat_equalities; Between|].
  destruct (eq_dec_points C C'); [treat_equalities; Between|].
  destruct (eq_dec_points A' C) as [|HA'C].
  - subst A'.
    assert (HAC : A = C) by (apply (between_equality _ _ A0); Between).
    treat_equalities; Between.
  - apply l6_13_1; [destruct (l6_2 C' A' A0 C); Between|].
    apply (le_transitivity _ _ A A').
    + apply (l5_6 A0 C1 A0 A1); Cong; exists C1; split; Cong.
    + destruct (l5_12_a C A A'); eBetween.
  }
repeat split; [apply grad2_stab with A E; Cong| |assumption].
assert (HD : lessEqual E0 E1 A A')
  by (apply (l5_6 E0 E1 A1 A0); Cong; exists C1; split; Between).
destruct HD as [D [HBet6 HCong6]].
apply (cong_transitivity _ _ C D).
- apply (l2_11 _ E _ _ A); Cong; eBetween.
  apply cong_transitivity with E0 E1; assumption.
- assert (HBet7 : betweenNonStrict C D A') by eBetween.
  apply (l4_3 _ _ A' _ _ C); Cong; eBetween.
  apply (cong_transitivity _ _ A0 C1); Cong.
  apply cong_left_commutativity, (l4_3 _ _ A _ _ A1); Between; Cong.
  apply cong_transitivity with E0 E1; Cong.
Qed.

(** The Saccheri quadrilateral A0 B0 B1 A1 can be extended along A0 A1. *)

Lemma sac_bet__sac_ex : forall A0 B0 B1 A1 A,
  saccheri A0 B0 B1 A1 -> betweenNonStrict A0 A1 A ->
  exists B, saccheri A0 B0 B A.
Proof.
intros A0 B0 B1 A1 A HSac HBet.
destruct (sac_distincts A0 B0 B1 A1 HSac) as [HA0B0 [HB0B1 [HB1A1 [HA1A0 _]]]].
assert (HA0A : A0 <> A) by (intro; treat_equalities; auto).
destruct (l10_15 A0 A1 A B0) as [P [HPerp HOS]];
[Col|apply par_strict_not_col_1 with B1, sac__pars1423, HSac|].
destruct (perp_distinct A0 A1 P A HPerp) as [_ HPA].
destruct (l6_11_existence A A0 B0 P) as [B [HOut HCong]]; [auto|auto|].
exists B.
destruct HSac as [HPer1 [HPer2 [HCong' HOS']]].
repeat split; [| |Cong|].
- apply (per_col _ _ A1); Col.
- apply perp_per_2, (perp_col1 _ _ _ P); [|Col|Col].
  + intro; subst B; apply HA0B0, (cong_identity A0 B0 A); Cong.
  + apply perp_comm, (perp_col _ A1); Col.
- apply invert_one_side, (out_out_one_side _ _ _ P); [|apply l6_6; auto].
  apply invert_one_side, (col_one_side _ A1); Col.
Qed.

(** For every n, B0Bn is lower than or equal to n times B0B1 *)

Lemma t22_18_aux2 : forall A0 A1 B0 B1 A B E,
  saccheri A0 B0 B1 A1 ->
  Grad2 A0 A1 A B0 B1 E -> saccheri A0 B0 B A -> lessEqual B0 B B0 E.
Proof.
intros A0 A1 B0 B1 A B E HSac1 HG.
revert B.
induction HG as [A0 A1 B0 B1
                |A0 A1 A A' B0 B1 E E' HG IH HBet1 HCong1 HBet2 HCong2].
- intros B HSac.
  assert (HB : B = B1); [|subst B; Le].
  destruct (sac_distincts A0 B0 B1 A1 HSac1)
    as [HA0B0 [HB0B1 [HB1A1 [HA1A0 _]]]].
  destruct HSac1 as [HPer1 [HPer2 [HCong1 HOS1]]].
  destruct HSac as [_ [HPer3 [HCong3 HOS3]]].
  apply (l6_11_uniqueness A1 A0 B0 B1); Cong; [|apply out_trivial; auto].
  apply (col_one_side_out _ A0).
  + apply col_permutation_2, cop_per2__col with A0; Perp.
    apply coplanar_perm_3, coplanar_trans_1 with B0; Cop.
    apply not_col_permutation_2, one_side_not_col123 with B1; assumption.
  + apply (one_side_transitivity _ _ _ B0); Side.
- intros B' HSac'.
  assert (HBet : betweenNonStrict A0 A1 A)
    by (apply grad__bet, (grad2__grad123 _ _ _ B0 B1 E), HG).
  destruct (sac_bet__sac_ex A0 B0 B1 A1 A HSac1 HBet) as [B HSac].
  assert (HLe := IH HSac1 B HSac).
  destruct (segment_construction B0 B E E') as [C [HBet3 HCong3]].
  assert (HAA' : A <> A').
    {
    intro; subst A'.
    destruct (sac_distincts A0 B0 B1 A1 HSac1) as [_ [_ [_ [HA1A0 _]]]].
    apply HA1A0, (cong_identity A0 A1 A); assumption.
    }
  assert (HCong4 : congruent B0 B1 B B').
    {
    apply (cong2_sac2__cong A0 B0 B1 A1 A B B' A');
    [assumption| | |assumption].
    - apply (cop_sac2__sac A0 B0 B A B' A'); Cop.
    - destruct HSac as [_ [_ [HC _]]]; Cong.
    }
  apply (le_transitivity _ _ B0 C).
  + apply (triangle_inequality B0 B B' C); [assumption|CongR].
  + apply (bet2_le2__le1346 _ B _ _ E); Le.
Qed.

Lemma t22_18 :
  archimedes_axiom ->
  forall A0 B0 B1 A1, saccheri A0 B0 B1 A1 -> ~ lessThan B0 B1 A1 A0.
Proof.
intros Harchi A0 B0 B1 A1 HSac [[D1 [HBet HCong]] HNCong].
destruct (segment_construction A0 D1 A0 B0) as [C0 [HBet2 HCong2]].
destruct (segment_construction A0 C0 A0 B0) as [C [HBet3 HCong3]].
assert (HLtC : forall D, Grad A0 D1 D -> lessThan A0 D A0 C).
  {
  intros D HG.
  destruct (t22_18_aux1 A0 A1 B0 B1 D1 D) as [A [E [HG2 [HCong4 HBet4]]]];
  [Between|assumption..|].
  assert (HBet5 := grad__bet _ _ _ (grad2__grad123 A0 A1 A B0 B1 E HG2)).
  destruct (sac_bet__sac_ex A0 B0 B1 A1 A HSac HBet5) as [B HSac2].
  assert (HLe : lessEqual B0 B B0 E)
    by (apply (t22_18_aux2 A0 A1 B0 B1 A); auto).
  assert (HLe2 : lessEqual B0 B A A0).
    {
    apply (le_transitivity _ _ B0 E); [assumption|].
    apply (l5_6 A D A A0); Cong; destruct (l5_12_a A D A0); Between.
    }
  destruct HLe2 as [Q [HBet6 HCong6]].
  apply (le1234_lt__lt _ _ A0 Q).
  - apply (bet2_le2__le1245 _ _ A _ _ A); Between; Le.
    apply (l5_6 B0 B B0 E); Cong.
  - clear dependent D; clear dependent E.
    destruct (sac_distincts A0 B0 B A HSac2) as [HA0B0 [HB0B [HBA [HAA0 _]]]].
    assert (HCongS : congruent A0 B0 B A)
      by (destruct HSac2 as [_ [_ [HC _]]]; auto).
    destruct (l6_11_existence A0 A0 B0 A) as [B0' [HOut2 HCong4]]; [auto..|].
    destruct (segment_construction A0 B0' B0 B) as [B' [HBet7 HCong7]].
    destruct (segment_construction B0' B' B A) as [A' [HBet8 HCong8]].
    assert (HB0'A0 : B0' <> A0) by (destruct HOut2 as [HB _]; auto).
    assert (HB0'B' : B0' <> B') by (intro; treat_equalities; auto).
    assert (HLe3 : lessEqual A0 A A0 A').
      {
      destruct (segment_construction A0 B0' B0 A) as [B'' [HBet9 HCong9]].
      apply (le_transitivity _ _ A0 B'').
      - apply (triangle_inequality_2 _ B0 _ _ B0'); Cong.
      - apply (bet2_le2__le1346 _ B0' _ _ B0'); Le.
        + apply (outer_transitivity_between _ _ B'); auto.
        + apply (l5_6 B0 A B0' A'); Cong.
          apply (triangle_inequality_2 _ B _ _ B'); Cong.
      }
    assert (HLe4 : lessEqual B0 B A' B0')
      by (apply (l5_6 B0' B' B0' A'); Cong; destruct (l5_12_a B0' B' A'); auto).
    destruct HLe4 as [Q' [HBet9 HCong9]].
    assert (HBet10 : betweenNonStrict A0 B0' A')
      by (apply (outer_transitivity_between _ _ B'); Between).
    apply (le1234_lt__lt _ _ A0 Q').
    + apply (bet2_le2__le1245 _ _ A' _ _ A); eBetween.
      apply cong__le, (cong_transitivity _ _ B0 B); Cong.
    + assert (HCong10 : congruent B0' Q' A0 B0).
        {
        apply (cong_transitivity _ _ A B); [|Cong].
        apply (cong_transitivity _ _ A' B'); [|Cong].
        assert (HCong10 : congruent B0' B' A' Q')
          by (apply (cong_transitivity _ _ B0 B); auto).
        destruct (bet_dec B0' Q' B') as [HBet11|HNBet].
        - apply (l4_3 _ _ B' _ _ Q'); Cong; eBetween.
        - assert (HQ'B0' : Q' <> B0') by (intro; subst; apply HNBet; Between).
          assert (HA'B0' : A' <> B0') by (intro; treat_equalities; auto).
          assert (HOut3 : onRay B0' B' Q')
            by (apply (l6_7 _ _ A'); [|apply l6_6]; apply bet_out; Between).
          assert (HBet11 : betweenNonStrict B0' B' Q')
            by (apply out2__bet; [assumption|apply not_bet_out; Col]).
          apply (l2_11 _ B' _ _ Q'); Cong; eBetween.
        }
      assert (HBet11 : betweenNonStrict A0 D1 C) by eBetween.
      apply (cong2_lt__lt D1 C A0 C); Cong; [split|].
      * destruct (l5_12_a A0 D1 C); auto.
      * intro HCong11.
        assert (HD1A0 : D1 = A0) by (apply (between_cong C); Between; Cong).
        treat_equalities; Cong.
      * apply (l2_11 _ C0 _ _ B0'); eBetween;
        apply cong_transitivity with A0 B0; Cong.
  }
destruct (Harchi A0 D1 A0 C) as [D [HG HLe]]; [intro; treat_equalities; auto|].
apply (le__nlt A0 C A0 D); [|apply HLtC, HG].
apply grad__le in HG; assumption.
Qed.

Lemma t22_19 :
  archimedes_axiom ->
  forall A B C D, saccheri A B C D -> ~ obtuse A B C.
Proof.
intros Harchi A B C D HSac HObt.
apply (t22_18 Harchi _ _ _ _ (sac_perm _ _ _ _ HSac)).
apply lt_left_comm; apply <- lt_sac__obtuse; auto.
Qed.

Lemma archi__obtuse_case_elimination :
  archimedes_axiom ->
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals.
Proof.
intros Harchi Hoah.
destruct ex_saccheri as [A [B [C [D HSac]]]].
apply (t22_19 Harchi A B C D HSac), (Hoah A B C D HSac).
Qed.

Lemma t22_23_aux : forall A B C M N L,
  ~ collinear A M N -> rightAngle B C A -> A <> C -> midpoint M A B ->
  rightAngle M N A -> collinear A C N -> midpoint M N L ->
  betweenNonStrict A N C /\ lambert N L B C /\ congruent B L A N.
Proof.
intros A B C M N L HNCol HPerC HAC HM HPerN HColN HN.
assert (HAM : A <> M) by (intro; subst; Col).
assert (HMN : M <> N) by (intro; subst; Col).
assert (HAN : A <> N) by (intro; subst; Col).
assert (HMB : M <> B) by (intro; treat_equalities; auto).
assert (HML : M <> L) by (intro; treat_equalities; auto).
assert (HAB : A <> B) by (intro; treat_equalities; auto).
assert (HBet : betweenNonStrict A N C)
  by (apply per23_preserves_bet with M B; Perp; Col; Between).
destruct (l11_49 A M N B M L) as [HCong1 [HCongA1 HCongA2]]; auto with cong;
[apply l11_14; Between|].
assert (HBL : B <> L) by (intro; treat_equalities; auto).
repeat split; Cong.
- intro; treat_equalities; auto.
- intro; subst C; apply HNCol; apply midpoint_col in HM; ColR.
- intro; subst C; apply HNCol.
  assert (HCol : collinear B M N) by (apply cop_per2__col with A; Perp; Cop).
  apply midpoint_col in HM; ColR.
- apply per_col with A; Col.
  apply l8_2, per_col with M; Col; Perp.
- apply l8_2, per_col with A; Col.
- apply l11_17 with M N A; auto.
  apply (l11_10 M N A M L B); auto; try (apply out_trivial; auto).
  apply l6_6, bet_out; Between.
- apply coplanar_perm_16, col_cop__cop with M; Col.
  apply coplanar_perm_12, col_cop__cop with A; Col; Cop.
Qed.

Lemma t22_23 :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C M N L,
    ~ collinear A M N -> rightAngle B C A -> A <> C -> midpoint M A B ->
    rightAngle M N A -> collinear A C N -> midpoint M N L ->
    betweenNonStrict A N C /\ lessEqual N C A N /\ lessEqual L N B C.
Proof.
intros HNob A B C M N L HNCol HPerC HAC HM HPerN HColN HN.
destruct (t22_23_aux A B C M N L) as [HBet [HLam HCong]]; [assumption..|].
split; [assumption|].
assert (HLBC : ~ obtuse L B C)
  by (intro; apply HNob, (lam_obtuse__oah N L B C); assumption).
assert (HOS1 : sameSide N L B C) by (apply lam__os; assumption).
assert (HOS2 : sameSide N C B L) by (apply lam__os, lam_perm; assumption).
destruct HLam as [HNL [HLB [HBC [HNC [HPer1 [HPer2 [HPer3 HCop]]]]]]].
destruct (angle_partition L B C) as [HAcute|[HPer|HObtuse]]; trivial.
- split; apply lt__le.
  + apply (cong2_lt__lt N C B L); Cong.
    apply lta_os_per2__lt; Perp; Side.
    apply lta_left_comm, acute_per__lta; auto.
  + apply lt_left_comm, lta_os_per2__lt; Side; apply acute_per__lta; auto.
- split; apply cong__le.
  + apply cong_transitivity with B L; [|assumption].
    apply conga_per2_os__cong; Perp; Side; apply l11_16; Perp.
  + apply cong_left_commutativity.
    apply conga_per2_os__cong; Perp; Side; apply l11_16; Perp.
- exfalso; auto.
Qed.

(** For every n, 2^n times B0C0 is lower than or equal to BnCn. B0 is
    introduced twice for the induction tactic to work properly. *)

Lemma t22_24_aux :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B0 B00 C0 B C E,
    ~ collinear A B0 C0 -> perpendicular A C0 B0 C0 -> B0 = B00 ->
    GradExp2 A B0 B B00 C0 E -> perpendicular A C0 B C -> collinear A C0 C ->
    lessEqual B0 E B C.
Proof.
intros HNob A B0 B00 C0 B C E HNCol HPerp0 Heq HGE.
revert C.
induction HGE as [A B0 B00 C0
                 |A B0 B B' B00 C0 E E' HGE IH HBet1 HCong1 HBet2 HCong2];
subst B00.
- intros C HPerp HCol.
  assert (HC : C = C0) by (apply (l8_18_uniqueness A C0 B0); Col).
  subst C; Le.
- intros C' HPerp' HCol'.
  apply gradexp2__gradexp123, gradexp__grad, grad__bet in HGE.
  destruct (perp_distinct A C0 B0 C0 HPerp0) as [HAC0 HB0C0].
  assert (HAB0 : A <> B0) by (intro; subst; Col).
  assert (HAB : A <> B) by (intro; treat_equalities; auto).
  destruct (l8_18_existence A C0 B) as [C [HCol HPerp]];
  [intro; apply HNCol; ColR|].
  assert (HLe : lessEqual B0 E B C) by (apply IH; trivial).
  destruct (symmetric_point_construction C B) as [D HD].
  apply le_transitivity with D C.
  + apply bet2_le2__le1346 with E B; Between; apply (l5_6 B0 E B C); Cong.
  + destruct (perp_distinct A C0 B C HPerp) as [_ HBC].
    destruct (perp_distinct A C0 B' C' HPerp') as [_ HB'C'].
    assert (HAB' : A <> B') by (intro; treat_equalities; auto).
    assert (HAC : A <> C).
      {
      intro; subst C; apply HAC0.
      apply (l8_18_uniqueness A C0 B0); Col.
      apply perp_right_comm, perp_col1 with B; Perp; Col.
      }
    assert (HAC' : A <> C').
      {
      intro; subst C'; apply HAC0.
      apply (l8_18_uniqueness A C0 B0); Col.
      apply perp_right_comm, perp_col1 with B'; Perp; ColR.
      }
    assert (HPer : rightAngle A C B)
      by (apply perp_per_1, perp_left_comm, perp_col with C0; assumption).
    destruct (t22_23 HNob A B' C' B C D) as [_ []]; Perp.
    * apply per_not_col in HPer; Col.
    * apply perp_per_1, perp_col1 with C0; Perp.
    * split; auto.
    * ColR.
Qed.

(** For every n, it is possible to get Bn and Cn *)

Lemma t22_24_aux1 : forall A B0 C0 E,
  ~ collinear A B0 C0 -> perpendicular A C0 B0 C0 -> GradExp B0 C0 E ->
  exists B C, GradExp2 A B0 B B0 C0 E /\ perpendicular A C0 B C /\
              collinear A C0 C.
Proof.
intros A B0 C0 E HNCol HPerp0 HGE.
induction HGE as [B0 C0|B0 C0 E E' HGE IH HBet HCong];
[exists B0, C0; repeat (split; Col); apply gradexp2_init|].
destruct IH as [B [C [HGE2 [HPerp HCol]]]]; [assumption..|].
destruct (segment_construction A B A B) as [B' [HBet' HCong']].
exists B'.
destruct (l8_18_existence A C0 B') as [C' [HCol' HPerp']].
- apply gradexp2__gradexp123, gradexp__grad, grad__bet in HGE2.
  destruct (perp_distinct A C0 B0 C0 HPerp0) as [HAC0 _].
  assert (HAB0 : A <> B0) by (intro; subst; Col).
  assert (HAB : A <> B) by (intro; treat_equalities; auto).
  intro; apply HNCol; ColR.
- exists C'; split; [apply gradexp2_stab with B E; Cong|split; assumption].
Qed.

Lemma t22_24 : archimedes_axiom -> aristotle_s_axiom.
Proof.
intros Harchi P Q D A B0 HNCol HAcute0.
destruct (l8_18_existence A D B0) as [C0 [HColD HPerpD]]; [Col|].
assert (HAC0 : A <> C0)
  by (intro; subst C0; apply (acute_not_per D A B0); Perp).
assert (HNCol0 : ~ collinear A B0 C0) by (intro; apply HNCol; ColR).
assert (HPerp0 := perp_col A D B0 C0 C0 HAC0 HPerpD HColD).
destruct (perp_distinct A D B0 C0 HPerpD) as [HAD HB0C0].
assert (HAB0 : A <> B0) by (intro; subst; Col).
destruct (eq_dec_points P Q) as [|HPQ].
- subst Q; exists C0, B0.
  split; [apply l6_6, acute_col_perp__out with B0; [apply acute_sym| |]; auto|].
  split; [apply out_trivial; auto|].
  repeat split; Perp; Le.
  intro; treat_equalities; auto.
- destruct (segment_construction P Q P Q) as [Q' [HBetQ HCongQ]].
  destruct (reach__ex_gradexp_le B0 C0 P Q') as [E [HGE HLe]];
  [apply Harchi; auto|].
  destruct (t22_24_aux1 A B0 C0 E) as [B [C [HGE2 [HPerp HCol]]]];
  [assumption..|].
  assert (HBet : betweenNonStrict A B0 B)
    by (apply gradexp2__gradexp123, gradexp__grad, grad__bet in HGE2;
        assumption).
  assert (HAB : A <> B) by (intro; treat_equalities; auto).
  assert (HOut : onRay A B0 B) by (apply bet_out; auto).
  assert (HAcute : acute D A B).
    {
    apply (acute_conga__acute D A B0); [assumption|].
    apply out2__conga; [apply out_trivial; auto|apply l6_6, HOut].
    }
  assert (HAC : A <> C).
    {
    intro; subst C; apply (acute_not_per D A B); [assumption|].
    apply perp_per_1, perp_col with C0; Col.
    }
  assert (HLt : lessThan P Q P Q').
    {
    split; [destruct (l5_12_a P Q Q' HBetQ); assumption|].
    intro HCong1.
    assert (HQQ' : Q = Q') by (apply (between_cong P); assumption).
    subst Q'; apply HPQ, (cong_identity P Q Q); Cong.
    }
  exists C, B; split.
  + apply l6_6, acute_col_perp__out with B;
    [apply acute_sym; assumption|ColR|apply perp_col with C0; Col].
  + split; [assumption|split].
    * apply perp_per_1, perp_left_comm, perp_col with C0; assumption.
    * apply le3456_lt__lt with P Q'; [assumption|].
      apply le_transitivity with B0 E; [assumption|].
      apply le_right_comm, t22_24_aux with A B0 C0; trivial.
      apply archi__obtuse_case_elimination; assumption.
Qed.

End Archimedes.