Require Export GeoCoq.Main.Annexes.plane.

Section T10.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma is_image_is_image_spec : forall P P' A B,
  A <> B -> (reflection P' P A B <-> reflectionStrict P' P A B).
Proof.
intros P P' A B HAB; split; [|intro H; left; split; easy].
intro HE; destruct HE as [[_ H]|[HF _]];[exact H|easy].
Qed.

Lemma l10_2_uniqueness : forall A B P P1 P2,
  reflection P1 P A B -> reflection P2 P A B -> P1 = P2.
Proof.
intros A B P P1 P2 HP1 HP2.
destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct HP1 as [[HAA _]|[_ HM1]]; [contradiction|].
  destruct HP2 as [[HAA _]|[_ HM2]]; [contradiction|].
  apply (symmetric_point_uniqueness P A P1 P2); assumption.
- rewrite -> (is_image_is_image_spec) in HP1, HP2 by apply HAB.
  destruct HP1 as [[X [HM1 HCX]] HPE1], HP2 as [[Y [HM2 HCY]] HPE2].
  assert (HF : forall P' Z, midpoint Z P P' -> collinear A B Z ->
                 perpendicular A B P P' \/ P = P' ->
                 (collinear A B P /\ Z = P) \/
                 (~ collinear A B P /\ perpendicular A B P Z)).
    {
    intros P' Z HM HCZ [HPM|HE]; [right|left].
    - destruct (perp_distinct A B P P' HPM) as [_ HPP'].
      assert (HPZ : P <> Z) by (assert_diffs; auto).
      assert (HPABPZ : perpendicular A B P Z)
        by (apply (perp_col2_bis A B P P' P Z HPM); [Col|Col|assumption]).
      destruct (l8_16_1 A B P A Z HCZ (col_trivial_3 A B) HPABPZ) as [HNC _].
      split; assumption.
    - subst P'; apply l7_3 in HM; subst Z; split; [assumption|reflexivity].
    }
  assert (HXY : X = Y).
    {
    destruct (HF P1 X HM1 HCX HPE1) as [[HC1 HE1]|[HNC1 HPX]];
    destruct (HF P2 Y HM2 HCY HPE2) as [[HC2 HE2]|[HNC2 HPY]];
    [congruence|contradiction|contradiction|].
    apply (l8_18_uniqueness A B P X Y); assumption.
    }
  subst Y; apply (symmetric_point_uniqueness P X P1 P2); assumption.
Qed.

Lemma l10_2_uniqueness_spec : forall A B P P1 P2,
  reflectionStrict P1 P A B -> reflectionStrict P2 P A B -> P1 = P2.
Proof.
intros A B P P1 P2 HP1 HP2.
assert (HR1 := HP1); destruct HR1 as [_ [HPM1|HE1]].
- assert_diffs; apply (l10_2_uniqueness A B P);
    apply is_image_is_image_spec; assumption.
- assert (HR2 := HP2); destruct HR2 as [_ [HPM2|HE2]]; [|congruence].
  assert_diffs; apply (l10_2_uniqueness A B P);
  apply is_image_is_image_spec; assumption.
Qed.

Lemma l10_2_existence_spec : forall A B P,
  exists P', reflectionStrict P' P A B.
Proof.
intros A B P; destruct (col_dec A B P) as [HC|HNC].
- exists P; split; [|right; reflexivity].
  exists P; split; [apply l7_3_2|assumption].
- destruct (l8_18_existence A B P HNC) as [X [HCX HPM]].
  destruct (symmetric_point_construction P X) as [P' HMP'].
  assert (HPP' : P <> P') by (assert_diffs; auto).
  exists P'; unfold reflectionStrict; split; [exists X; split; assumption|].
  left; apply (perp_col2_bis A B P X P P' HPM); [Col|Col|assumption].
Qed.

Lemma l10_2_existence : forall A B P,
  exists P', reflection P' P A B.
Proof.
intros A B P; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct (symmetric_point_construction P A) as [P' HM].
  exists P'; right; split; [reflexivity|assumption].
- destruct (l10_2_existence_spec A B P) as [P' HP'].
  exists P'; left; split; assumption.
Qed.

Lemma l10_4_spec : forall A B P P',
  reflectionStrict P P' A B -> reflectionStrict P' P A B.
Proof.
intros A B P P' HP; destruct HP as [[X [HM HCX]] [HPM|HE]].
- split; [exists X; split; [apply l7_2; assumption|assumption]|].
  left; apply perp_right_comm; assumption.
- split; [exists X; split; [apply l7_2; assumption|assumption]|].
  right; auto.
Qed.

Lemma l10_4 : forall A B P P', reflection P P' A B -> reflection P' P A B.
Proof.
intros A B P P' HP; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct HP as [[HAA _]|[HF HM]]; [contradiction|].
  right; split; [reflexivity|apply l7_2; assumption].
- rewrite -> (is_image_is_image_spec) in HP by apply HAB.
  apply is_image_is_image_spec; [apply HAB|].
  apply (l10_4_spec A B P P'); assumption.
Qed.

Lemma l10_5 : forall A B P P' P'',
  reflection P' P A B -> reflection P'' P' A B -> P = P''.
Proof.
intros A B P P' P'' HP HP0; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct HP as [[HAA _]|[_ HM]]; [contradiction|].
  destruct HP0 as [[HAA _]|[_ HM0]]; [contradiction|].
  apply (symmetric_point_uniqueness P' A P P'');
  [apply l7_2; assumption|assumption].
- rewrite -> (is_image_is_image_spec) in HP by apply HAB.
  rewrite -> (is_image_is_image_spec) in HP0 by apply HAB.
  apply (l10_2_uniqueness A B P' P P'').
  + apply (l10_4 A B P' P); apply is_image_is_image_spec; assumption.
  + apply is_image_is_image_spec; assumption.
Qed.

Lemma l10_6_uniqueness : forall A B P P1 P2,
  reflection P P1 A B -> reflection P P2 A B -> P1 = P2.
Proof.
intros A B P P1 P2 HP1 HP2; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct HP1 as [[HAA _]|[_ HM1]]; [contradiction|].
  destruct HP2 as [[HAA _]|[_ HM2]]; [contradiction|].
  apply (symmetric_point_uniqueness P A P1 P2);
  [apply l7_2; assumption|apply l7_2; assumption].
- apply (l10_2_uniqueness A B P P1 P2);
  [apply (l10_4 A B P P1)|apply (l10_4 A B P P2)]; assumption.
Qed.

Lemma l10_6_uniqueness_spec : forall A B P P1 P2,
  reflectionStrict P P1 A B -> reflectionStrict P P2 A B -> P1 = P2.
Proof.
intros A B P P1 P2 HP1 HP2.
assert (HR1 := HP1); destruct HR1 as [_ [HPM1|HE1]].
- assert_diffs; apply (l10_6_uniqueness A B P P1 P2);
  apply is_image_is_image_spec; assumption.
- assert (HR2 := HP2); destruct HR2 as [_ [HPM2|HE2]]; [|subst; reflexivity].
  assert_diffs; apply (l10_6_uniqueness A B P P1 P2);
  apply is_image_is_image_spec; assumption.
Qed.

Lemma l10_6_existence_spec : forall A B P',
  A <> B -> exists P, reflectionStrict P' P A B.
Proof.
intros A B P' HAB.
destruct (l10_2_existence_spec A B P') as [P HP].
exists P; apply (l10_4_spec A B P P'); assumption.
Qed.

Lemma l10_6_existence : forall A B P', exists P, reflection P' P A B.
Proof.
intros A B P'.
destruct (l10_2_existence A B P') as [P HP].
exists P; apply (l10_4 A B P P'); assumption.
Qed.

Lemma l10_7 : forall A B P P' Q Q',
  reflection P' P A B -> reflection Q' Q A B -> P' = Q' -> P = Q.
Proof.
intros A B P P' Q Q' HP HQ HE; subst Q'.
apply (l10_2_uniqueness A B P' P Q);
[apply (l10_4 A B P' P)|apply (l10_4 A B P' Q)]; assumption.
Qed.

Lemma l10_8 : forall A B P, reflection P P A B -> collinear P A B.
Proof.
intros A B P HP; destruct (eq_dec_points A B) as [HAB|HAB]; [subst B; Col|].
unfold reflection in HP; unfold reflectionStrict in HP.
destruct HP as [[HAB' [[X [HM HCX]] _]]|[HF HM]]; [|subst B; Col].
apply l7_3 in HM; subst X; Col.
Qed.

Lemma is_image_spec_col_cong : forall A B P P' X,
  reflectionStrict P P' A B -> collinear A B X -> congruent P X P' X.
Proof.
intros A B P P' X HP HColX.
destruct HP as [[M [HM HColM]] [HPM|HE]]; [|subst P'; apply cong_reflexivity].
destruct (eq_dec_points M X) as [HMX|HMX];
[subst X; destruct HM as [_ HC]; Cong|].
assert (HPM' : P <> M) by (assert_diffs; auto).
assert (HPABPM : perpendicular A B P M)
  by (apply (perp_col2_bis A B P' P P M HPM); [Col|Col|assumption]).
destruct (l8_16_1 A B P X M HColM HColX HPABPM) as [HNCP HPerX].
apply l8_2 in HPerX.
destruct HPerX as [Q [HMQ HCQ]].
treat_equalities; Cong.
Qed.

Lemma midpoint_preserves_per : forall A B C A1 B1 C1 M,
  rightAngle A B C ->
  midpoint M A A1 ->
  midpoint M B B1 ->
  midpoint M C C1 ->
  rightAngle A1 B1 C1.
Proof.
intros A B C A1 B1 C1 M HPer HMA HMB HMC.
destruct HPer as [C' [HMC' HCC']].
destruct (symmetric_point_construction C' M) as [C1' HMC1'].
exists C1'; split.
- apply (symmetry_preserves_midpoint C B C' C1 B1 C1' M); assumption.
- apply (l7_16 A C A C' A1 C1 A1 C1' M); assumption.
Qed.

Lemma is_image_spec_rev : forall P P' A B,
  reflectionStrict P P' A B -> reflectionStrict P P' B A.
Proof.
intros P P' A B HP; unfold reflectionStrict in HP.
destruct HP as [[M [HM HCol]] [HPM|HE]].
- split; [exists M; split; [assumption|Col]|].
  left; apply perp_left_comm; assumption.
- split; [exists M; split; [assumption|Col]|].
  right; assumption.
Qed.

Lemma is_image_rev : forall P P' A B,
  reflection P P' A B -> reflection P P' B A.
Proof.
intros P P' A B HP; unfold reflection in HP.
destruct HP as [[HAB HRL]|[HF HMP]].
- left; split; [apply swap_diff; assumption|].
  apply is_image_spec_rev; assumption.
- subst B; right; split; [reflexivity|assumption].
Qed.

Lemma col__image_spec : forall A B X,
  collinear A B X -> reflectionStrict X X A B.
Proof.
intros A B X HCol.
split; [exists X; split; [apply l7_3_2|assumption]|right; reflexivity].
Qed.

Lemma image_triv : forall A B,
  reflection A A A B.
Proof.
intros A B; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; right; split; [reflexivity|apply l7_3_2].
- left; split; [assumption|apply col__image_spec; Col].
Qed.

Lemma cong_midpoint__image : forall A B X Y,
  congruent A X A Y -> midpoint B X Y -> reflection Y X A B.
Proof.
intros A B X Y HC HM.
destruct (eq_dec_points A B) as [HAB|HAB];
[subst B; right; split; [reflexivity|assumption]|].
left; split; [assumption|].
split; [exists B; split; [assumption|Col]|].
destruct (eq_dec_points X Y) as [HXY|HXY]; [right; assumption|].
left; apply perp_sym.
destruct (midpoint_distinct_1 B X Y HXY HM) as [HBX HBY].
apply (col_per_perp A B X Y HAB HBX); [apply swap_diff; assumption|Col|].
exists Y; split; assumption.
Qed.

Lemma col_image_spec__eq : forall A B P P',
  collinear A B P -> reflectionStrict P P' A B -> P = P'.
Proof.
intros A B P P' HCol HP.
apply (l10_6_uniqueness_spec A B P P P'); [|easy].
apply col__image_spec; assumption.
Qed.

Lemma image_spec__eq : forall A P P',
  reflectionStrict P P' A A -> P = P'.
Proof. intros A P P'; apply col_image_spec__eq; Col. Qed.

Lemma l10_14 : forall P P' A B, P <> P' -> A <> B ->
  reflection P P' A B -> oppositeSides A B P P'.
Proof.
intros P P' A B HPP' HAB HP.
rewrite is_image_is_image_spec in HP by apply HAB.
destruct HP as [[M [HM HColM]] [HPM|HE]]; [|congruence].
assert (HPM' : P <> M) by (assert_diffs; auto).
assert (HP'M' : P' <> M) by (assert_diffs; auto).
assert (HPABPM : perpendicular A B P M)
  by (apply (perp_col2_bis A B P' P P M HPM); [Col|Col|assumption]).
assert (HPABP'M : perpendicular A B P' M)
  by (apply (perp_col2_bis A B P' P P' M HPM); [Col|Col|assumption]).
destruct (l8_16_1 A B P A M HColM (col_trivial_3 A B) HPABPM) as [HNCP _].
destruct (l8_16_1 A B P' A M HColM (col_trivial_3 A B) HPABP'M) as [HNCP' _].
repeat split; [intro..|]; [apply HNCP|apply HNCP'|]; Col.
exists M; split; [Col|apply midpoint_bet; apply l7_2; assumption].
Qed.

Lemma l10_15 : forall A B C P,
  collinear A B C -> ~ collinear A B P ->
  exists Q, perpendicular A B Q C /\ sameSide A B P Q.
Proof.
intros A B C P HCol HNCP.
assert (HAB : A <> B) by (intro; subst; Col).
destruct (l9_10 A B P) as [X HTS]; [intro H; apply HNCP; Col|].
destruct (eq_dec_points A C) as [HAC|HAC].
- subst C; destruct (l8_21 A B X HAB) as [Q [T [HPerp [HColT HBT]]]].
  exists Q; split; [assumption|].
  apply (l9_8_1 A B P Q X HTS); repeat split.
  + apply perp_not_col in HPerp; intro HColQ; apply HPerp; Col.
  + unfold oppositeSides in HTS; destruct HTS as [_ [HNCX _]]; assumption.
  + exists T; split; [Col|apply between_symmetry; assumption].
- destruct (l8_21 C A X) as [Q [T [HPerp [HColT HBT]]]];
  [apply swap_diff; assumption|].
  exists Q; split; [apply (perp_col2 C A A B Q C HPerp HAB); Col|].
  apply (l9_8_1 A B P Q X HTS); repeat split.
  + apply perp_not_col in HPerp; intro HQ; apply HPerp.
    apply (col3 A B C A Q HAB HCol); [Col|Col].
  + destruct HTS as [_ [HNCX _]]; assumption.
  + exists T; split; [|apply between_symmetry; assumption].
    cut (collinear A B T); [Col|].
    apply (col3 A C A B T HAC); Col.
Qed.

Lemma l10_10_spec : forall A B P Q P' Q',
  reflectionStrict P' P A B -> reflectionStrict Q' Q A B ->
  congruent P Q P' Q'.
Proof.
intros A B P Q P' Q' HP HQ.
destruct (eq_dec_points A B) as [HAB|HAB].
- subst B.
  assert (HPP' : P' = P) by (apply (image_spec__eq A); assumption).
  assert (HQQ' : Q' = Q) by (apply (image_spec__eq A); assumption).
  subst; Cong.
- assert (HR := HP); destruct HR as [[X [HMP HColX]] _].
  assert (HR := HQ); destruct HR as [[Y [HMQ HColY]] _].
  destruct (midpoint_existence X Y) as [Z HMZ].
  assert (HColZ : collinear A B Z)
    by (destruct (eq_dec_points X Y); [treat_equalities; Col|ColR]).
  assert (HCQ : congruent Q' Z Q Z)
    by (apply (is_image_spec_col_cong A B); assumption).
  destruct (eq_dec_points P Z) as [HPZ|HPZ].
  + subst Z.
    assert (HCP : congruent P' P P P)
      by (apply (is_image_spec_col_cong A B); assumption).
    treat_equalities; Cong.
  + destruct (symmetric_point_construction P Z) as [R HMR].
    destruct (symmetric_point_construction P' Z) as [R' HMR'].
    assert (HMY : midpoint Y R R')
      by (apply (symmetry_preserves_midpoint P X P' R Y R' Z); assumption).
    assert (HCP : congruent P' Z P Z)
      by (apply (is_image_spec_col_cong A B); assumption).
    assert (HCR : congruent R Z R' Z).
      {
      apply (cong_transitivity R Z P Z); [Cong|].
      apply (cong_transitivity P Z P' Z); Cong.
      }
    assert (HCRQ : congruent R Q R' Q')
      by (apply cong_symmetry, (l7_13 Y); assumption).
    apply (five_segment R R' Z Z P P' Q Q' HCR); [Cong|assumption|Cong|..];
    [Between|Between|intro; treat_equalities; contradiction].
Qed.

Lemma l10_10 : forall A B P Q P' Q',
  reflection P' P A B -> reflection Q' Q A B ->
  congruent P Q P' Q'.
Proof.
intros A B P Q P' Q' HP HQ.
destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; unfold reflection in HP, HQ.
  destruct HP as [[HAA _]|[_ HMP]]; [contradiction|].
  destruct HQ as [[HAA _]|[_ HMQ]]; [contradiction|].
  apply l7_13 with A; Midpoint.
- apply (l10_10_spec A B); apply is_image_is_image_spec; assumption.
Qed.

Lemma image_preserves_bet : forall A B C A' B' C' X Y,
  reflectionStrict A A' X Y -> reflectionStrict B B' X Y ->
  reflectionStrict C C' X Y ->
  betweenNonStrict A B C ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HBet.
destruct (eq_dec_points X Y) as [HXY|HXY].
- subst Y; apply image_spec__eq in HA; apply image_spec__eq in HB;
  apply image_spec__eq in HC; subst; assumption.
- eapply l4_6; [apply HBet|].
  repeat split; apply l10_10_spec with X Y; apply l10_4_spec; assumption.
Qed.

Lemma image_preserves_midpoint : forall A B C A' B' C' X Y,
  reflectionStrict A A' X Y -> reflectionStrict B B' X Y ->
  reflectionStrict C C' X Y ->
  midpoint A B C ->
  midpoint A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HM.
unfold midpoint in HM; destruct HM as [HBet HCong].
split; [apply (image_preserves_bet B A C B' A' C' X Y); assumption|].
apply (cong_transitivity B' A' B A A' C');
[apply (l10_10_spec X Y B' A' B A); assumption|].
apply (cong_transitivity B A A C A' C'); [assumption|].
apply (l10_10_spec X Y A C A' C'); apply l10_4_spec; assumption.
Qed.

Lemma image_spec_preserves_per : forall A B C A' B' C' X Y,
  reflectionStrict A A' X Y -> reflectionStrict B B' X Y ->
  reflectionStrict C C' X Y ->
  rightAngle A B C ->
  rightAngle A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HPer.
destruct (eq_dec_points X Y) as [HXY|HXY].
- subst Y; apply image_spec__eq in HA; apply image_spec__eq in HB;
  apply image_spec__eq in HC; subst; assumption.
- destruct (symmetric_point_construction C B) as [C1 HMC1].
  destruct (l10_6_existence_spec X Y C1 HXY) as [C1' HC1'].
  exists C1'; split.
  + apply (image_preserves_midpoint B C C1 B' C' C1' X Y); assumption.
  + apply (cong_transitivity A' C' A C A' C1');
      [apply (l10_10_spec X Y A' C' A C); assumption|].
    apply (cong_transitivity A C A C1 A' C1').
    * destruct HPer as [C2 [HMC2 HCong2]].
      treat_equalities; exact HCong2.
    * apply (l10_10_spec X Y A C1 A' C1'); apply l10_4_spec; assumption.
Qed.

Lemma image_preserves_per : forall A B C A' B' C' X Y,
  reflection A A' X Y -> reflection B B' X Y -> reflection C C' X Y ->
  rightAngle A B C ->
  rightAngle A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HPer.
destruct (eq_dec_points X Y) as [HXY|HXY].
- destruct HA as [[HF _]|[_ HMA]]; [contradiction|].
  destruct HB as [[HF _]|[_ HMB]]; [contradiction|].
  destruct HC as [[HF _]|[_ HMC]]; [contradiction|].
  apply (midpoint_preserves_per A B C A' B' C' X); [assumption|Midpoint..].
- destruct HA as [[_ HRLA]|[HEA _]]; [|contradiction].
  destruct HB as [[_ HRLB]|[HEB _]]; [|contradiction].
  destruct HC as [[_ HRLC]|[HEC _]]; [|contradiction].
  apply (image_spec_preserves_per A B C A' B' C' X Y); assumption.
Qed.

Lemma l10_12 : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A B A' B' -> congruent B C B' C' ->
  congruent A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HCongAB HCongBC.
destruct (eq_dec_points B C) as [HBC|HBC]; [treat_equalities; auto|].
destruct (eq_dec_points A B) as [HAB|HAB]; [treat_equalities; auto|].
destruct (midpoint_existence B B') as [X HX].
destruct (symmetric_point_construction A' X) as [A1 HA1].
destruct (symmetric_point_construction C' X) as [C1 HC1].
assert (HC3 : congruentTriangles A' B' C' A1 B C1)
  by (repeat split; eauto using l7_13, l7_2).
assert (HPer1 : rightAngle A1 B C1) by (eauto using l8_10).
destruct HC3 as [HC3ab [HC3ac HC3bc]].
assert (HCAB : congruent A B A1 B)
  by (apply cong_transitivity with A' B'; assumption).
assert (HCBC : congruent B C B C1)
  by (apply cong_transitivity with B' C'; assumption).
apply cong_transitivity with A1 C1; [|Cong].
clear dependent A'; clear dependent B'; clear dependent C'; clear X.
destruct (midpoint_existence C C1) as [Y HY].
assert (HRC1 : reflection C1 C B Y) by (apply cong_midpoint__image; assumption).
destruct (l10_6_existence B Y A1) as [A2 HRA2].
assert (HCongCA2 : congruent C A2 C1 A1)
  by (eapply l10_10; [apply HRC1|apply HRA2]).
apply cong_transitivity with A2 C; [|Cong].
assert (HRB : reflection B B B Y) by apply image_triv.
assert (HPer2 : rightAngle A2 B C)
  by (apply (image_preserves_per A1 B C1 A2 B C B Y); assumption).
assert (HCAB2 : congruent A B A2 B).
  {
  apply cong_transitivity with A1 B; [assumption|].
  apply cong_symmetry, (l10_10 B Y A2 B A1 B); assumption.
  }
clear dependent A1; clear dependent C1; clear dependent Y.
destruct (midpoint_existence A A2) as [Z HZ].
assert (HRA2' : reflection A2 A B Z)
  by (apply cong_midpoint__image; [Cong|assumption]).
destruct (symmetric_point_construction C B) as [C0 HC0].
assert (HCAC0 : congruent A C A C0)
  by (apply per_double_cong with B; assumption).
assert (HC2C0 : congruent A2 C A2 C0)
  by (apply per_double_cong with B; assumption).
assert (HRC0 : reflection C0 C B Z).
  {
  apply is_image_rev, cong_midpoint__image; [|assumption].
  destruct (eq_dec_points A A2) as [HAA2|HAA2];
  [treat_equalities; assumption|apply (l4_17 A A2); Col].
  }
assert (HCAC2 : congruent A C A2 C0)
  by (apply (l10_10 B Z A C A2 C0); assumption).
apply cong_transitivity with A2 C0; Cong.
Qed.

Lemma l10_16 : forall A B C A' B' P,
  ~ collinear A B C -> ~ collinear A' B' P -> congruent A B A' B' ->
  exists C', congruentTriangles A B C A' B' C' /\ sameSide  A' B' P C' .
Proof.
intros A B C A' B' P HNC HNCP HCong.
destruct (eq_dec_points A B) as [HAB|HAB]; [subst B; exfalso; apply HNC; Col|].
destruct (l8_18_existence A B C HNC) as [X [HColX HPerpX]].
assert (HXC : X <> C) by (assert_diffs; auto).
destruct (l4_14 A B X A' B' HColX HCong) as [X' HC3X].
assert (HColX' : collinear A' B' X')
  by (apply (l4_13 A B X A' B' X'); assumption).
destruct HC3X as [HC3ab [HC3ax HC3bx]].
destruct (l10_15 A' B' X' P HColX' HNCP) as [Q [HPerpQ HOSQ]].
destruct (perp_distinct A' B' Q X' HPerpQ) as [_ HQX'].
destruct (l6_11_existence X' X C Q HQX' HXC) as [C' [HOut HCongXC']].
assert (HC'X' : C' <> X') by (destruct HOut as [HC'X' _]; exact HC'X').
assert (HColX'C'Q : collinear X' C' Q) by (apply out_col, HOut).
assert (HColC'QX' : collinear C' Q X') by (apply col_permutation_1, HColX'C'Q).
assert (Hper_foot : forall U V W D,
                      U <> W -> collinear U V W -> perpendicular U V D W ->
                      rightAngle U W D).
  {
  intros U V W D HUW HUV HPerpUV.
  apply (perp_in_per U W D), (l8_14_2_1b_bis U W W D W); Col.
  apply perp_right_comm, (perp_col U V D W W);
  [exact HUW|exact HPerpUV|exact HUV].
  }
assert (HPerpA'B'C'X' : perpendicular A' B' C' X')
  by (apply perp_sym, (perp_col2 Q X' C' X' A' B'); Col; Perp).
assert (HCAC' : congruent A C A' C').
  {
  destruct (eq_dec_points A X) as [HAX|HAX].
  - subst X; treat_equalities; Cong.
  - apply (l10_12 A X C A' X'); Cong; Perp; [apply (Hper_foot A B X C); Col|].
    apply (Hper_foot A' B' X'); [assert_diffs|..]; Col.
  }
assert (HCB'C' : congruent B C B' C').
  {
  destruct (eq_dec_points B X) as [HBX|HBX].
  - subst X; treat_equalities; Cong.
  - apply (l10_12 B X C B' X'); Cong; [apply (Hper_foot B A X C); Col; Perp|].
    apply (Hper_foot B' A' X' C'); [assert_diffs|..]; Col; Perp.
  }
exists C'; split; [repeat split; [assumption|exact HCAC'|exact HCB'C']|].
destruct (l9_19 A' B' C' Q X' HColX' HColC'QX') as [HFwd HBwd].
assert (HOS : sameSide A' B' C' Q).
  {
  apply HBwd; split; [assumption|].
  intro HColA'B'C'; apply HNC, (l4_13 A' B' C' A B C HColA'B'C'); split; Cong.
  }
apply (one_side_transitivity A' B' P Q C'); [assumption|].
apply one_side_symmetry; assumption.
Qed.

Lemma l10_16_uniqueness : forall A B C A' B' P C1 C2,
  congruentTriangles A B C A' B' C1 -> sameSide A' B' P C1 ->
  congruentTriangles A B C A' B' C2 -> sameSide A' B' P C2 ->
  C1 = C2.
Proof.
intros A B C A' B' P C1 C2 HC1 HOS1 HC2 HOS2.
destruct (os_distincts A' B' P C1 HOS1) as [HA'B' _].
assert (HOS : sameSide A' B' C2 C1).
  {
  apply (one_side_transitivity A' B' C2 P C1); [|exact HOS1].
  apply one_side_symmetry, HOS2.
  }
destruct (cong3_transitivity A' B' C1 A B C A' B' C2) as [_ [HCA2 HCB2]];
[apply cong_3_sym, HC1|exact HC2|].
destruct (l10_2_existence A' B' C2) as [C' HR2].
assert (HR2S : reflectionStrict C' C2 A' B')
  by (apply (is_image_is_image_spec C2 C' A' B' HA'B'), HR2).
assert (HC2C' : C2 <> C').
  {
  intro; subst C'; apply (one_side_not_col123 A' B' C2 C1 HOS).
  apply col_permutation_1, (l10_8 A' B' C2), HR2.
  }
assert (HTS : oppositeSides A' B' C1 C').
  {
  apply (l9_8_2 A' B' C2 C1 C'); [|exact HOS].
  apply (l10_14 C2 C' A' B' HC2C' HA'B'), l10_4, HR2.
  }
destruct HTS as [_ [_ [T [HT HB]]]].
assert (HCA : congruent A' C1 A' C').
  {
  apply (cong_transitivity A' C1 A' C2); [exact HCA2|].
  assert (H := is_image_spec_col_cong A' B' C' C2 A' HR2S ltac:(Col)); Cong.
  }
assert (HCB : congruent B' C1 B' C').
  {
  apply (cong_transitivity B' C1 B' C2); [exact HCB2|].
  assert (H := is_image_spec_col_cong A' B' C' C2 B' HR2S ltac:(Col)); Cong.
  }
assert (HCT : congruent T C1 T C')
  by (apply (l4_17 A' B' T C1 C' HA'B'); [Col|exact HCA|exact HCB]).
assert (HM : midpoint T C1 C') by (split; [exact HB|Cong]).
assert (HNC1 : ~ collinear A' B' C1)
  by (apply (one_side_not_col124 A' B' C2), HOS).
assert (HC1T : C1 <> T) by (intro; subst T; apply HNC1; Col).
assert (HC1C' : C1 <> C')
  by (intro; subst C'; apply HC1T; symmetry; apply l7_3, HM).
assert (HPerp : forall U, U <> T -> collinear A' B' U ->
                  congruent U C1 U C' -> perpendicular A' B' C1 C').
  {
  intros U HUT HU HCU.
  assert (HP : rightAngle U T C1) by (exists C'; split; assumption).
  apply (perp_col2 U T); [|exact HA'B'|ColR|ColR].
  apply perp_sym, (perp_col2 T C1);
  [|exact HC1C'|Col|apply col_permutation_4, bet_col, HB].
  apply perp_sym, per_perp; [exact HUT|apply swap_diff, HC1T|exact HP].
  }
assert (HP : perpendicular A' B' C1 C').
  {
  destruct (eq_dec_points A' T) as [HA'T|HA'T].
  - apply (HPerp B'); [intro HB'T; apply HA'B'; congruence|Col|exact HCB].
  - apply (HPerp A'); [exact HA'T|Col|exact HCA].
  }
assert (HR1 : reflection C' C1 A' B').
  {
  left; split; [exact HA'B'|].
  split; [exists T; split; [exact HM|Col]|left; exact HP].
  }
apply (l10_7 A' B' C1 C' C2 C' HR1 HR2); reflexivity.
Qed.

Lemma ex_perp_cop : forall A B C P,
  A <> B -> exists Q, perpendicular A B Q C /\ Coplanar A B P Q.
Proof.
intros A B C P HAB.
destruct (col_dec A B C) as [HCol|HNCol];
[destruct (col_dec A B P) as [|HNCol]|].
- destruct (not_col_exists A B HAB) as [P' HNCol].
  destruct (l10_15 A B C P' HCol HNCol) as [Q []].
  exists Q; split; [trivial|exists P; left; Col].
- destruct (l10_15 A B C P HCol HNCol) as [Q []].
  exists Q; split; [|apply os__coplanar]; assumption.
- destruct (l8_18_existence A B C HNCol) as [Q []].
  exists Q.
  split; [Perp|exists Q; left; split; Col].
Qed.

End T10.