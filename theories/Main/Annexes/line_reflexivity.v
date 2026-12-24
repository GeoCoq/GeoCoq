Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_2.
Require Export GeoCoq.Main.Tarski_dev.Ch10_line_reflexivity.

(** Results about line reflexivity that are not needed for chapters 10 and 11
    of SST. *)

Section Line_reflexivity.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma ex_sym : forall A B X,
  exists Y, (perpendicular A B X Y \/ X = Y) /\
            (exists M, collinear A B M /\ midpoint M X Y).
Proof.
intros A B X; destruct (col_dec A B X) as [HC|HNC].
- exists X; split; [right; reflexivity|].
  exists X; split; [assumption|apply l7_3_2].
- destruct (l8_18_existence A B X HNC) as [M [HCM HPM]].
  destruct (symmetric_point_construction X M) as [Y HMY].
  assert (HXM : X <> M) by (intro; subst M; apply HNC; Col).
  assert (HXY : X <> Y)
    by (intro; subst Y; apply l7_3 in HMY; subst M; apply HXM; reflexivity).
  exists Y; split; [|exists M; split; assumption].
  left; apply (perp_col2_bis A B X M X Y HPM); [Col|Col|assumption].
Qed.

Lemma ex_sym1 : forall A B X, A <> B ->
  exists Y, (perpendicular A B X Y \/ X = Y) /\
            (exists M, collinear A B M /\ midpoint M X Y /\ reflection X Y A B).
Proof.
intros A B X H; destruct (col_dec A B X) as [HC|HNC].
- exists X; split; [right; reflexivity|].
  exists X; rewrite -> (is_image_is_image_spec) by apply H.
  split; [assumption|split; [apply l7_3_2|]].
  split; [|right; reflexivity].
  exists X; split; [apply l7_3_2|assumption].
- destruct (l8_18_existence A B X HNC) as [M [HCM HPM]].
  destruct (symmetric_point_construction X M) as [Y HMY].
  assert (HXM : X <> M) by (intro; subst M; apply HNC; Col).
  assert (HXY : X <> Y)
    by (intro; subst Y; apply l7_3 in HMY; subst M; apply HXM; reflexivity).
  assert (HPXY : perpendicular A B X Y)
    by (apply (perp_col2_bis A B X M X Y HPM); [Col|Col|assumption]).
  exists Y; split; [left; exact HPXY|].
  exists M; split; [assumption|split; [assumption|]].
  rewrite -> (is_image_is_image_spec) by apply H.
  split; [|left; apply perp_right_comm; exact HPXY].
  exists M; split; [apply l7_2; assumption|assumption].
Qed.

Lemma col__refl : forall A B P, collinear P A B -> reflectionStrict P P A B.
Proof.
intros A B P HCol.
split; [exists P; split; [Midpoint|Col]|right; reflexivity].
Qed.

Lemma is_image_col_cong : forall A B P P' X, A <> B ->
  reflection P P' A B -> collinear A B X -> congruent P X P' X.
Proof.
intros A B P P' X HAB HP HColX.
rewrite is_image_is_image_spec in HP by apply HAB.
destruct HP as [[M [HM HColM]] [HPM|HE]];
[|subst P'; apply cong_reflexivity].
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

Lemma image_id : forall A B T T',
  A <> B -> collinear A B T -> reflection T T' A B -> T = T'.
Proof.
intros A B T T' HAB HColT HT.
rewrite is_image_is_image_spec in HT by apply HAB.
unfold reflectionStrict in HT; destruct HT as [[X [HM HColX]] [HPM|HE]];
[|subst T'; reflexivity].
destruct (eq_dec_points X T) as [HXT|HXT].
- subst X; destruct HM as [_ HC]; apply cong_identity in HC.
  subst T'; reflexivity.
- assert (HColT' : collinear A B T') by ColR.
  destruct (l8_16_1 A B T' A T HColT (col_trivial_3 A B) HPM) as [HNCT' _].
  contradiction.
Qed.

Lemma osym_not_col : forall A B P P',
  reflection P P' A B -> ~ collinear A B P -> ~ collinear A B P'.
Proof.
intros A B P P' HP HNCP.
destruct HP as [[HAB HRL]|[HF HM]]; [|subst B; exfalso; apply HNCP; Col].
assert (HR : reflection P P' A B)
  by (apply is_image_is_image_spec; [apply HAB|exact HRL]).
destruct HRL as [_ [HPM|HE]]; [|subst P'; apply HNCP; assumption].
intro HColP'; destruct (perp_distinct A B P' P HPM) as [_ HP'P].
assert (HEQ : P' = P)
  by (apply (image_id A B P' P HAB HColP');
apply (l10_4 A B P P'); exact HR).
contradiction.
Qed.

(* Unused in GeoCoq. *)
Lemma midpoint_preserves_image : forall A B P P' Q Q' M,
  A <> B -> collinear A B M -> reflection P P' A B ->
  midpoint M P Q -> midpoint M P' Q' -> reflection Q Q' A B.
Proof.
intros A B P P' Q Q' M HAB HColM HP HMPQ HMPQ'.
rewrite is_image_is_image_spec in * by apply HAB.
destruct HP as [[X [HMX HColX]] HPE].
destruct (symmetric_point_construction X M) as [Y HMY].
assert (HColY : collinear A B Y)
  by (destruct (eq_dec_points M X); [treat_equalities; Col|ColR]).
assert (HMYQ : midpoint Y Q' Q)
  by (apply (symmetry_preserves_midpoint P' X P Q' Y Q M); assumption).
split; [exists Y; split; assumption|].
destruct HPE as [HPM|HE]; [left|right].
- destruct (perp_distinct A B P' P HPM) as [_ HP'P].
  assert (HQ'Q : Q' <> Q).
    {
    intro; subst Q'; apply HP'P.
    apply (symmetric_point_uniqueness Q M); Midpoint.
    }
  assert (HPX : P <> X) by (assert_diffs; auto).
  assert (HPABPX : perpendicular A B P X)
    by (apply (perp_col2_bis A B P' P P X HPM); [Col|Col|assumption]).
  assert (HQY : Q <> Y)
    by (intro; subst Y; apply HPX, (symmetric_point_uniqueness Q M); Midpoint).
  assert (HPABQY : perpendicular A B Q Y).
    {
    destruct (eq_dec_points Y M) as [HYM|HYM].
    - subst Y; apply is_midpoint_id_2 in HMY; subst X.
      apply (perp_col2_bis A B P M Q M HPABPX); [Col|Col|assumption].
    - destruct (l8_16_1 A B P M X HColX HColM HPABPX) as [_ HPer].
      assert (HPerQ : rightAngle Q Y M)
        by (apply (midpoint_preserves_per P X M Q Y M M); Midpoint).
      apply perp_right_comm, (perp_col2 M Y A B Y Q); [|assumption|ColR|ColR].
      apply per_perp; [auto|auto|apply l8_2, HPerQ].
    }
  apply (perp_col2_bis A B Q Y Q' Q HPABQY); [Col|Col|assumption].
- subst P'; apply (symmetric_point_uniqueness P M); assumption.
Qed.

Lemma image_in_is_image_spec : forall M A B P P',
  ReflectL_at M P P' A B -> reflectionStrict P P' A B.
Proof.
intros M A B P P' HP; unfold ReflectL_at in HP.
destruct HP as [[HM HCol] HD].
split; [exists M; split; assumption|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma image_in_gen_is_image : forall M A B P P',
  Reflect_at M P P' A B -> reflection P P' A B.
Proof.
intros M A B P P' HP; unfold Reflect_at in HP.
destruct HP as [[HAB HRL]|[HF [HAM HMP]]]; [|subst M; right; split; assumption].
left; split; [assumption|].
apply (image_in_is_image_spec M A B P P'); assumption.
Qed.

Lemma image_image_in : forall A B P P' M,
  P <> P' -> reflectionStrict P P' A B -> collinear A B M -> collinear P M P' ->
  ReflectL_at M P P' A B.
Proof.
intros A B P P' M HPP' HRL HColM HColPMP'.
destruct HRL as [[M' [HM' HColM']] [HPM|HE]]; [|congruence].
assert (HPM' : P <> M')
  by (intro; subst M'; apply is_midpoint_id_2 in HM'; congruence).
assert (HPABPM' : perpendicular A B P M')
  by (apply (perp_col2_bis A B P' P P M' HPM); [Col|Col|assumption]).
assert (HNCP : ~ collinear A B P)
  by (destruct (l8_16_1 A B P A M' HColM') as [HNCP _]; Col).
assert (HM'M : M' = M)
  by (apply (l6_21 A B P P' M' M HNCP HPP' HColM' HColM); Col).
treat_equalities; split; [split; assumption|left; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma image_in_col : forall A B P P' Y : Tpoint,
  ReflectL_at Y P P' A B -> collinear P P' Y.
Proof. intros A B P P' Y HP; destruct HP as [[HM _] _]; Col. Qed.

Lemma image_spec_triv : forall A B,
  reflectionStrict A A B B.
Proof. intros A B; apply col__image_spec; Col. Qed.

Lemma image__midpoint : forall A P P',
  reflection P P' A A -> midpoint A P' P.
Proof. intros A P P' HE; destruct HE as [[HF _]|[_ H]]; easy. Qed.

(* Unused in GeoCoq. *)
Lemma is_image_spec_dec : forall A B C D,
  reflectionStrict A B C D \/ ~ reflectionStrict A B C D.
Proof.
intros A B C D; destruct (eq_dec_points C D) as [HCD|HCD].
- subst D; destruct (eq_dec_points A B) as [HAB|HAB];
  [subst B; left; apply image_spec_triv|].
  right; intro H; destruct H as [_ [HPM|HE]]; [|congruence].
  destruct (perp_distinct C C B A HPM) as [HCC _]; contradiction.
- destruct (l10_6_existence_spec C D A HCD) as [B' HB'].
  destruct (eq_dec_points B B') as [HBB'|HBB']; [left; subst B'; assumption|].
  right; intro H; apply HBB'.
  apply (l10_6_uniqueness C D A B B');
  apply is_image_is_image_spec; assumption.
Qed.

Lemma ex_per_cong : forall A B C D X Y,
  A <> B -> X <> Y -> collinear A B C -> ~ collinear A B D ->
  exists P, rightAngle P C A /\ congruent P C X Y /\ sameSide A B P D.
Proof.
intros A B C D X Y HAB HXY HCol HNCol.
destruct (l10_15 A B C D) as [Q [HQ1 HQ2]]; trivial.
assert_diffs.
destruct (segment_construction_3 C Q X Y) as [P [HP1 HP2]]; auto.
exists P; repeat split; Cong; [|apply os_out_os with Q C; Side].
destruct (eq_dec_points A C); [subst C; Perp|].
apply perp_per_1; apply perp_col1 with B; auto.
assert_diffs; apply perp_sym, perp_col1 with Q; Col; Perp.
Qed.

Lemma exists_cong_per : forall A B X Y,
  exists C, rightAngle A B C /\ congruent B C X Y.
Proof.
intros A B X Y; destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct (segment_construction X A X Y) as [C [_ HC]].
  exists C; split; [Perp|assumption].
- destruct (not_col_exists A B HAB) as [P HNP].
  destruct (eq_dec_points X Y) as [HXY|HXY];
  [subst Y; exists B; split; [Perp|Cong]|].
  destruct (ex_per_cong A B B P X Y HAB HXY) as [C [HPer [HC _]]]; 
  [Col|assumption|exists C; split; [Perp|Cong]].
Qed.

Lemma cop__cong_on_bissect : forall A B M P X,
  Coplanar A B X P -> midpoint M A B ->
  perpendicularAt M A B P M -> congruent X A X B ->
  collinear M P X.
Proof.
intros A B M P X HCop HMid HPerp HCong.
assert (H : X = M \/ ~ collinear A B X /\ perpendicularAt M X M A B)
  by (assert_diffs; apply (cong_perp_or_mid A B M X); Cong).
destruct H as [HXM|[HNC HPerp']]; [treat_equalities; Col|].
apply l8_14_2_1a in HPerp, HPerp'.
apply (cop_perp2__col _ _ _ A B); Perp; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma cong_cop_mid_perp__col : forall A B M P X,
  Coplanar A B X P -> congruent A X B X ->
  midpoint M A B -> perpendicular A B P M ->
  collinear M P X.
Proof.
intros A B M P X HCop HCong HMid HPerp.
apply (cop__cong_on_bissect A B); Cong.
apply l8_15_1; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma cop_image_in2__col : forall A B P P' Q Q' M,
  Coplanar A B P Q -> ReflectL_at M P P' A B -> ReflectL_at M Q Q' A B ->
  collinear M P Q.
Proof.
intros A B P P' Q Q' M HCop HRatP HRatQ.
assert (HRLP : reflectionStrict P P' A B)
  by (eapply (image_in_is_image_spec M); assumption).
assert (HRLQ : reflectionStrict Q Q' A B)
  by (eapply (image_in_is_image_spec M); assumption).
destruct HRatP as [[HMP HColP] [HPerpP|HPP']];
[|subst P'; apply l7_3 in HMP; subst P; Col].
destruct HRatQ as [[HMQ HColQ] [HPerpQ|HQQ']];
[|subst Q'; apply l7_3 in HMQ; subst Q; Col].
destruct (eq_dec_points A M) as [HAM|HNM]; [subst M|].
- assert (HPerP : rightAngle B A P).
    {
    exists P'; split; [apply l7_2; assumption|].
    apply cong_commutativity; eapply is_image_spec_col_cong with A B; Col.
    }
  assert (HPerQ : rightAngle B A Q).
    {
    exists Q'; split; [apply l7_2; assumption|].
    apply cong_commutativity; eapply is_image_spec_col_cong with A B; Col.
    }
  apply col_permutation_2, (cop_per2__col B); [Cop| |Perp..].
  apply perp_distinct in HPerpQ; spliter; auto.
- assert (HPerP : rightAngle A M P).
    {
    exists P'; split; [apply l7_2; assumption|].
    apply cong_commutativity; eapply is_image_spec_col_cong; [apply HRLP|Col].
    }
  assert (HPerQ : rightAngle A M Q).
    {
    exists Q'; split; [apply l7_2; assumption|].
    apply cong_commutativity; eapply is_image_spec_col_cong;
    [apply HRLQ|apply col_trivial_3].
    }
  apply col_permutation_2, (cop_per2__col A); [|auto|Perp..].
  assert_diffs; apply coplanar_perm_12, col_cop__cop with B; Cop.
Qed.

Lemma image_gen_preserves_bet : forall A B C A' B' C' X Y,
  reflection A A' X Y ->
  reflection B B' X Y ->
  reflection C C' X Y ->
  betweenNonStrict A B C ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HBet.
destruct (eq_dec_points X Y) as [HXY|HXY].
- subst Y; apply image__midpoint in HA; apply image__midpoint in HB;
  apply image__midpoint in HC.
  apply (l7_15 A B C A' B' C' X); Midpoint.
- apply (image_preserves_bet A B C A' B' C' X Y);
  [apply is_image_is_image_spec; assumption..|assumption].
Qed.

Lemma image_preserves_col : forall A B C A' B' C' X Y,
  reflectionStrict A A' X Y -> reflectionStrict B B' X Y ->
  reflectionStrict C C' X Y ->
  collinear A B C ->
  collinear A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HCol.
destruct HCol as [HBet|[HBet|HBet]];
[|apply col_permutation_2|apply col_permutation_1]; apply bet_col;
eapply image_preserves_bet; eauto.
Qed.

Lemma image_gen_preserves_col : forall A B C A' B' C' X Y,
  reflection A A' X Y -> reflection B B' X Y -> reflection C C' X Y ->
  collinear A B C ->
  collinear A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HCol.
destruct HCol as [HBet|[HBet|HBet]];
[|apply col_permutation_2|apply col_permutation_1]; apply bet_col;
eapply image_gen_preserves_bet; eauto.
Qed.

Lemma image_gen_preserves_ncol : forall A B C A' B' C' X Y,
  reflection A A' X Y -> reflection B B' X Y -> reflection C C' X Y ->
  ~ collinear A B C ->
  ~ collinear A' B' C'.
Proof.
intros A B C A' B' C' X Y HA HB HC HNC; intro HCol.
apply HNC, (image_gen_preserves_col A' B' C' A B C X Y);
[apply l10_4; assumption..|assumption].
Qed.

Lemma image_gen_preserves_inter : forall A B C D I A' B' C' D' I' X Y,
  reflection A A' X Y -> reflection B B' X Y ->
  reflection C C' X Y -> reflection D D' X Y ->
  ~ collinear A B C -> C <> D ->
  collinear A B I -> collinear C D I ->
  collinear A' B' I' -> collinear C' D' I' ->
  reflection I I' X Y.
Proof.
intros A B C D I A' B' C' D' I' X Y HA HB HC HD HNC HCD.
intros HColABI HColCDI HColABI' HColCDI'.
destruct (l10_6_existence X Y I) as [I0 HI0].
assert (HI'I0 : I' = I0); [|subst I'; assumption].
apply (l6_21 A' B' C' D'); trivial.
- apply image_gen_preserves_ncol with A B C X Y; assumption.
- intro; subst D'; apply HCD, l10_2_uniqueness with X Y C'; assumption.
- apply image_gen_preserves_col with A B I X Y; assumption.
- apply image_gen_preserves_col with C D I X Y; assumption.
Qed.

Lemma intersection_with_image_gen : forall A B C A' B' X Y,
  reflection A A' X Y -> reflection B B' X Y ->
  ~ collinear A B A' -> collinear A B C -> collinear A' B' C ->
  collinear C X Y.
Proof.
intros A B C A' B' X Y HA HB HNC HColABC HColA'BC.
apply l10_8.
assert (HA' : reflection A' A X Y) by (apply l10_4; assumption).
assert (HNC' : ~ collinear A' B' A)
  by (apply image_gen_preserves_ncol with A B A' X Y; trivial).
assert_diffs.
apply image_gen_preserves_inter with A B A' B' A' B' A B; trivial.
apply l10_4; assumption.
Qed.

Lemma cong_cop_image__col : forall A B P P' X,
  P <> P' -> reflection P P' A B -> congruent P X P' X -> Coplanar A B P X ->
  collinear A B X.
Proof.
intros A B P P' X HPP' HR HCong HCop.
destruct HR as [[HAB HRL]|[HAB HMP]]; [|spliter; subst; Col].
destruct HRL as [[M [HM HColM]] [HPerp|HPPeq]]; [|subst P'; contradiction].
destruct (eq_dec_points A M) as [HAM|HNM].
- subst M.
  assert (HPPA : P <> A) by (assert_diffs; auto).
  assert (HPerBAP : rightAngle B A P)
    by (apply perp_per_1, perp_sym, (perp_col P P' A B A); Perp; Col).
  assert (HPerXAP : rightAngle X A P)
    by (exists P'; split; [apply l7_2, HM|Cong]).
  apply col_permutation_2, (cop_per2__col P); [Cop|assumption|Perp..].
- assert (HPPM : P <> M) by (assert_diffs; auto).
  assert (HPerAMP : rightAngle A M P).
    {
    apply perp_per_1, perp_sym, (perp_col P P' M A M); Perp; Col.
    apply perp_sym, perp_comm, (perp_col A B P' P M); Perp.
    }
  assert (HPerXMP : rightAngle X M P) by (exists P'; split; Cong; Midpoint).
  cut (collinear A X M); [intro; ColR|].
  apply (cop_per2__col P); [|assumption|Perp..].
  apply coplanar_perm_2, col_cop__cop with B; Cop.
Qed.

Lemma cong_cop_per2_1 :
  forall A B X Y, A <> B -> rightAngle A B X -> rightAngle A B Y ->
  congruent B X B Y -> Coplanar A B X Y -> X = Y \/ midpoint B X Y.
Proof.
intros A B X Y HAB HPerX HPerY HCong HCop.
eapply l7_20; [apply col_permutation_5, (cop_per2__col A);
[Cop|assumption|apply l8_2; assumption..]|assumption].
Qed.

Lemma cong_cop_per2 : forall A B X Y,
  A <> B -> rightAngle A B X -> rightAngle A B Y ->
  congruent B X B Y -> Coplanar A B X Y ->
  X = Y \/ reflectionStrict X Y A B.
Proof.
intros A B X Y HAB HPerX HPerY HCong HCop.
destruct (cong_cop_per2_1 A B X Y HAB HPerX HPerY HCong HCop) as [HXY|HMXY];
[left; assumption|right; apply is_image_is_image_spec; [assumption|]].
apply l10_4, cong_midpoint__image; [|assumption].
apply per_double_cong with B; assumption.
Qed.

Lemma cong_cop_per2_gen : forall A B X Y,
  A <> B -> rightAngle A B X -> rightAngle A B Y ->
  congruent B X B Y -> Coplanar A B X Y ->
  X = Y \/ reflection X Y A B.
Proof.
intros A B X Y HAB HPerX HPerY HCong HCop.
destruct (cong_cop_per2 A B X Y HAB HPerX HPerY HCong HCop) as [HXY|HR].
- left; assumption.
- right; apply is_image_is_image_spec; assumption.
Qed.

Lemma hilbert_s_version_of_pasch_aux : forall A B C I P, Coplanar A B C P ->
  ~ collinear A I P -> ~ collinear B C P ->
  betweenNonStrict B I C -> B <> I -> I <> C ->
  exists X, collinear I P X /\
            ((betweenNonStrict A X B /\ A <> X /\ X <> B /\ A <> B) \/
             (betweenNonStrict A X C /\ A <> X /\ X <> C /\ A <> C)).
Proof.
intros A B C I P HCop HNC HNC' HBet HBI HIC.
destruct (eq_dec_points B C) as [HBC|HBC]; [treat_equalities; easy|].
assert (HTS : oppositeSides I P B C)
  by (assert_cols; repeat split; [intro; apply HNC'; ColR..|exists I; Col]).
assert (HCop1 : Coplanar A P B I)
  by (assert_diffs; apply col_cop__cop with C; Cop; Col).
elim (two_sides_dec I P A B); intro HTS'.
- destruct HTS' as [Hc1 [Hc2 [T [HCol HBet']]]].
  exists T; split; Col.
  left; split; Col; repeat split; [intro; treat_equalities; Col..].
- rename HTS' into HOS.
  assert (HTS' : oppositeSides I P A C).
    {
    apply l9_8_2 with B; Col.
    unfold oppositeSides in HTS; spliter.
    apply cop_nts__os; Cop.
    intro; apply HOS; apply l9_2; Col.
    }
  destruct HTS' as [Hc1 [Hc2 [T [HCol HBet']]]].
  exists T; split; Col.
  right; split; Col; repeat split; [intro; treat_equalities; Col..].
Qed.

Lemma hilbert_s_version_of_pasch : forall A B C P Q, Coplanar A B C P ->
  ~ collinear C Q P -> ~ collinear A B P -> between A Q B ->
  exists X, collinear P Q X /\ (between A X C \/ between B X C).
Proof.
intros A B C P Q HCop HNC1 HNC2 HAQB.
rewrite BetSEq in HAQB; spliter.
destruct (hilbert_s_version_of_pasch_aux C A B Q P) as [X [HPQX HBetS]]; Cop.
exists X; split; Col; unfold between.
induction HBetS; spliter; repeat split; Between.
Qed.

(* Unused in GeoCoq. *)
Lemma two_sides_cases : forall O P A B,
  ~ collinear O A B -> sameSide O P A B ->
  oppositeSides O A P B \/ oppositeSides O B P A.
Proof.
intros O P A B HNC HOS.
assert (HTS : oppositeSides O A P B \/ sameSide O A P B).
  {
  apply (cop__one_or_two_sides O A P B); [Cop| |Col].
  destruct HOS as [R [HTS1 HTS2]].
  unfold oppositeSides in HTS1; spliter; Col.
  }
destruct HTS as [HTS|HTS]; [left; assumption|].
right; apply l9_31; Side.
Qed.

Lemma not_par_two_sides : forall A B C D I,
  C <> D -> collinear A B I -> collinear C D I -> ~ collinear A B C ->
  exists X, exists Y, collinear C D X /\ collinear C D Y /\
                      oppositeSides A B X Y.
Proof.
intros A B C D I HCD HCol1 HCol2 HNC.
assert (HX : exists X, collinear C D X /\ I <> X)
  by (exists C; split; try intro; treat_equalities; Col).
destruct HX as [X [HCol3 HIX]].
destruct (symmetric_point_construction X I) as [Y HMid].
exists X; exists Y; assert_diffs; assert_cols; repeat split; [ColR|ColR|..].
- intro; apply HIX, l6_21 with A B C D; Col.
- intro; absurd (I = Y); [auto|apply l6_21 with A B C D; ColR].
- exists I; unfold midpoint in HMid; spliter; split; Col; Between.
Qed.

Lemma cop_not_par_other_side : forall A B C D I P,
  C <> D -> collinear A B I -> collinear C D I ->
  ~ collinear A B C -> ~ collinear A B P ->
  Coplanar A B C P ->
  exists Q, collinear C D Q /\ oppositeSides A B P Q.
Proof.
intros A B C D I P HCD HCol1 HCol2 HNC1 HNC2 HCop.
destruct (not_par_two_sides A B C D I) as [X [Y [HCol3 [HCol4 HTS]]]]; auto.
assert (Coplanar A B P X).
  {
  apply coplanar_trans_1 with C; [Col|Cop|].
  exists I; right; right; split; ColR.
  }
elim (two_sides_dec A B P X); intro HOS; [exists X; Col|assert_diffs].
apply cop_nts__os in HOS; Col; [|intro; unfold oppositeSides in HTS; intuition].
exists Y; split; Col.
apply l9_8_2 with X; [|apply one_side_symmetry]; Col.
Qed.

Lemma cop_not_par_same_side : forall A B C D I P,
  C <> D -> collinear A B I -> collinear C D I ->
  ~ collinear A B C -> ~ collinear A B P ->
  Coplanar A B C P ->
  exists Q, collinear C D Q /\ sameSide A B P Q.
Proof.
intros A B C D I P HCD HCol1 HCol2 HNC1 HNC2 HCop.
destruct (not_par_two_sides A B C D I) as [X [Y [HCol3 [HCol4 HTS]]]]; auto.
assert (Coplanar A B P X).
  {
  apply coplanar_trans_1 with C; [Col|Cop|].
  exists I; right; right; split; ColR.
  }
elim (one_side_dec A B P X); intro HTS2; [exists X; Col|assert_diffs].
apply cop_nos__ts in HTS2; Col; [|intro; unfold oppositeSides in *; intuition].
exists Y; split; [Col|exists X; split; Side].
Qed.

End Line_reflexivity.

Section Line_reflexivity_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Lemma all_coplanar : forall A B C D, Coplanar A B C D.
Proof. apply upper_dim_implies_all_coplanar; exact upper_dim. Qed.

Lemma per2__col : forall A B C X,
  rightAngle A X C -> X <> C -> rightAngle B X C -> collinear A B X.
Proof. apply upper_dim_implies_per2__col; exact upper_dim. Qed.

Lemma perp2__col : forall X Y Z A B,
  perpendicular X Y A B -> perpendicular X Z A B -> collinear X Y Z.
Proof. intros X Y Z A B; apply cop_perp2__col, all_coplanar. Qed.

End Line_reflexivity_2D.

#[global]
Hint Resolve all_coplanar : cop.
Ltac Cop :=
  auto; try (intros; solve [apply all_coplanar|apply col__coplanar; Col
                           |apply coplanar_perm_1, col__coplanar; Col
                           |apply coplanar_perm_4, col__coplanar; Col
                           |apply coplanar_perm_18, col__coplanar; Col
                           |assert_cops; auto 2 with cop_perm]).