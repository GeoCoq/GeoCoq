(* Gabriel Braun November 2012 *)

Require Export GeoCoq.Main.Annexes.parallel.

Section Quadrilateral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma cong_identity_inv : forall A B C, A <> B -> ~ congruent A B C C.
Proof.
intros A B C HAB HCong; apply HAB, (cong_identity A B C HCong).
Qed.

Lemma midpoint_midpoint_col : forall A B A' B' M,
  A <> B -> midpoint M A A' -> midpoint M B B' -> collinear A B B' ->
  A' <> B' /\ collinear A A' B' /\ collinear B A' B'.
Proof.
intros A B A' B' M HAB HM1 HM2 HCol.
assert (HA'B' : A' <> B') by (intro; treat_equalities; auto).
split; [assumption|].
destruct (eq_dec_points B B') as [|HBB']; [treat_equalities; split; Col|].
assert (HCol1 := midpoint_col _ _ _ HM1).
assert (HCol2 := midpoint_col _ _ _ HM2).
assert (HColM : collinear A B M) by ColR.
destruct (eq_dec_points A M) as [|HAM]; [treat_equalities; split; Col|].
assert (HColA' : collinear A B A') by ColR.
split; ColR.
Qed.

Lemma midpoint_par_strict : forall A B A' B' M,
  ~ collinear A B B' -> midpoint M A A' -> midpoint M B B' ->
  parallelNonReflexive A B A' B'.
Proof.
intros A B A' B' M HNCol HM1 HM2.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
destruct (l12_17 A B A' B' M HAB HM1 HM2) as [|[_ [HA'B' [HCol _]]]];
[assumption|exfalso].
destruct (midpoint_midpoint_col B' A' B A M) as [_ [HCol' _]];
[auto|Midpoint|Midpoint|Col|].
apply HNCol; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma bet3_cong3_bet : forall A B C D D',
  A <> C -> betweenNonStrict D A C -> betweenNonStrict A C B ->
  betweenNonStrict D C D' -> congruent A B C D -> congruent A D B C ->
  congruent D C C D' ->
  betweenNonStrict C B D'.
Proof.
intros A B C D D' HAC HBet1 HBet2 HBet3 HCong1 HCong2 HCong3.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; finish|].
destruct (eq_dec_points A D) as [|HAD]; [treat_equalities; finish|].
assert (HBet4 : betweenNonStrict D C B) by eBetween.
apply (between_exchange3 D); [assumption|].
apply l6_13_1.
- assert_diffs; repeat split; auto; apply (l5_1 D C); auto.
- apply (bet2_le2__le1346 D A B D C D'); [eBetween|assumption|Le|].
  apply cong__le, cong_transitivity with C D; Cong.
Qed.

Lemma bet_double_bet : forall A B C B' C',
  midpoint B' A B -> midpoint C' A C -> betweenNonStrict A B' C' ->
  betweenNonStrict A B C.
Proof.
intros A B C B' C' HM1 HM2 HBet.
destruct (eq_dec_points A B') as [|HAB']; [treat_equalities; Between|].
apply l6_13_1; [|apply (le_mid2__le13 A B' B A C' C); Le].
destruct HM1 as [HBet1 _]; destruct HM2 as [HBet2 _].
assert_diffs; apply l6_7 with B'; [apply l6_6, bet_out; auto|].
apply l6_7 with C'; apply bet_out; auto.
Qed.

Lemma bet_half_bet : forall A B C B' C',
  betweenNonStrict A B C -> midpoint B' A B -> midpoint C' A C ->
  betweenNonStrict A B' C'.
Proof.
intros A B C B' C' HBet HM1 HM2.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Between|].
apply l6_13_1; [|apply (le_mid2__le12 A B' B A C' C); Le].
assert (Hdup := HM1); destruct Hdup as [HBet1 _].
assert (Hdup := HM2); destruct Hdup as [HBet2 _].
assert_diffs; apply (l6_7 A B' B C'); [Out|].
apply (l6_7 A B C C'); Out.
Qed.

Lemma midpoint_preserves_bet : forall A B C B' C',
  midpoint B' A B -> midpoint C' A C ->
  (betweenNonStrict A B C <-> betweenNonStrict A B' C').
Proof.
intros A B C B' C' HM1 HM2; split; intro HBet;
[apply bet_half_bet with B C|apply bet_double_bet with B' C']; assumption.
Qed.

Lemma symmetry_preseves_bet1 : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' -> betweenNonStrict M A B ->
  betweenNonStrict M A' B'.
Proof.
intros A B M A' B' HM1 HM2 HBet.
apply (l7_15 M A B M A' B' M); [apply l7_3_2|assumption..].
Qed.

Lemma symmetry_preseves_bet2 : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' -> betweenNonStrict M A' B' ->
  betweenNonStrict M A B.
Proof.
intros A B M A' B' HM1 HM2 HBet.
apply (l7_15 M A' B' M A B M); [apply l7_3_2|Midpoint|Midpoint|assumption].
Qed.

Lemma symmetry_preserves_bet : forall A B M A' B',
  midpoint M A A' -> midpoint M B B' ->
  (betweenNonStrict M A' B' <-> betweenNonStrict M A B).
Proof.
intros A B M A' B' HM1 HM2; split; intro HBet;
[apply (symmetry_preseves_bet2 A B M A' B')
|apply (symmetry_preseves_bet1 A B M A' B')]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma bet_cong_bet : forall A B C D,
  A <> B -> betweenNonStrict A B C -> betweenNonStrict A B D ->
  congruent A C B D ->
  betweenNonStrict B C D.
Proof.
intros A B C D HAB HBet1 HBet2 HCong.
destruct (l5_2 A B C D) as [|HBet]; [assumption..|assumption|].
destruct (bet_cong_eq A B D C) as [_ HEq]; [eBetween|eBetween|Cong|].
contradiction.
Qed.

Lemma col_cong_mid : forall A B A' B',
  parallel A B A' B' -> ~ parallelNonReflexive A B A' B' ->
  congruent A B A' B' ->
  exists M, midpoint M A A' /\ midpoint M B B' \/
            midpoint M A B' /\ midpoint M B A'.
Proof.
intros A B A' B' [|[HAB [HA'B' [HCol1 HCol2]]]] HNPS HCong; [contradiction|].
assert (HCol3 : collinear A B A') by ColR.
assert (HCol4 : collinear A B B') by ColR.
assert (Hmid : forall P Q M, collinear A B P -> collinear A B Q ->
                 midpoint M P Q -> collinear A B M).
  {
  intros P Q M HP HQ HM.
  destruct (eq_dec_points P Q); [treat_equalities; Col|].
  apply midpoint_col in HM; ColR.
  }
assert (Href : forall P Q M, collinear A B M -> collinear A B P ->
                 midpoint M P Q -> collinear A B Q).
  {
  intros P Q M HM HP HQ.
  destruct (eq_dec_points M P); [treat_equalities; Col|].
  apply midpoint_col in HQ; ColR.
  }
destruct (midpoint_existence B A') as [N HN].
destruct (symmetric_point_construction A N) as [Y HY].
assert (HColN : collinear A B N) by (apply Hmid with B A'; Col).
assert (HColY : collinear A B Y) by (apply Href with A N; Col).
destruct (l7_20 A' Y B') as [|HY'];
[ColR
|apply cong_transitivity with A B; [|assumption];
 apply cong_right_commutativity, (l7_13 N); Midpoint
|subst; exists N; right; split; assumption|].
destruct (midpoint_existence A A') as [M HM].
destruct (symmetric_point_construction B M) as [X HX].
assert (HColM : collinear A B M) by (apply Hmid with A A'; Col).
assert (HColX : collinear A B X) by (apply Href with B M; Col).
destruct (l7_20 A' X B') as [|HX'];
[ColR|apply cong_transitivity with A B; [apply (l7_13 M); Midpoint|assumption]
|subst; exists M; left; split; assumption|].
assert (HXY : X = Y) by (apply (l7_9 X Y A' B'); assumption).
subst Y; exfalso; apply HAB.
destruct (symmetric_point_construction N M) as [N' HN'].
assert (HNN' : N' = N).
  {
  apply (l7_17 X A); [|Midpoint].
  apply (symmetry_preserves_midpoint B N A' X N' A M); Midpoint.
  }
subst N'; apply l7_3 in HN'; subst N.
assert (HXA' : X = A') by (apply (symmetric_point_uniqueness A M); assumption).
subst X; apply (l7_9 A B M A'); assumption.
Qed.

Lemma mid_par_cong1 : forall A B A' B' M,
  A <> B -> midpoint M A A' -> midpoint M B B' ->
  congruent A B A' B' /\ parallel A B A' B'.
Proof.
intros A B A' B' M HAB HM1 HM2.
split; [apply (l7_13 M); Midpoint|apply (l12_17 A B A' B' M); assumption].
Qed.

Lemma mid_par_cong2 : forall A B A' B' M,
  A <> B' -> midpoint M A A' -> midpoint M B B' ->
  congruent A B' A' B /\ parallel A B' A' B.
Proof.
intros A B A' B' M HAB' HM1 HM2.
apply (mid_par_cong1 A B' A' B M); Midpoint.
Qed.

Lemma mid_par_cong : forall A B A' B' M,
  A <> B -> A <> B' -> midpoint M A A' -> midpoint M B B' ->
  congruent A B A' B' /\ congruent A B' A' B /\
  parallel A B A' B' /\ parallel A B' A' B.
Proof.
intros A B A' B' M HAB HAB' HM1 HM2.
destruct (mid_par_cong1 A B A' B' M) as [HCong1 HPar1]; [assumption..|].
destruct (mid_par_cong2 A B A' B' M) as [HCong2 HPar2]; [assumption..|].
repeat split; assumption.
Qed.

Lemma midpoint_cong_uniqueness : forall A B C D M,
  collinear A B C -> midpoint M A B /\ midpoint M C D ->
  congruent A B C D ->
  A = C /\ B = D \/ A = D /\ B = C.
Proof.
intros A B C D M HCol [HM1 HM2] HCong.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; auto|].
assert (HCong' : congruent M A M C)
  by (apply cong_commutativity, (cong_cong_half_1 A M B C M D); assumption).
destruct (l7_20 M A C) as [|HM3];
[apply midpoint_col in HM1; ColR|assumption| |].
- subst C; left; split; [reflexivity|].
  apply (symmetric_point_uniqueness A M); assumption.
- assert (HBC : B = C) by (apply (symmetric_point_uniqueness A M); assumption).
  subst C; right; split; [|reflexivity].
  apply (symmetric_point_uniqueness B M); Midpoint.
Qed.

Lemma plgf_mid_aux : forall A B C D,
  collinear A B C /\ collinear A B D /\ congruent A B C D /\
  congruent A D C B /\ (A <> C \/ B <> D) ->
  exists M, midpoint M A C /\ midpoint M B D.
Proof.
intros A B C D [HCol1 [HCol2 [HCong1 [HCong2 HNEq]]]].
destruct (eq_dec_points A B) as [|HAB].
- subst B; treat_equalities.
  destruct (midpoint_existence A C) as [M HM]; exists M; split; assumption.
- assert (HCD : C <> D) by (intro; treat_equalities; auto).
  destruct (col_cong_mid A B C D) as [M [HM|[HM1 HM2]]];
  [right; repeat split; ColR
  |intros [_ HNInter]; apply HNInter; exists C; split; Col
  |assumption|exists M; assumption|exfalso].
  destruct (midpoint_cong_uniqueness A D C B M) as [[HAC HBD]|[HAB' _]];
  [ColR|split; Midpoint|assumption|subst; destruct HNEq; auto|contradiction].
Qed.

Lemma mid_plgs_aux : forall A B C D M,
  ~ collinear A B C -> midpoint M A C -> midpoint M B D ->
  oppositeSides A C B D /\ parallel A B C D /\ congruent A B C D.
Proof.
intros A B C D M HNCol HM1 HM2.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
split; [apply mid_two_sides with M; Col|].
split; [apply (l12_17 A B C D M); assumption|apply (l7_13 M); Midpoint].
Qed.

(** Characterizations of parallelograms *)

Lemma plgs__plg : forall A B C D,
  parallelogramNdg A B C D -> parallelogram A B C D.
Proof.
intros A B C D [HPlg _]; exact HPlg.
Qed.

Lemma plgf__plg : forall A B C D,
  parallelogramFlat A B C D -> parallelogram A B C D.
Proof.
intros A B C D [HPlg _]; exact HPlg.
Qed.

Lemma plg_cases : forall A B C D,
  parallelogram A B C D ->
  parallelogramNdg A B C D \/ parallelogramFlat A B C D.
Proof.
intros A B C D HPlg.
destruct (col_dec A B C); [right|left]; split; assumption.
Qed.

Lemma plg_char : forall A B C D,
  parallelogram A B C D <->
  parallelogramNdg A B C D \/ parallelogramFlat A B C D.
Proof.
intros A B C D; split; [apply plg_cases|].
intros [HPlg|HPlg]; [apply plgs__plg|apply plgf__plg]; assumption.
Qed.

Lemma mid_plg : forall A B C D M,
  (A <> C \/ B <> D) -> midpoint M A C -> midpoint M B D ->
  parallelogram A B C D.
Proof.
intros A B C D M HNEq HM1 HM2.
split; [assumption|exists M; split; assumption].
Qed.

Lemma mid_plgs : forall A B C D M,
  ~ collinear A B C -> midpoint M A C -> midpoint M B D ->
  parallelogramNdg A B C D.
Proof.
intros A B C D M HNCol HM1 HM2.
split; [|assumption].
apply mid_plg with M; [left; intro; subst; Col|assumption..].
Qed.

Lemma mid_plgf : forall A B C D M,
  (A <> C \/ B <> D) -> collinear A B C ->
  midpoint M A C -> midpoint M B D ->
  parallelogramFlat A B C D.
Proof.
intros A B C D M HNEq HCol HM1 HM2.
split; [apply mid_plg with M|]; assumption.
Qed.

Lemma plgs__ts_par_cong : forall A B C D,
  parallelogramNdg A B C D ->
  oppositeSides A C B D /\ parallel A B C D /\ congruent A B C D.
Proof.
intros A B C D [[_ [M [HM1 HM2]]] HNCol].
apply mid_plgs_aux with M; assumption.
Qed.

Lemma plgf_char : forall A B C D,
  parallelogramFlat A B C D <->
  collinear A B C /\ collinear A B D /\ congruent A B C D /\
  congruent A D C B /\ (A <> C \/ B <> D).
Proof.
intros A B C D; split.
- intros [[HNEq [M [HM1 HM2]]] HCol].
  assert (HCol' : collinear A B D).
    {
    destruct (eq_dec_points A C) as [|HAC];
    [subst C; apply l7_3 in HM1; subst M; Col|].
    destruct (eq_dec_points B M) as [|HBM];
    [subst M; apply is_midpoint_id in HM2; subst D; Col|].
    apply midpoint_col in HM1; apply midpoint_col in HM2; ColR.
    }
  repeat split; [assumption|assumption|apply l7_13 with M; Midpoint..
                |assumption].
- intro HSides.
  destruct (plgf_mid_aux A B C D HSides) as [M [HM1 HM2]].
  destruct HSides as [HCol [_ [_ [_ HNEq]]]].
  apply mid_plgf with M; assumption.
Qed.

Lemma plgf_mid : forall A B C D,
  parallelogramFlat A B C D -> exists M, midpoint M A C /\ midpoint M B D.
Proof.
intros A B C D [[_ HM] _]; exact HM.
Qed.

Lemma plgf_permut : forall A B C D,
  parallelogramFlat A B C D -> parallelogramFlat B C D A.
Proof.
intros A B C D HPlgf.
apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong1 [HCong2 HNEq]]]]|..].
apply plgf_char.
destruct (eq_dec_points A B) as [|HAB].
- subst B; treat_equalities.
  repeat split; [Col|Col|Cong|Cong|destruct HNEq; left; assumption].
- assert (HCD : C <> D) by (intro; treat_equalities; auto).
  repeat split; [ColR|Col|Cong|Cong|destruct HNEq; [right|left]; auto].
Qed.

Lemma plgf_sym : forall A B C D,
  parallelogramFlat A B C D -> parallelogramFlat C D A B.
Proof.
intros A B C D HPlgf; apply plgf_permut, plgf_permut, HPlgf.
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_irreflexive : forall A B, ~ parallelogramFlat A B A B.
Proof.
intros A B HPlgf.
apply plgf_char in HPlgf;
[destruct HPlgf as [_ [_ [_ [_ [HF|HF]]]]]|..]; apply HF; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma plgs_irreflexive : forall A B, ~ parallelogramNdg A B A B.
Proof.
intros A B [_ HNCol]; apply HNCol; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma plg_irreflexive : forall A B, ~ parallelogram A B A B.
Proof.
intros A B [[HF|HF] _]; apply HF; reflexivity.
Qed.

Lemma mid_plg_1 : forall A B C D M,
  A <> C -> midpoint M A C -> midpoint M B D ->
  parallelogram A B C D.
Proof.
intros A B C D M HAC HM1 HM2.
apply mid_plg with M; [left|..]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma mid_plg_2 : forall A B C D M,
  B <> D -> midpoint M A C -> midpoint M B D ->
  parallelogram A B C D.
Proof.
intros A B C D M HBD HM1 HM2.
apply mid_plg with M; [right|..]; assumption.
Qed.

Lemma plgf_not_comm : forall A B C D,
  A <> B -> parallelogramFlat A B C D ->
  ~ parallelogramFlat A B D C /\ ~ parallelogramFlat B A C D.
Proof.
intros A B C D HAB HPlgf.
destruct (plgf_mid A B C D HPlgf) as [M HM].
apply plgf_char in HPlgf; [destruct HPlgf as [HCol _]|..].
assert (Haux : congruent A C B D -> A = D /\ C = B).
  {
  intro HCong.
  destruct (midpoint_cong_uniqueness A C B D M) as [[HAB' _]|HEq];
  [Col|assumption|assumption|contradiction|assumption].
  }
split; intro HPlgf; apply plgf_char in HPlgf;
destruct HPlgf as [_ [_ [_ [HCong HNEq]]]];
destruct Haux as [HAD HBC]; [Cong|subst; destruct HNEq; auto
                            |Cong|subst; destruct HNEq; auto].
Qed.

Lemma plgf_cong : forall A B C D,
  parallelogramFlat A B C D -> congruent A B C D /\ congruent A D B C.
Proof.
intros A B C D HPlgf.
apply plgf_char in HPlgf;
[destruct HPlgf as [_ [_ [HCong1 [HCong2 _]]]]|..]; split; Cong.
Qed.

Lemma plgs_one_side : forall A B C D,
  parallelogramNdg A B C D -> sameSide A B C D /\ sameSide C D A B.
Proof.
intros A B C D HPlgs.
destruct (plgs__ts_par_cong A B C D HPlgs)
  as [[_ [HNCol _]] [[HPars|[_ [_ [HCol _]]]] _]];
[split; apply l12_6; Par|exfalso; apply HNCol; Col].
Qed.

Lemma parallelogram_strict_not_col : forall A B C D,
  parallelogramNdg A B C D -> ~ collinear A B C.
Proof.
intros A B C D [_ HNCol]; exact HNCol.
Qed.

Lemma parallelogram_strict_not_col_2 : forall A B C D,
  parallelogramNdg A B C D -> ~ collinear B C D.
Proof.
intros A B C D HPlgs.
destruct (plgs_one_side A B C D HPlgs) as [_ HOS].
intro HCol; apply (one_side_not_col124 C D A B HOS); Col.
Qed.

Lemma parallelogram_strict_not_col_3 : forall A B C D,
  parallelogramNdg A B C D -> ~ collinear C D A.
Proof.
intros A B C D HPlgs.
destruct (plgs__ts_par_cong A B C D HPlgs) as [[_ [HNCol _]] _]; Col.
Qed.

Lemma parallelogram_strict_not_col_4 : forall A B C D,
  parallelogramNdg A B C D -> ~ collinear A B D.
Proof.
intros A B C D HPlgs.
destruct (plgs_one_side A B C D HPlgs) as [HOS _].
apply (one_side_not_col124 A B C D HOS).
Qed.

Lemma plgs__pars : forall A B C D,
  parallelogramNdg A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D HPlgs.
destruct (plgs__ts_par_cong A B C D HPlgs)
  as [_ [[|[_ [_ [_ HCol]]]] _]]; [assumption|].
exfalso; apply (parallelogram_strict_not_col_2 A B C D HPlgs), HCol.
Qed.

Lemma plgs_sym : forall A B C D,
  parallelogramNdg A B C D -> parallelogramNdg C D A B.
Proof.
intros A B C D HPlgs.
assert (HNCol := parallelogram_strict_not_col_3 A B C D HPlgs).
destruct HPlgs as [[_ [M [HM1 HM2]]] _].
apply mid_plgs with M; Midpoint.
Qed.

Lemma plg_sym : forall A B C D,
  parallelogram A B C D -> parallelogram C D A B.
Proof.
intros A B C D [HNEq [M [HM1 HM2]]].
apply mid_plg with M; [destruct HNEq; [left|right]; auto|Midpoint..].
Qed.

Lemma Rhombus_Parallelogram : forall A B C D,
  rhombus A B C D -> parallelogram A B C D.
Proof.
intros A B C D [HPlg _]; exact HPlg.
Qed.

Lemma Rectangle_Parallelogram : forall A B C D,
  rectangle A B C D -> parallelogram A B C D.
Proof.
intros A B C D [HPlg _]; exact HPlg.
Qed.

Lemma plg_cong_rectangle : forall A B C D,
  parallelogram A B C D -> congruent A C B D -> A <> B -> B <> C ->
  rectangle A B C D.
Proof.
intros A B C D HPlg HCong HAB HBC.
split; [|split; [|split]]; assumption.
Qed.

Lemma rectangle_plg_cong : forall A B C D,
  rectangle A B C D -> parallelogram A B C D /\ congruent A C B D.
Proof.
intros A B C D [HPlg [HCong _]]; split; assumption.
Qed.

Lemma rectangle_diffs : forall A B C D,
  rectangle A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof.
intros A B C D [[HNEq [M [HM1 HM2]]] [HCong [HAB HBC]]].
assert (HCong1 : congruent A B C D) by (apply l7_13 with M; Midpoint).
assert (HCong2 : congruent B C D A) by (apply l7_13 with M; Midpoint).
repeat split; auto; intro; subst; treat_equalities; destruct HNEq; auto.
Qed.

Lemma plgf_trivial1 : forall A B, A <> B -> parallelogramFlat A B B A.
Proof.
intros A B HAB.
apply plgf_char; repeat split; [Col|Col|Cong|Cong|left; assumption].
Qed.

Lemma plgf_trivial2 : forall A B, A <> B -> parallelogramFlat A A B B.
Proof.
intros A B HAB.
apply plgf_char; repeat split; [Col|Col|Cong|Cong|left; assumption].
Qed.

Lemma plg_trivial : forall A B, A <> B -> parallelogram A B B A.
Proof.
intros A B HAB; apply plgf__plg, plgf_trivial1, HAB.
Qed.

Lemma plg_trivial1 : forall A B, A <> B -> parallelogram A A B B.
Proof.
intros A B HAB; apply plgf__plg, plgf_trivial2, HAB.
Qed.

Lemma col_not_plgs : forall A B C D,
  collinear A B C -> ~ parallelogramNdg A B C D.
Proof.
intros A B C D HCol [_ HNCol]; contradiction.
Qed.

Lemma plg_col_plgf : forall A B C D,
  collinear A B C -> parallelogram A B C D -> parallelogramFlat A B C D.
Proof.
intros A B C D HCol HPlg; split; assumption.
Qed.

Lemma plg_bet1 : forall A B C D,
  parallelogram A B C D -> betweenNonStrict A C B -> betweenNonStrict D A C.
Proof.
intros A B C D HPlg HBet.
assert (HPlgf : parallelogramFlat A B C D)
  by (split; [assumption|apply bet_col in HBet; Col]).
apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong1 [HCong2 _]]]]|..].
apply between_symmetry, (col_cong2_bet1 B); [Col|Between|Cong|Cong].
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_not_point : forall A B, parallelogramFlat A A B B -> A <> B.
Proof.
intros A B HPlgf HAB; subst B.
apply plgf_char in HPlgf;
[destruct HPlgf as [_ [_ [_ [_ [HF|HF]]]]]|..]; apply HF; reflexivity.
Qed.

Lemma plgf_trivial_neq : forall A C D,
  parallelogramFlat A A C D -> C = D /\ A <> C.
Proof.
intros A C D HPlgf.
apply plgf_char in HPlgf; [destruct HPlgf as [_ [_ [HCong [_ HNEq]]]]|..].
treat_equalities; split; [reflexivity|destruct HNEq; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_trivial_trans : forall A B C,
  parallelogramFlat A A B B -> parallelogramFlat B B C C ->
  parallelogramFlat A A C C \/ A = C.
Proof.
intros A B C _ _.
destruct (eq_dec_points A C) as [|HAC]; [right; assumption|].
left; apply plgf_trivial2, HAC.
Qed.

(* Unused in GeoCoq. *)
Lemma plgf3_mid : forall A B C, parallelogramFlat A B A C -> midpoint A B C.
Proof.
intros A B C HPlgf.
apply plgf_char in HPlgf; [destruct HPlgf as [_ [HCol [HCong [_ HNEq]]]]|..].
destruct (l7_20 A B C) as [HBC|HMid]; [Col|assumption| |assumption].
subst C; destruct HNEq as [HF|HF]; exfalso; apply HF; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma cong3_id : forall A B C D,
  A <> B -> collinear A B C -> collinear A B D -> congruent A B C D ->
  congruent A D B C -> congruent A C B D ->
  A = D /\ B = C \/ A = C /\ B = D.
Proof.
intros A B C D HAB HCol1 HCol2 HCong1 HCong2 HCong3.
destruct (eq_dec_points A C) as [|HAC]; [treat_equalities; auto|].
destruct (plgf_mid_aux A B C D) as [M HM];
[repeat split; [assumption..|Cong|left; assumption]|].
destruct (midpoint_cong_uniqueness A C B D M) as [[HAB' _]|[HAD HCB]];
[Col|assumption|assumption|contradiction|left; split; auto].
Qed.

(* Unused in GeoCoq. *)
Lemma col_cong_mid1 : forall A B C D,
  A <> D -> collinear A B C -> collinear A B D -> congruent A B C D ->
  congruent A C B D ->
  exists M, midpoint M A D /\ midpoint M B C.
Proof.
intros A B C D HAD HCol1 HCol2 HCong1 HCong2.
apply plgf_mid_aux; repeat split; [assumption|assumption|Cong|Cong
                                  |left; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma col_cong_mid2 : forall A B C D,
  A <> C -> collinear A B C -> collinear A B D -> congruent A B C D ->
  congruent A D B C ->
  exists M, midpoint M A C /\ midpoint M B D.
Proof.
intros A B C D HAC HCol1 HCol2 HCong1 HCong2.
apply plgf_mid_aux; repeat split; [assumption|assumption|assumption|Cong
                                  |left; assumption].
Qed.

Lemma plgs_not_col : forall A B C D,
  parallelogramNdg A B C D ->
  ~ collinear A B C /\ ~ collinear B C D /\
  ~ collinear C D A /\ ~ collinear A B D.
Proof.
intros A B C D HPlgs; repeat split;
[apply (parallelogram_strict_not_col A B C D)
|apply (parallelogram_strict_not_col_2 A B C D)
|apply (parallelogram_strict_not_col_3 A B C D)
|apply (parallelogram_strict_not_col_4 A B C D)]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_col_sym_not_col : forall A B B' C,
  ~ collinear A B C -> midpoint A B B' -> ~ collinear A B' C.
Proof.
intros A B B' C HNCol HMid HCol; apply HNCol.
assert (HAB' : A <> B') by (intro; treat_equalities; apply HNCol; Col).
apply midpoint_col in HMid; ColR.
Qed.

Lemma plg_existence : forall A B C, A <> B -> exists D, parallelogram A B C D.
Proof.
intros A B C HAB.
destruct (midpoint_existence A C) as [M HM].
destruct (symmetric_point_construction B M) as [D HD].
exists D; apply mid_plg with M; [|assumption..].
destruct (eq_dec_points A C) as [|HAC]; [right|left; assumption].
intro; treat_equalities; auto.
Qed.

Lemma plgs_diff : forall A B C D,
  parallelogramNdg A B C D ->
  parallelogramNdg A B C D /\ A <> B /\ B <> C /\ C <> D /\ D <> A /\
  A <> C /\ B <> D.
Proof.
intros A B C D HPlgs.
destruct (plgs_not_col A B C D HPlgs) as [HNCol1 [HNCol2 [HNCol3 HNCol4]]].
split; [assumption|assert_diffs; repeat split; auto].
Qed.

(* Unused in GeoCoq. *)
Lemma sym_par : forall A B M, A <> B -> forall A' B',
  midpoint M A A' -> midpoint M B B' -> parallel A B A' B'.
Proof.
intros A B M HAB A' B' HM1 HM2.
apply (l12_17 A B A' B' M); assumption.
Qed.

Lemma col_mid__ts : forall X Y M A A',
  X <> Y -> collinear X Y M -> ~ collinear A X Y -> midpoint M A A' ->
  oppositeSides X Y A A'.
Proof.
intros X Y M A A' HXY HCol HNCol HM.
assert (HAM : A <> M) by (intro; subst; apply HNCol; Col).
repeat split; [assumption| |exists M; split; [Col|apply HM]].
assert (HA'M : A' <> M) by (intro; treat_equalities; auto).
intro HCol'; apply HNCol; apply midpoint_col in HM; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma symmetry_preserves_two_sides : forall A B X Y M A' B',
  collinear X Y M -> oppositeSides X Y A B ->
  midpoint M A A' -> midpoint M B B' ->
  oppositeSides X Y A' B'.
Proof.
intros A B X Y M A' B' HCol HTS HM1 HM2.
assert (Hdup := HTS); destruct Hdup as [HNCol1 [HNCol2 _]].
assert (HXY : X <> Y) by (intro; subst; apply HNCol1; Col).
apply l9_8_2 with B; [apply col_mid__ts with M; assumption|].
apply l9_8_1 with A; apply l9_2;
[assumption|apply col_mid__ts with M; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma symmetry_preserves_one_side : forall A B X Y M A' B',
  collinear X Y M -> sameSide X Y A B ->
  midpoint M A A' -> midpoint M B B' ->
  sameSide X Y A' B'.
Proof.
intros A B X Y M A' B' HCol HOS HM1 HM2.
assert (HNCol1 : ~ collinear A X Y) by (apply one_side_not_col123 in HOS; Col).
assert (HNCol2 : ~ collinear B X Y) by (apply one_side_not_col124 in HOS; Col).
assert (HXY : X <> Y) by (intro; subst; apply HNCol1; Col).
apply l9_8_1 with B; [apply l9_2|apply l9_2, col_mid__ts with M; assumption].
apply l9_8_2 with A; [apply col_mid__ts with M|]; assumption.
Qed.

Lemma plgf_bet : forall A B A' B',
  parallelogramFlat A B B' A' ->
  betweenNonStrict A' B' A /\ betweenNonStrict B' A B \/
  betweenNonStrict A' A B' /\ betweenNonStrict A B' B \/
  betweenNonStrict A A' B /\ betweenNonStrict A' B B' \/
  betweenNonStrict A B A' /\ betweenNonStrict B A' B'.
Proof.
intros A B A' B' HPlgf.
apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong1 [HCong2 HNEq]]]]|..].
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Between|].
assert (HA'B' : A' <> B') by (intro; treat_equalities; auto).
assert (HCol3 : collinear A' B' A) by ColR.
assert (HCol4 : collinear A' B' B) by ColR.
destruct HCol2 as [HBet|[HBet|HBet]].
- do 3 right; split; [assumption|apply (col_cong2_bet1 A); Col; Cong].
- do 2 right; left; split; [Between|].
  apply (col_cong2_bet2 _ A); Col; Between; Cong.
- destruct HCol1 as [HBet'|[HBet'|HBet']].
  + assert (HBet'' : betweenNonStrict A' B B')
      by (apply (outer_transitivity_between2 A' A B B'); auto).
    destruct (bet_cong_eq A' A B B' HBet HBet'') as [HBB' HA'A]; [Cong|].
    subst; destruct HNEq; auto.
  + right; left; split; [eBetween|Between].
  + destruct (eq_dec_points A A') as [|HAA']; [treat_equalities; Between|].
    left; split; [|assumption].
    destruct (l5_2 B A B' A') as [|HBet'']; [auto|Between|Between|Between|].
    assert (HBet3 : betweenNonStrict B A' B')
      by (apply between_symmetry, (outer_transitivity_between B' A' A B);
          Between).
    destruct (bet_cong_eq B A A' B') as [HAA'' _]; [Between|Between|Cong|].
    contradiction.
Qed.

Lemma plgs_existence : forall A B,
  A <> B -> exists C D, parallelogramNdg A B C D.
Proof.
intros A B HAB.
destruct (not_col_exists A B HAB) as [C HNCol].
destruct (plg_existence A B C HAB) as [D HPlg].
exists C, D; split; assumption.
Qed.

Lemma Rectangle_not_triv : forall A, ~ rectangle A A A A.
Proof.
intros A [[[HF|HF] _] _]; apply HF; reflexivity.
Qed.

Lemma Rectangle_not_triv_2 : forall A B, ~ rectangle A B A B.
Proof.
intros A B [[[HF|HF] _] _]; apply HF; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma Square_not_triv : forall A, ~ square A A A A.
Proof.
intros A [HRect _]; apply (Rectangle_not_triv A HRect).
Qed.

(* Unused in GeoCoq. *)
Lemma Square_not_triv_2 : forall A B, ~ square A A B B.
Proof.
intros A B [HRect _].
destruct (rectangle_diffs A A B B HRect) as [HF _]; apply HF; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma Square_not_triv_3 : forall A B, ~ square A B A B.
Proof.
intros A B [HRect _]; apply (Rectangle_not_triv_2 A B HRect).
Qed.

Lemma Square_Rectangle : forall A B C D,
  square A B C D -> rectangle A B C D.
Proof.
intros A B C D [HRect _]; exact HRect.
Qed.

Lemma Square_Parallelogram : forall A B C D,
  square A B C D -> parallelogram A B C D.
Proof.
intros A B C D HSq; apply Rectangle_Parallelogram, Square_Rectangle, HSq.
Qed.

Lemma Rhombus_Rectangle_Square : forall A B C D,
  rhombus A B C D -> rectangle A B C D -> square A B C D.
Proof.
intros A B C D [_ HCong] HRect; split; assumption.
Qed.

Lemma rhombus_neq : forall A B C D, rhombus A B C D -> A <> B /\ B <> C.
Proof.
intros A B C D [[HNEq [M [HM1 HM2]]] HCong].
split; intro; subst; treat_equalities; destruct HNEq; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma rhombus_cong_square : forall A B C D,
  rhombus A B C D -> congruent A C B D -> square A B C D.
Proof.
intros A B C D HRh HCong.
destruct (rhombus_neq A B C D HRh) as [HAB HBC].
apply Rhombus_Rectangle_Square; [assumption|].
apply plg_cong_rectangle; [apply Rhombus_Parallelogram|..]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma Kite_comm : forall A B C D, kite A B C D -> kite C D A B.
Proof.
intros A B C D [HCong1 HCong2]; split; assumption.
Qed.

End Quadrilateral.

(** Adds the pairwise distinctness of the vertices of each rectangle in
    the context. *)
Ltac rect_diffs :=
  repeat match goal with
  | H : rectangle ?A ?B ?C ?D |- _ =>
      let T := fresh in
      assert (T := rectangle_diffs A B C D H); clear H; spliter
  end.