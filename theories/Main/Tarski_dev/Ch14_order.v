Require Export GeoCoq.Main.Tarski_dev.Ch14_prod.

Section Order.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma l14_36_a : forall O E E' A B C,
  Sum O E E' A B C -> onRay O A B -> betweenNonStrict O A C.
Proof.
intros O E E' A B C HSum [HAO [HBO HBet]].
destruct (sum_ar2 O E E' A B C HSum) as [HNC _].
assert (HPlg : parallelogramFlat O A C B)
  by (apply (sum_cong O E E' HNC A B C HSum); left; assumption).
destruct (eq_dec_points A B) as [|HAB].
- subst B.
  apply plgf_char in HPlg; destruct HPlg as [HCol [_ [HCong _]]].
  destruct (l7_20 A O C) as [|HM]; [Col|Cong| |apply midpoint_bet, HM].
  subst C; exfalso; apply HAO, (double_null_null O E E'), HSum.
- apply plgf__plg in HPlg.
  destruct HBet as [HBet|HBet].
  + apply (outer_transitivity_between O A B C); [assumption| |assumption].
    apply between_symmetry, (plg_bet1 B O A C);
      [apply plg_permut, plg_permut, plg_permut, HPlg|Between].
  + apply (outer_transitivity_between2 O B A C); [assumption| |auto].
    apply between_symmetry, (plg_bet1 A O B C); [apply plg_comm2, HPlg|Between].
Qed.

Lemma l14_36_b : forall O E E' A B C,
  Sum O E E' A B C -> onRay O A B -> O <> A /\ O <> C /\ A <> C.
Proof.
intros O E E' A B C HSum HOut.
assert (HBet := l14_36_a O E E' A B C HSum HOut).
destruct HOut as [HAO [HBO _]].
split; [auto|split].
- intro; subst C; apply HAO, eq_sym, between_identity, HBet.
- intro; subst C.
  destruct (sum_ar2 O E E' A B A HSum) as [HNC _].
  apply HBO, (sum_A_B_A O E E' HNC A B HSum).
Qed.

(** Lemma 14.37 *)
Lemma O_not_positive : forall O E, ~ Ps O E O.
Proof.
intros O E [HOO _].
apply HOO; reflexivity.
Qed.

Lemma not_pos_and_neg : forall O E A, ~ (Ps O E A /\ Ng O E A).
Proof.
intros O E A [HP HN]; destruct HN as [_ [_ HBet2]].
destruct HP as [HAO [HEO [HBet1|HBet1]]].
- apply HAO, (between_equality A O E); assumption.
- apply HEO, (between_equality E O A); Between.
Qed.

Lemma pos_not_neg : forall O E A, Ps O E A -> ~ Ng O E A.
Proof.
intros O E A HPs HNg.
apply (not_pos_and_neg O E A); split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma neg_not_pos : forall O E A, Ng O E A -> ~ Ps O E A.
Proof.
intros O E A HNg HPs.
apply (not_pos_and_neg O E A); split; assumption.
Qed.

Lemma opp_pos_neg : forall O E E' A MA,
  Ps O E A -> Opp O E E' A MA -> Ng O E MA.
Proof.
intros O E E' A MA [HAO [HEO HBet]] HOpp.
assert (HM := opp_midpoint O E E' A MA HOpp).
split; [intro; subst MA; apply HAO, eq_sym, is_midpoint_id, l7_2, HM|].
split; [assumption|].
destruct HBet as [HBet|HBet].
- apply (outer_transitivity_between MA O A E);
    [apply between_symmetry, midpoint_bet, HM|assumption|auto].
- apply (between_inner_transitivity MA O E A);
    [apply between_symmetry, midpoint_bet, HM|assumption].
Qed.

Lemma opp_neg_pos : forall O E E' A MA,
  Ng O E A -> Opp O E E' A MA -> Ps O E MA.
Proof.
intros O E E' A MA [HAO [HEO HBet]] HOpp.
assert (HM := opp_midpoint O E E' A MA HOpp).
apply l6_6; split; [assumption|split].
- intro; subst MA; apply HAO, eq_sym, is_midpoint_id, l7_2, HM.
- apply (l5_2 A O E MA); [auto|assumption|apply midpoint_bet, HM].
Qed.

Lemma pos_null_neg : forall O E E' A MA,
  Opp O E E' A MA -> Ps O E A \/ O = A \/ Ps O E MA.
Proof.
intros O E E' A MA HOpp.
destruct (eq_dec_points A O) as [|HAO]; [right; left; auto|].
destruct (sum_ar2 O E E' MA A O HOpp) as [HNC [_ [HA _]]].
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (out_dec O E A) as [HOut|HNOut]; [left; apply l6_6, HOut|].
right; right; apply (opp_neg_pos O E E' A); [|assumption].
split; [assumption|split; [auto|apply between_symmetry, not_out_bet; Col]].
Qed.

Lemma sum_pos_pos : forall O E E' A B AB,
  Ps O E A -> Ps O E B -> Sum O E E' A B AB -> Ps O E AB.
Proof.
intros O E E' A B AB HA HB HSum.
assert (HOut : onRay O A B) by (apply l6_7 with E; [|apply l6_6]; assumption).
destruct (l14_36_b O E E' A B AB HSum HOut) as [HOA [HOAB _]].
assert (HBet := l14_36_a O E E' A B AB HSum HOut).
apply l6_6, l6_7 with A; [apply l6_6, HA|apply bet_out; auto].
Qed.

Lemma prod_pos_pos : forall O E E' A B AB,
  Ps O E A -> Ps O E B -> Prod O E E' A B AB -> Ps O E AB.
Proof.
intros O E E' A B AB [HAO [HEO HA]] [HBO [_ HB]] HProd.
destruct (prod_ar2 O E E' A B AB HProd) as [HNC [HA' [HB' HAB']]].
destruct (grid_not_par O E E' HNC) as [_ [_ [HNP [HOE [HOE' HEE']]]]].
destruct (prod_nd O E E' A B AB HProd HAO HBO) as [HABO _].
destruct HProd as [_ [B' [HPj1 [HB'1 HPj2]]]].
assert (HE'A : E' <> A) by (intro; subst; apply HNC; Col).
assert (HNPar : ~ parallel O E E' A)
  by (intro; apply (grid_col_npar O E E' A HNC HA'); Par).
assert (HP1 : Proj E E' O E' E E')
  by (apply pj_col_project; [auto|auto|Col|assumption|];
      left; apply par_reflexivity; auto).
assert (HP2 : Proj B B' O E' E E')
  by (apply pj_col_project; [auto|auto|Col|assumption..]).
assert (HP3 : Proj O O O E' E E')
  by (apply pj_col_project; [auto|auto|Col|assumption|right; reflexivity]).
assert (HP4 : Proj E' A O E E' A)
  by (apply pj_col_project; [auto|auto|Col|assumption|];
      left; apply par_reflexivity; auto).
assert (HP5 : Proj B' AB O E E' A)
  by (apply pj_col_project; [auto|auto|Col|assumption..]).
assert (HP6 : Proj O O O E E' A)
  by (apply pj_col_project; [auto|auto|Col|assumption|right; reflexivity]).
split; [assumption|split; [assumption|]].
destruct HB as [HB|HB].
- assert (HBet1 : betweenNonStrict O B' E')
    by (apply (project_preserves_bet O E' E E' O B E O B' E'); assumption).
  assert (HBet2 : betweenNonStrict O AB A)
    by (apply (project_preserves_bet O E E' A O B' E' O AB A); assumption).
  destruct HA as [HA|HA];
    [left; apply (between_exchange4 O AB A E)|apply (l5_3 O AB E A)];
    assumption.
- assert (HBet1 : betweenNonStrict O E' B')
    by (apply (project_preserves_bet O E' E E' O E B O E' B'); assumption).
  assert (HBet2 : betweenNonStrict O A AB)
    by (apply (project_preserves_bet O E E' A O E' B' O A AB); assumption).
  destruct HA as [HA|HA].
  + destruct (l5_1 O A E AB) as [HBet|HBet];
      [auto|assumption|assumption|right|left]; assumption.
  + right; apply (between_exchange4 O E A AB); assumption.
Qed.

Lemma ltP_ar2 : forall O E E' A B, LtP O E E' A B -> Ar2 O E E' A B A.
Proof.
intros O E E' A B [D [HDiff _]].
destruct (diff_ar2 O E E' B A D HDiff) as [HNC [HB [HA _]]].
repeat split; assumption.
Qed.

Lemma ltP_neq : forall O E E' A B, LtP O E E' A B -> A <> B.
Proof.
intros O E E' A B [D [HDiff [HDO _]]] HAB.
subst B; apply HDO; symmetry.
apply (null_vector A), eqv_sym, (diff__eqv O E E' A A D HDiff).
Qed.

Lemma leP_refl : forall O E E' A, LeP O E E' A A.
Proof.
intros O E E' A.
right; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma ltP_sum_pos : forall O E E' A B C,
  Ps O E B -> Sum O E E' A B C -> LtP O E E' A C.
Proof.
intros O E E' A B C HPs HSum.
exists B; split; [apply sum_diff, HSum|assumption].
Qed.

Lemma diff_pos_diff_neg : forall O E E' A B AmB BmA,
  Diff O E E' A B AmB -> Diff O E E' B A BmA -> Ps O E AmB -> Ng O E BmA.
Proof.
intros O E E' A B AmB BmA HDiff1 HDiff2 HPs.
apply (opp_pos_neg O E E' AmB); [|apply (diff_opp O E E' A B)]; assumption.
Qed.

Lemma leP_asym : forall O E E' A B,
  LeP O E E' A B -> LeP O E E' B A -> A = B.
Proof.
intros O E E' A B [[BmA [HDiff1 HPs1]]|HAB] [[AmB [HDiff2 HPs2]]|HBA];
  [|symmetry; assumption|assumption..].
exfalso; apply (not_pos_and_neg O E AmB); split; [assumption|].
apply (diff_pos_diff_neg O E E' B A BmA); assumption.
Qed.

Lemma leP_trans : forall O E E' A B C,
  LeP O E E' A B -> LeP O E E' B C -> LeP O E E' A C.
Proof.
intros O E E' A B C [[dBA [HDiff1 HPs1]]|HAB] [[dCB [HDiff2 HPs2]]|HBC].
- destruct (diff_ar2 O E E' B A dBA HDiff1) as [HNC [_ [_ HdBA]]].
  destruct (diff_ar2 O E E' C B dCB HDiff2) as [_ [_ [_ HdCB]]].
  destruct (sum_exists O E E' HNC dCB dBA HdCB HdBA) as [dCA HSum].
  left; exists dCA; split;
    [apply (sum_diff_diff_b O E E' A B C dBA dCB)
    |apply (sum_pos_pos O E E' dCB dBA)]; assumption.
- subst C; left; exists dBA; split; assumption.
- subst B; left; exists dCB; split; assumption.
- subst; right; reflexivity.
Qed.

Lemma compatibility_of_sum_with_order : forall O E E' A B C APC BPC,
  LeP O E E' A B -> Sum O E E' A C APC -> Sum O E E' B C BPC ->
  LeP O E E' APC BPC.
Proof.
intros O E E' A B C APC BPC [[D [HDiff HPs]]|HAB] HAPC HBPC.
- destruct (sum_ar2 O E E' A C APC HAPC) as [HNC _].
  left; exists D; split; [|assumption].
  apply sum_diff, (sum_assoc_1 O E E' C A D APC B BPC);
    [apply (sum_comm O E E' HNC)|apply diff_sum|apply (sum_comm O E E' HNC)];
    assumption.
- subst B; right; apply (sum_uniqueness O E E' A C); assumption.
Qed.

(* sum_preserves leP : a <= x /\ b <= y => a + b <= x + y *)

(* Unused in GeoCoq. *)
Lemma leP_sum_leP : forall O E E' A B C X Y Z,
  LeP O E E' A X -> LeP O E E' B Y -> Sum O E E' A B C -> Sum O E E' X Y Z ->
  LeP O E E' C Z.
Proof.
intros O E E' A B C X Y Z HLe1 HLe2 HSum1 HSum2.
destruct (sum_ar2 O E E' A B C HSum1) as [HNC [_ [HB _]]].
destruct (sum_ar2 O E E' X Y Z HSum2) as [_ [HX _]].
destruct (sum_exists O E E' HNC X B HX HB) as [XB HXB].
apply leP_trans with XB;
  [apply (compatibility_of_sum_with_order O E E' A X B C XB); assumption|].
apply (compatibility_of_sum_with_order O E E' B Y X XB Z);
  [|apply (sum_comm O E E' HNC)..]; assumption.
Qed.

Lemma square_pos : forall O E E' A A2,
  O <> A -> Prod O E E' A A A2 -> Ps O E A2.
Proof.
intros O E E' A A2 HOA HA2.
destruct (prod_ar2 O E E' A A A2 HA2) as [HNC [HA _]].
destruct (opp_exists O E E' HNC A HA) as [MA HMA].
destruct (pos_null_neg O E E' A MA HMA) as [HPs|[|HPs]];
  [apply (prod_pos_pos O E E' A A); assumption|contradiction|].
apply (prod_pos_pos O E E' MA MA); [assumption|assumption|].
destruct (opp_exists O E E' HNC E (col_trivial_2 O E)) as [ME HME].
apply (prod_assoc1 O E E' A ME MA MA A A2);
  [apply opp_prod
  |apply prod_comm, opp_prod; [|apply (opp_comm O E E' HNC)]
  |]; assumption.
Qed.

(** Lemma 14.40 states that we have an ordered field. *)

Lemma col_pos_or_neg : forall O E X,
  O <> E -> O <> X -> collinear O E X -> Ps O E X \/ Ng O E X.
Proof.
intros O E X HOE HOX HC.
destruct HC as [HB|[HB|HB]].
- left ; split; [auto|split; [auto|Between]].
- left ; split; [auto|split; [auto|Between]].
- right; split; [auto|split; [auto|Between]].
Qed.

Lemma ltP_neg : forall O E E' A, LtP O E E' A O -> Ng O E A.
Proof.
intros O E E' A [D [HDiff HPs]].
destruct (diff_ar2 O E E' O A D HDiff) as [HNC _].
apply (opp_pos_neg O E E' D);
  [assumption|apply (opp_comm O E E' HNC), diff_O_A_opp, HDiff].
Qed.

Lemma ps_le : forall O E E' X,
  ~ collinear O E E' -> betweenNonStrict O X E \/ betweenNonStrict O E X ->
  LeP O E E' O X.
Proof.
intros O E E' X HNC HBet.
destruct (eq_dec_points O X) as [|HOX]; [right; assumption|left].
exists X; split; [apply diff_A_O; [|destruct HBet]; Col|].
assert_diffs; repeat (split; Col).
Qed.

Lemma lt_diff_ps : forall O E E' X Y XMY,
  collinear O E X -> collinear O E Y -> LtP O E E' Y X ->
  Diff O E E' X Y XMY -> Ps O E XMY.
Proof.
intros O E E' X Y XMY HX HY [XMY' [HDiff HPs]] HXMY.
rewrite (diff_uniqueness O E E' X Y XMY XMY'); assumption.
Qed.

Lemma col_2_le_or_ge : forall O E E' A B,
  ~ collinear O E E' -> collinear O E A -> collinear O E B ->
  LeP O E E' A B \/ LeP O E E' B A.
Proof.
intros O E E' A B HNC HA HB.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (eq_dec_points A B) as [|HAB]; [left; right; assumption|].
destruct (diff_exists O E E' B A HNC HB HA) as [D HD].
destruct (diff_ar2 O E E' B A D HD) as [_ [_ [_ HColD]]].
assert (HDO : O <> D)
  by (intro; subst D; apply HAB, eq_sym, (diff_null_eq O E E'), HD).
destruct (col_pos_or_neg O E D HOE HDO HColD) as [HPs|HNg];
  [left; left; exists D; split; assumption|].
destruct (diff_exists O E E' A B HNC HA HB) as [MD HMD].
right; left; exists MD; split; [assumption|].
apply (opp_neg_pos O E E' D); [|apply (diff_opp O E E' B A)]; assumption.
Qed.

Lemma compatibility_of_prod_with_order : forall O E E' A B AB,
  LeP O E E' O A -> LeP O E E' O B -> Prod O E E' A B AB ->
  LeP O E E' O AB.
Proof.
intros O E E' A B AB [[A' [HDiff1 HPsA]]|HA] [[B' [HDiff2 HPsB]]|HB] HAB.
- destruct (prod_ar2 O E E' A B AB HAB) as [HNC [HA [HB HAB']]].
  assert (HA' : A' = A)
    by (apply (diff_uniqueness O E E' A O); [|apply diff_A_O]; assumption).
  assert (HB' : B' = B)
    by (apply (diff_uniqueness O E E' B O); [|apply diff_A_O]; assumption).
  subst A' B'; left; exists AB; split;
    [apply diff_A_O|apply (prod_pos_pos O E E' A B)]; assumption.
- subst B; rewrite (prod_O_r_eq O E E' A AB HAB); apply leP_refl.
- subst A; rewrite (prod_O_l_eq O E E' B AB HAB); apply leP_refl.
- subst A; rewrite (prod_O_l_eq O E E' B AB HAB); apply leP_refl.
Qed.

Lemma pos_inv_pos : forall O E E' A IA,
  O <> A -> LeP O E E' O A -> Prod O E E' IA A E -> LeP O E E' O IA.
Proof.
intros O E E' A IA HOA [[A' [HDiff HPsA]]|HOA'] HIA; [|contradiction].
destruct (prod_ar2 O E E' IA A E HIA) as [HNC [HIA' [HA _]]].
assert (HA' : A' = A)
  by (apply (diff_uniqueness O E E' A O); [|apply diff_A_O]; assumption).
subst A'; left; exists IA; split; [apply diff_A_O; assumption|].
destruct (opp_exists O E E' HNC IA HIA') as [MIA HMIA].
destruct (pos_null_neg O E E' IA MIA HMIA) as [HPs|[HOIA|HPs]];
  [assumption| |exfalso].
- exfalso; subst IA; apply HNC.
  rewrite (prod_O_l_eq O E E' A E HIA); Col.
- destruct (opp_exists O E E' HNC E (col_trivial_2 O E)) as [ME HME].
  destruct (sum_ar2 O E E' ME E O HME) as [_ [HME' _]].
  assert (HProd : Prod O E E' MIA A ME)
    by (apply (prod_assoc1 O E E' ME IA A MIA E ME);
        [apply prod_comm, opp_prod|assumption|apply prod_1_r]; assumption).
  apply (not_pos_and_neg O E ME); split;
    [apply (prod_pos_pos O E E' MIA A); assumption|].
  apply (opp_pos_neg O E E' E); [|assumption].
  apply out_trivial; intro; subst; apply HNC; Col.
Qed.

Lemma le_pos_prod_le : forall O E E' A B C AC BC,
  LeP O E E' A B -> LeP O E E' O C ->
  Prod O E E' A C AC -> Prod O E E' B C BC ->
  LeP O E E' AC BC.
Proof.
intros O E E' A B C AC BC HLe HPsC HAC HBC.
destruct (prod_ar2 O E E' A C AC HAC) as [HNC [HA [HC HAC']]].
destruct (prod_ar2 O E E' B C BC HBC) as [_ [HB _]].
destruct (diff_exists O E E' B A HNC HB HA) as [BMA HBMA].
destruct (diff_ar2 O E E' B A BMA HBMA) as [_ [_ [_ HBMA']]].
destruct (prod_exists O E E' HNC BMA C HBMA' HC) as [D HD].
assert (HDiff : Diff O E E' BC AC D)
  by (apply sum_diff, (distr_r O E E' A BMA C B AC D BC);
      [apply diff_sum|..]; assumption).
assert (HLe' : LeP O E E' O BMA).
  {
  destruct HLe as [[D' [HDiff' HPs]]|HAB].
  - left; exists BMA; split; [apply diff_A_O; assumption|].
    rewrite (diff_uniqueness O E E' B A BMA D'); assumption.
  - subst B; right; symmetry.
    apply (diff_uniqueness O E E' A A); [|apply diff_null]; assumption.
  }
apply (compatibility_of_sum_with_order O E E' O D AC AC BC);
  [apply (compatibility_of_prod_with_order O E E' BMA C)
  |apply sum_O_B
  |apply (sum_comm O E E' HNC), diff_sum]; assumption.
Qed.

Lemma bet_lt12_le23 : forall O E E' A B C,
  betweenNonStrict A B C -> LtP O E E' A B -> LeP O E E' B C.
Proof.
intros O E E' A B C HBet HLt.
destruct (eq_dec_points B C) as [|HBC]; [right; assumption|].
destruct (ltP_ar2 O E E' A B HLt) as [HNC [HColA [HColB _]]].
assert (HAB := ltP_neq O E E' A B HLt).
assert (HColC : collinear O E C) by (assert_diffs; ColR).
destruct (eq_dec_points O B) as [|HOB];
  [subst B; apply ltP_neg in HLt; destruct HLt as [HAO [_ HBet']];
   apply ps_le; [assumption|apply l5_2 with A; auto]|].
destruct (diff_exists O E E' A B HNC HColA HColB) as [AMB HAMB].
destruct (diff_exists O E E' C B HNC HColC HColB) as [CMB HCMB].
assert (HP1 : parallelogram A AMB O B)
  by (apply plg_sym, plgf__plg, diff_to_plg with E E'; auto).
assert (HP2 : parallelogram O B C CMB)
  by (apply plgf__plg, diff_to_plg with E E'; auto).
destruct (plg_pseudo_trans A AMB O B C CMB HP1 HP2) as [HP3|];
  [|spliter; contradiction].
apply plg_cong in HP1; apply plg_cong in HP2; apply plg_cong in HP3; spliter.
assert (HBet' : betweenNonStrict AMB O CMB)
  by (apply l4_6 with A B C; repeat split; Cong).
destruct HLt as [BMA [HBMA HPs]].
assert (HNg : Ng O E AMB)
  by (apply diff_pos_diff_neg with E' B A BMA; assumption).
destruct HNg as [HAMBO [_ HBet'']].
apply (compatibility_of_sum_with_order O E E' O CMB B);
  [apply ps_le; [assumption|apply l5_2 with AMB; auto]
  |apply sum_O_B; assumption
  |apply sum_comm, diff_sum; assumption].
Qed.

Lemma bet_lt12_le13 : forall O E E' A B C,
  betweenNonStrict A B C -> LtP O E E' A B -> LeP O E E' A C.
Proof.
intros O E E' A B C HBet HLt.
apply leP_trans with B; [left; assumption|].
apply (bet_lt12_le23 O E E' A); assumption.
Qed.

Lemma opp_2_le_le : forall O E E' A MA B MB,
  Opp O E E' A MA -> Opp O E E' B MB -> LeP O E E' A B -> LeP O E E' MB MA.
Proof.
intros O E E' A MA B MB HOppA HOppB HLe.
destruct (sum_ar2 O E E' MA A O HOppA) as [HNC [HMA _]].
destruct (sum_ar2 O E E' MB B O HOppB) as [_ [HMB _]].
destruct (sum_exists O E E' HNC MA MB HMA HMB) as [MAMB HMAMB].
apply (compatibility_of_sum_with_order O E E' A B MAMB); [assumption| |].
- apply (sum_assoc_2 O E E' A MA MB O MAMB MB);
    [apply (sum_comm O E E' HNC)|assumption|apply sum_O_B]; assumption.
- apply (sum_assoc_2 O E E' B MB MA O MAMB MA);
    [apply (sum_comm O E E' HNC)..|apply sum_O_B]; assumption.
Qed.

(** The opposite map reverses the order and preserves betweenness. *)

Lemma bet_lt21_le32 : forall O E E' A B C,
  betweenNonStrict A B C -> LtP O E E' B A -> LeP O E E' C B.
Proof.
intros O E E' A B C HBet HLt.
destruct (ltP_ar2 O E E' B A HLt) as [HNC [HB [HA _]]].
destruct (eq_dec_points B C) as [|HBC]; [right; auto|].
assert (HAB := ltP_neq O E E' B A HLt).
assert (HC : collinear O E C) by ColR.
destruct (opp_exists O E E' HNC A HA) as [MA HMA].
destruct (opp_exists O E E' HNC B HB) as [MB HMB].
destruct (opp_exists O E E' HNC C HC) as [MC HMC].
assert (HBet' : betweenNonStrict MA MB MC)
  by (apply (l7_15 A B C MA MB MC O); [apply (opp_midpoint O E E')..|];
      assumption).
destruct (opp_2_le_le O E E' B MB A MA) as [HLt'|HMAB];
  [assumption..|left; assumption| |].
- apply (opp_2_le_le O E E' MB B MC C);
    [apply (opp_comm O E E' HNC)..|apply (bet_lt12_le23 O E E' MA)];
    assumption.
- exfalso; subst MB.
  apply HAB, (opp_uniqueness O E E' HNC MA);
    apply (opp_comm O E E' HNC); assumption.
Qed.

Lemma bet_lt21_le31 : forall O E E' A B C,
  betweenNonStrict A B C -> LtP O E E' B A -> LeP O E E' C A.
Proof.
intros O E E' A B C HBet HLt.
apply leP_trans with B; [|left; assumption].
apply (bet_lt21_le32 O E E' A); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma diff_2_le_le : forall O E E' A B C AMC BMC,
  Diff O E E' A C AMC -> Diff O E E' B C BMC -> LeP O E E' A B ->
  LeP O E E' AMC BMC.
Proof.
intros O E E' A B C AMC BMC HAMC HBMC HLe.
destruct (diff_ar2 O E E' A C AMC HAMC) as [HNC [_ [HC _]]].
destruct (opp_exists O E E' HNC C HC) as [MC HMC].
apply (compatibility_of_sum_with_order O E E' A B MC); [assumption| |].
- destruct HAMC as [MC' [HMC' HSum]].
  rewrite (opp_uniqueness O E E' HNC C MC MC'); assumption.
- destruct HBMC as [MC' [HMC' HSum]].
  rewrite (opp_uniqueness O E E' HNC C MC MC'); assumption.
Qed.

End Order.