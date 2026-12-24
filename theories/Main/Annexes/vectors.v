(* Gabriel Braun February 2013 *)

Require Export GeoCoq.Main.Annexes.quadrilaterals_inter_dec.

Section Vectors.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** Two vectors AB and CD are equal if and only if the segments AD and BC
    have the same midpoint. This characterization does not need a case
    distinction between strict, flat and degenerate parallelograms. *)

Lemma eqv_mid_char : forall A B C D,
  EqV A B C D <-> exists M, midpoint M A D /\ midpoint M B C.
Proof.
intros A B C D; split.
- intros [[_ HM]|[HAB HCD]]; [assumption|subst B D].
  destruct (midpoint_existence A C) as [M HM].
  exists M; split; assumption.
- intros [M [HM1 HM2]].
  destruct (eq_dec_points A D) as [HAD|HAD];
  [destruct (eq_dec_points B C) as [HBC|HBC]|].
  + subst D C; apply l7_3 in HM1; subst M; apply l7_3 in HM2; subst B.
    right; split; reflexivity.
  + left; split; [right; assumption|exists M; split; assumption].
  + left; split; [left; assumption|exists M; split; assumption].
Qed.

Lemma eqv_refl : forall A B, EqV A B A B.
Proof.
intros A B.
destruct (midpoint_existence A B) as [M HM].
apply eqv_mid_char; exists M; split; Midpoint.
Qed.

Lemma eqv_sym : forall A B C D, EqV A B C D -> EqV C D A B.
Proof.
intros A B C D H.
apply eqv_mid_char in H; [destruct H as [M [HM1 HM2]]|..].
apply eqv_mid_char; exists M; split; Midpoint.
Qed.

Lemma eqv_trans : forall A B C D E F,
  EqV A B C D -> EqV C D E F -> EqV A B E F.
Proof.
intros A B C D E F [HPlg1|[HAB HCD]] [HPlg2|[HCD' HEF]].
- destruct (plg_pseudo_trans A B D C E F HPlg1 (plg_comm2 C D F E HPlg2))
    as [|[HAB [_ [HEF _]]]]; [left|right]; auto.
- subst C E; right; split; [|reflexivity].
  apply (cong_identity A B D), (plg_cong_1 A B D D HPlg1).
- subst A C; right; split; [reflexivity|symmetry].
  apply (cong_identity F E D), cong_symmetry, (plg_cong_1 D D F E HPlg2).
- subst; right; split; reflexivity.
Qed.

Lemma eqv_comm : forall A B C D, EqV A B C D -> EqV B A D C.
Proof.
intros A B C D HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply eqv_mid_char; exists M; split; assumption.
Qed.

Lemma vector_construction : forall A B C, exists D, EqV A B C D.
Proof.
intros A B C.
destruct (midpoint_existence B C) as [M HM].
destruct (symmetric_point_construction A M) as [D HD].
exists D; apply eqv_mid_char; exists M; split; assumption.
Qed.

Lemma vector_construction_uniqueness : forall A B C D D',
  EqV A B C D -> EqV A B C D' -> D = D'.
Proof.
intros A B C D D' HEqV1 HEqV2.
apply eqv_mid_char in HEqV1; [destruct HEqV1 as [M [HM1 HM2]]|..].
apply eqv_mid_char in HEqV2; [destruct HEqV2 as [M' [HM1' HM2']]|..].
assert (HMM' : M = M') by (apply (l7_17 B C); assumption).
subst M'; apply (symmetric_point_uniqueness A M); assumption.
Qed.

Lemma null_vector : forall A B C, EqV A A B C -> B = C.
Proof.
intros A B C HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply (symmetric_point_uniqueness A M); assumption.
Qed.

Lemma vector_uniqueness : forall A B C, EqV A B A C -> B = C.
Proof.
intros A B C HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply (symmetric_point_uniqueness A M); Midpoint.
Qed.

Lemma eqv_trivial : forall A B, EqV A A B B.
Proof.
intros A B; right; split; reflexivity.
Qed.

Lemma eqv_permut : forall A B C D, EqV A B C D -> EqV A C B D.
Proof.
intros A B C D HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply eqv_mid_char; exists M; split; Midpoint.
Qed.

Lemma eqv_par : forall A B C D, A <> B -> EqV A B C D -> parallel A B C D.
Proof.
intros A B C D HAB HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply par_right_comm, (l12_17 A B D C M); assumption.
Qed.

Lemma eqv_opp_null : forall A B, EqV A B B A -> A = B.
Proof.
intros A B HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply l7_3 in HM1; apply l7_3 in HM2; congruence.
Qed.

Lemma eqv_sum : forall A B C A' B' C',
  EqV A B A' B' -> EqV B C B' C' -> EqV A C A' C'.
Proof.
intros A B C A' B' C' HEqV1 HEqV2.
apply eqv_permut, (eqv_trans A A' B B'); apply eqv_permut; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma null_sum : forall A B C, SumV A B B A C C.
Proof.
intros A B C D' HEqV.
assert (HAD' : A = D') by (apply (vector_uniqueness B); assumption).
subst; apply eqv_trivial.
Qed.

(* Unused in GeoCoq. *)
Lemma chasles : forall A B C, SumV A B B C A C.
Proof.
intros A B C D' HEqV.
assert (HCD' : C = D') by (apply (vector_uniqueness B); assumption).
subst; apply eqv_refl.
Qed.

Lemma eqv_mid : forall A B C, EqV A B B C -> midpoint B A C.
Proof.
intros A B C HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
apply l7_3 in HM2; subst M; assumption.
Qed.

Lemma mid_eqv : forall A B C, midpoint A B C -> EqV B A A C.
Proof.
intros A B C HM.
apply eqv_mid_char; exists A; split; [assumption|apply l7_3_2].
Qed.

(** A translation is the composition of two point reflections. *)

Lemma eqv_mid2__mid : forall A A' X X' Y K,
  EqV A A' X X' -> midpoint A X Y -> midpoint K A A' -> midpoint K Y X'.
Proof.
intros A A' X X' Y K HEqV HY HK.
assert (HEqV' : EqV A Y X' A').
  {
  apply eqv_trans with X A; [apply eqv_sym, mid_eqv, HY|].
  apply eqv_comm, eqv_permut, HEqV.
  }
apply eqv_mid_char in HEqV'; [destruct HEqV' as [M [HM1 HM2]]|..].
assert (HMK : M = K) by (apply (l7_17 A A'); assumption).
subst; assumption.
Qed.

(** Translations preserve betweenness. *)

Lemma eqv2_bet__bet : forall A A' B B' C C',
  EqV A A' B B' -> EqV A A' C C' -> betweenNonStrict A B C ->
  betweenNonStrict A' B' C'.
Proof.
intros A A' B B' C C' HEqV1 HEqV2 HBet.
destruct (midpoint_existence A A') as [K HK].
destruct (symmetric_point_construction B A) as [B0 HB0].
destruct (symmetric_point_construction C A) as [C0 HC0].
apply (l7_15 A B0 C0 A' B' C' K);
[assumption|apply (eqv_mid2__mid A A' B); assumption
|apply (eqv_mid2__mid A A' C); assumption|].
apply (l7_15 A B C A B0 C0 A); [apply l7_3_2|assumption..].
Qed.

Lemma eqv2_out__out : forall A A' B B' C C',
  EqV A A' B B' -> EqV A A' C C' -> onRay A B C -> onRay A' B' C'.
Proof.
intros A A' B B' C C' HEqV1 HEqV2 [HAB [HAC HBet]].
repeat split.
- intro; subst B'; apply HAB; symmetry.
  apply (null_vector A'), eqv_sym, eqv_permut, HEqV1.
- intro; subst C'; apply HAC; symmetry.
  apply (null_vector A'), eqv_sym, eqv_permut, HEqV2.
- destruct HBet; [left|right]; apply (eqv2_bet__bet A A' B B' C C') ||
  apply (eqv2_bet__bet A A' C C' B B'); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sumv_sym : forall A B C D E F,
  SumV A B C D E F -> SumV C D A B E F.
Proof.
intros A B C D E F HSum D' HEqV.
destruct (vector_construction C D B) as [D'' HEqV'].
destruct (vector_construction C D A) as [Y HY].
apply eqv_trans with A D''; [|apply HSum, HEqV'].
apply eqv_sum with D Y; [assumption|].
apply eqv_trans with A B; [apply eqv_sym, HEqV|].
apply eqv_permut, eqv_trans with C D; [apply eqv_sym|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma opposite_sum : forall A B C D E F,
  SumV A B C D E F -> SumV B A D C F E.
Proof.
intros A B C D E F HSum D0 HEqV0.
destruct (vector_construction C D B) as [D' HEqV].
assert (HEqV1 := HSum D' HEqV).
assert (HEqV2 : EqV D' B A D0)
  by (apply eqv_trans with D C; [apply eqv_sym, eqv_comm, HEqV|assumption]).
apply eqv_permut in HEqV2.
apply eqv_trans with D' A; [apply eqv_sym, HEqV2|apply eqv_comm, HEqV1].
Qed.

(* Unused in GeoCoq. *)
Lemma null_sum_eq : forall A B C D, SumV A B B C D D -> A = C.
Proof.
intros A B C D HSum.
destruct (vector_construction B C B) as [D' HEqV].
assert (HAD' : A = D') by (apply (null_vector D), eqv_sym, HSum, HEqV).
subst; symmetry; apply (vector_uniqueness B), HEqV.
Qed.

(* Unused in GeoCoq. *)
Lemma is_to_ise : forall A B C D E F,
  SumV A B C D E F -> SumV_exists A B C D E F.
Proof.
intros A B C D E F HSum.
destruct (vector_construction C D B) as [D' HEqV].
exists D'; split; [apply eqv_sym, HEqV|apply HSum, HEqV].
Qed.

(* Unused in GeoCoq. *)
Lemma ise_to_is : forall A B C D E F,
  SumV_exists A B C D E F -> SumV A B C D E F.
Proof.
intros A B C D E F [D' [HEqV1 HEqV2]] D'' HEqV.
assert (HD'D'' : D' = D'')
  by (apply (vector_construction_uniqueness C D B); [apply eqv_sym|];
      assumption).
subst; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sumv_exists : forall A B C D, exists E F, SumV A B C D E F.
Proof.
intros A B C D.
destruct (vector_construction C D B) as [F HEqV].
exists A, F; intros D' HEqV'.
assert (HD'F : D' = F)
  by (apply (vector_construction_uniqueness C D B); assumption).
subst; apply eqv_refl.
Qed.

(* Unused in GeoCoq. *)
Lemma sumv_uniqueness : forall A B C D E F E' F',
  SumV A B C D E F -> SumV A B C D E' F' -> EqV E F E' F'.
Proof.
intros A B C D E F E' F' HSum1 HSum2.
destruct (vector_construction C D B) as [D' HEqV].
apply eqv_trans with A D'; [apply eqv_sym, HSum1|apply HSum2]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma same_dir_refl : forall A B, Same_dir A B A B.
Proof.
intros A B.
destruct (eq_dec_points A B) as [|HAB]; [left; split; assumption|right].
exists B; split; [apply out_trivial; auto|apply eqv_refl].
Qed.

(* Unused in GeoCoq. *)
Lemma par_ts_same_dir : forall A B C D,
  parallelNonReflexive A B C D ->
  (exists M, betweenNonStrict A M D /\ betweenNonStrict B M C) ->
  Same_dir A B C D.
Proof.
intros A B C D HPars [M [HBet1 HBet2]].
right; destruct (vector_construction A B C) as [D' HEqV].
exists D'; split; [|assumption].
destruct (par_strict_distinct A B C D HPars) as [HAB _].
assert (HNCol := par_strict_not_col_1 A B C D HPars).
assert (HPlgs : parallelogramNdg A B D' C)
  by (apply ncol124_plg__plgs; [Col|];
      destruct HEqV as [|[HAB' _]]; [assumption|contradiction]).
destruct (plgs_two_sides A B D' C HPlgs) as [_ HTS].
assert (HTS' : oppositeSides B C A D).
  {
  repeat split; [Col|intro; apply HPars; exists B; split; Col|].
  exists M; split; [Col|assumption].
  }
apply col_one_side_out with B; [|apply invert_one_side, l9_8_1 with A; Side].
apply par_id, par_trans with A B; [Par|apply eqv_par; assumption].
Qed.

Lemma same_dir_out : forall A B C,
  Same_dir A B A C -> onRay A B C \/ A = B /\ A = C.
Proof.
intros A B C [[HAB HAC]|[D' [HOut HEqV]]]; [right; split; assumption|left].
assert (HBD' : B = D') by (apply (vector_uniqueness A), HEqV).
subst; apply l6_6, HOut.
Qed.

(* Unused in GeoCoq. *)
Lemma same_dir_out1 : forall A B C,
  Same_dir A B B C -> onRay A B C \/ A = B /\ A = C.
Proof.
intros A B C [[HAB HBC]|[D' [[HBC [HBD' HBet]] HEqV]]];
[right; subst; split; reflexivity|left].
apply eqv_mid in HEqV; assert (Hdup := HEqV); destruct Hdup as [HBet' _].
assert (HAB : A <> B) by (intro; treat_equalities; auto).
assert (HBet'' : betweenNonStrict A B C).
  {
  destruct HBet as [HBet|HBet];
  [apply between_inner_transitivity with D'
  |apply outer_transitivity_between with D']; auto.
  }
repeat split; [auto|intro; treat_equalities; auto|left; assumption].
Qed.

Lemma same_dir_null : forall A B C, Same_dir A A B C -> B = C.
Proof.
intros A B C [[_ HBC]|[D [[_ [HDB _]] HEqV]]]; [assumption|].
apply null_vector in HEqV; subst; exfalso; apply HDB; reflexivity.
Qed.

Lemma plg_plg_bet : forall A B C D B' C',
  parallelogram A B C D -> betweenNonStrict A B B' ->
  parallelogram A B' C' D ->
  betweenNonStrict D C C'.
Proof.
intros A B C D B' C' HPlg1 HBet HPlg2.
apply (eqv2_bet__bet A D B C B' C'); [apply eqv_permut; left..|]; assumption.
Qed.

Lemma plg_out_plg : forall A B C D B' C',
  parallelogram A B C D -> onRay A B B' -> onRay D C C' ->
  congruent A B' D C' ->
  parallelogram A B' C' D.
Proof.
intros A B C D B' C' HPlg HOut1 HOut2 HCong.
destruct (vector_construction A D B') as [C'' HEqV].
assert (HOut : onRay D C C'')
  by (apply (eqv2_out__out A D B C B' C''); [apply eqv_permut; left|..];
      assumption).
apply eqv_permut in HEqV.
destruct HEqV as [HPlg'|[HAB' _]];
[|exfalso; destruct HOut1 as [_ [HB'A _]]; auto].
assert (HC'C'' : C' = C'').
  {
  apply (l6_11_uniqueness D A B' C); [apply l6_6, HOut2|Cong|apply l6_6, HOut|].
  assert (HCong' := plg_cong_1 A B' C'' D HPlg'); Cong.
  }
subst; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma plgs_out_plgs : forall A B C D B' C',
  parallelogramNdg A B C D -> onRay A B B' -> onRay D C C' ->
  congruent A B' D C' ->
  parallelogramNdg A B' C' D.
Proof.
intros A B C D B' C' HPlgs HOut1 HOut2 HCong.
apply ncol124_plg__plgs; [|apply plg_out_plg with B C; [apply plgs__plg|..];
                           assumption].
assert (HNCol := parallelogram_strict_not_col_4 A B C D HPlgs).
assert (HCol := out_col A B B' HOut1).
destruct HOut1 as [HAB [HAB' _]].
intro; apply HNCol; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma plgs_plgs_bet : forall A B C D B' C',
  parallelogramNdg A B C D -> betweenNonStrict A B B' ->
  parallelogramNdg A B' C' D ->
  betweenNonStrict D C C'.
Proof.
intros A B C D B' C' HPlgs1 HBet HPlgs2.
apply plg_plg_bet with A B B'; [apply plgs__plg|assumption|apply plgs__plg];
assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_plgf_bet : forall A B C D B' C',
  parallelogramFlat A B C D -> betweenNonStrict A B B' ->
  parallelogramFlat A B' C' D ->
  betweenNonStrict D C C'.
Proof.
intros A B C D B' C' HPlgf1 HBet HPlgf2.
apply plg_plg_bet with A B B'; [apply plgf__plg|assumption|apply plgf__plg];
assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_out_plgf : forall A B C D B' C',
  parallelogramFlat A B C D -> onRay A B B' -> onRay D C C' ->
  congruent A B' D C' ->
  parallelogramFlat A B' C' D.
Proof.
intros A B C D B' C' HPlgf HOut1 HOut2 HCong.
split; [apply plg_out_plg with B C; [apply plgf__plg|..]; assumption|].
apply plgf_char in HPlgf; [destruct HPlgf as [HCol1 [HCol2 _]]|..].
assert (HCol3 := out_col A B B' HOut1).
assert (HCol4 := out_col D C C' HOut2).
destruct HOut1 as [HAB _]; destruct HOut2 as [HDC _].
ColR.
Qed.

Lemma same_dir_sym : forall A B C D, Same_dir A B C D -> Same_dir C D A B.
Proof.
intros A B C D [[HAB HCD]|[D' [HOut HEqV]]]; [left; split; assumption|right].
destruct (vector_construction C D A) as [B' HEqV'].
exists B'; split; [|assumption].
apply (eqv2_out__out C A D' B D B');
[apply eqv_permut, eqv_sym, HEqV|apply eqv_permut, HEqV'|apply l6_6, HOut].
Qed.

Lemma same_dir_ts_aux : forall A B C D D',
  EqV A B C D' -> C <> D' -> betweenNonStrict C D D' ->
  exists M, betweenNonStrict A M D /\ betweenNonStrict B M C.
Proof.
intros A B C D D' [HPlg|[_ HE]] HCD' HBet; [|contradiction].
destruct (plg_mid A B D' C HPlg) as [M0 [[HM1 _] [HM2 _]]].
destruct (inner_pasch A C D' M0 D) as [X [HX1 HX2]]; auto.
exists X; split; [Between|apply between_exchange2 with M0; auto].
Qed.

(* Unused in GeoCoq. *)
Lemma same_dir_ts : forall A B C D,
  Same_dir A B C D ->
  exists M, betweenNonStrict A M D /\ betweenNonStrict B M C.
Proof.
intros A B C D [[HAB HCD]|[D' [[HDC [HD'C HBet]] HEqV]]];
[subst B D; exists A; split; Between|].
destruct HBet as [HBet|HBet]; [apply same_dir_ts_aux with D'; auto|].
destruct (vector_construction C D A) as [B' HEqV'].
assert (HBet' : betweenNonStrict A B B')
  by (apply (eqv2_bet__bet C A D' B D B');
      [apply eqv_permut, eqv_sym, HEqV|apply eqv_permut, HEqV'|assumption]).
destruct (same_dir_ts_aux C D A B B') as [M [HM1 HM2]];
[assumption| |assumption|exists M; split; Between].
intro; subst B'; apply HDC; symmetry; apply (null_vector A), eqv_sym, HEqV'.
Qed.

Lemma same_dir_trans : forall A B C D E F,
  Same_dir A B C D -> Same_dir C D E F -> Same_dir A B E F.
Proof.
intros A B C D E F [[HAB HCD]|[D' [HOut1 HEqV1]]] HSD.
- subst; apply same_dir_null in HSD; subst; left; split; reflexivity.
- destruct HSD as [[HCD HEF]|[F' [HOut2 HEqV2]]].
  + exfalso; subst; destruct HOut1 as [HF _]; apply HF; reflexivity.
  + right; destruct (vector_construction C D' E) as [F'' HEqV3].
    exists F''; split; [|apply eqv_trans with C D'; assumption].
    apply l6_7 with F'; [assumption|].
    apply (eqv2_out__out C E D F' D' F'');
    [apply eqv_permut, HEqV2|apply eqv_permut, HEqV3|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma same_dir_comm : forall A B C D, Same_dir A B C D -> Same_dir B A D C.
Proof.
intros A B C D [[HAB HCD]|[D' [[HDC [HD'C HBet]] HEqV]]];
[subst; left; split; reflexivity|right].
destruct (midpoint_existence C D) as [M HM].
destruct (symmetric_point_construction D' M) as [C'' HC''].
exists C''; split.
- repeat split; [auto| |].
  + intro; subst; apply HD'C, (symmetric_point_uniqueness D M); Midpoint.
  + destruct HBet; [left|right]; apply (l7_15 C D D' D C C'' M) ||
    apply (l7_15 C D' D D C'' C M); Midpoint.
- apply eqv_trans with D' C; [apply eqv_comm, HEqV|].
  apply eqv_mid_char; exists M; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma bet_same_dir1 : forall A B C,
  A <> B -> B <> C -> betweenNonStrict A B C -> Same_dir A B A C.
Proof.
intros A B C HAB HBC HBet.
right; exists B; split; [|apply eqv_refl].
repeat split; [intro; treat_equalities; auto|auto|right; assumption].
Qed.

Lemma bet_same_dir2 : forall A B C,
  A <> B -> B <> C -> betweenNonStrict A B C -> Same_dir A B B C.
Proof.
intros A B C HAB HBC HBet.
destruct (symmetric_point_construction A B) as [C' HC'].
right; exists C'; split; [|apply mid_eqv, HC'].
assert (HBC' : B <> C') by (intro; treat_equalities; auto).
repeat split; [auto|auto|apply (l5_2 A); [auto|assumption|apply HC']].
Qed.

Lemma plg_opp_dir : forall A B C D, parallelogram A B C D -> Same_dir A B D C.
Proof.
intros A B C D HPlg.
destruct (eq_dec_points C D) as [|HCD].
- subst; left; split; [|reflexivity].
  apply (cong_identity A B D), (plg_cong_1 A B D D HPlg).
- right; exists C; split; [apply out_trivial; auto|left; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma same_dir_dec : forall A B C D, Same_dir A B C D \/ ~ Same_dir A B C D.
Proof.
intros A B C D.
destruct (vector_construction A B C) as [D' HEqV].
destruct (eq_dec_points A B) as [|HAB].
- subst; destruct (eq_dec_points C D) as [|HCD];
  [subst; left; left; split; reflexivity|right].
  intro HSD; apply HCD, (same_dir_null B C D HSD).
- destruct (out_dec C D D') as [HOut|HNOut];
  [left; right; exists D'; split; assumption|right].
  intros [[HAB' _]|[D'' [HOut HEqV']]]; [contradiction|].
  apply HNOut.
  assert (HD'D'' : D' = D'')
    by (apply (vector_construction_uniqueness A B C); assumption).
  subst; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma same_or_opp_dir : forall A B C D,
  parallel A B C D -> Same_dir A B C D \/ Opp_dir A B C D.
Proof.
intros A B C D HPar.
destruct (par_distinct A B C D HPar) as [HAB HCD].
destruct (vector_construction A B C) as [D' HEqV].
assert (HCD' : C <> D')
  by (intro; subst D'; apply HAB, (null_vector C), eqv_sym, HEqV).
destruct (out_dec C D D') as [HOut|HNOut];
[left; right; exists D'; split; assumption|right].
assert (HBet : betweenNonStrict D C D').
  {
  apply not_out_bet; [|assumption].
  apply col_permutation_4, par_id, par_trans with A B; [Par|].
  apply eqv_par; assumption.
  }
destruct (vector_construction C D D') as [C1 HEqV1].
destruct (symmetric_point_construction C D) as [E HE].
assert (HEqV2 : EqV D E C D) by (apply eqv_sym, mid_eqv, HE).
right; exists C1; split; [|apply eqv_trans with C D';
                           [|apply eqv_permut]; assumption].
assert (HBet' : betweenNonStrict E D C1)
  by (apply (eqv2_bet__bet D E C D D' C1);
      [assumption|apply eqv_trans with C D; assumption|assumption]).
assert (HDC1 : D <> C1).
  {
  intro; subst C1; apply HAB.
  apply (null_vector D), eqv_sym, eqv_trans with C D';
  [|apply eqv_permut]; assumption.
  }
assert (HED : E <> D) by (intro; treat_equalities; auto).
repeat split; [auto|auto|apply (l5_2 E); [assumption|Between|assumption]].
Qed.

Lemma same_dir_id : forall A B, Same_dir A B B A -> A = B.
Proof.
intros A B [[HAB _]|[C [[HAB [HCB HBet]] HEqV]]]; [assumption|].
apply eqv_mid in HEqV; [destruct HEqV as [HBet' _]|..].
destruct HBet as [HBet|HBet].
- apply (between_equality A B C); Between.
- exfalso; apply HCB, (between_equality C B A); Between.
Qed.

(* Unused in GeoCoq. *)
Lemma opp_dir_id : forall A B, Opp_dir A B A B -> A = B.
Proof.
intros A B HOpp; apply same_dir_id, HOpp.
Qed.

Lemma same_dir_to_null : forall A B C D,
  Same_dir A B C D -> Same_dir A B D C -> A = B /\ C = D.
Proof.
intros A B C D HSD1 HSD2.
assert (HCD : C = D)
  by (symmetry; apply same_dir_id, (same_dir_trans D C A B);
      [apply same_dir_sym|]; assumption).
subst; split; [|reflexivity].
apply same_dir_sym, same_dir_null in HSD1; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma opp_dir_to_null : forall A B C D,
  Opp_dir A B C D -> Opp_dir A B D C -> A = B /\ C = D.
Proof.
intros A B C D HOpp1 HOpp2; apply same_dir_to_null; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma same_not_opp_dir : forall A B C D,
  A <> B -> Same_dir A B C D -> ~ Opp_dir A B C D.
Proof.
intros A B C D HAB HSD HOpp.
apply HAB, (same_dir_to_null A B C D HSD HOpp).
Qed.

(* Unused in GeoCoq. *)
Lemma opp_not_same_dir : forall A B C D,
  A <> B -> Opp_dir A B C D -> ~ Same_dir A B C D.
Proof.
intros A B C D HAB HOpp HSD.
apply HAB, (same_dir_to_null A B C D HSD HOpp).
Qed.

(* Unused in GeoCoq. *)
Lemma vector_same_dir_cong : forall A B C D,
  A <> B -> C <> D -> exists X Y, Same_dir A B X Y /\ congruent X Y C D.
Proof.
intros A B C D HAB HCD.
destruct (segment_construction_3 A B C D HAB HCD) as [P [HOut HCong]].
exists A, P; split; [|assumption].
right; exists B; split; [apply l6_6, HOut|apply eqv_refl].
Qed.

Lemma rect_cut__rect : forall A B C D E F,
  betweenNonStrict B C E -> B <> C -> rectangle D C E F -> rectangle A B E F ->
  D <> F /\ E <> F /\ A <> F /\ betweenNonStrict A D F /\ rectangle A B C D.
Proof.
intros A B C D E F HB1 HBC HR1 HR2.
destruct (rect_distincts D C E F HR1) as [HDC [HCE _]].
destruct (rect_distincts A B E F HR2) as [HAB [HBE _]].
assert (HDF : D <> F).
  {
  intro H; treat_equalities; do 2 apply rect_permut in HR1.
  apply degenerated_rect_eq in HR1; auto.
  }
assert (HEF : E <> F).
  {
  intro H; treat_equalities; apply rect_permut in HR1.
  apply degenerated_rect_eq in HR1; auto.
  }
assert (HAF : A <> F).
  {
  intro H; treat_equalities; do 2 apply rect_permut in HR2.
  apply degenerated_rect_eq in HR2; auto.
  }
assert (HB3 : betweenNonStrict A D F).
  {
  assert (HCol : collinear A D F).
    {
    cut (collinear F A D); Col.
    cut (parallel F A F D); [apply par_id|].
    apply par_trans with B E.
    - apply plg_par_1; auto.
      do 3 apply plg_permut; apply Rectangle_Parallelogram; auto.
    - apply par_col4__par with C E F D; Col.
      apply plg_par_1; auto.
      apply plg_permut; apply Rectangle_Parallelogram; auto.
    }
  apply col_two_sides_bet with C; [Col|].
  assert (HNC : ~ collinear D C E)
    by (apply per_not_col; [..|apply rect_per2 with F]; auto).
  apply l9_8_2 with B; [apply l9_2, l9_8_2 with E|].
  - split; [intro; apply HNC; ColR|].
    split; [intro; apply HNC; ColR|].
    exists C; split; [Col|Between].
  - apply l12_6, ncol123_plg__pars1234; [Col|].
    apply Rectangle_Parallelogram; auto.
  - apply l12_6, par_not_col_strict with B; [|Col|].
    + apply par_trans with E F.
      * apply plg_par_1; [..|apply Rectangle_Parallelogram]; auto.
      * cut (parallel A B E F); [Par|].
        apply plg_par_1; [..|apply Rectangle_Parallelogram]; auto.
    + intro HF; apply HBC; apply l6_21 with D C E C; Col.
  }
assert (HR5 : rectangle A B C D).
  {
  apply plg_per_rect2_neq; [|assumption|assumption|].
  - do 3 apply plg_permut.
    assert (HC : congruent B C A D).
      {
      apply l4_3 with E F; Between;
      apply plg_cong_2, plg_comm2, Rectangle_Parallelogram; auto.
      }
    apply plg_out_plg with E F; Cong.
    + apply plg_permut, Rectangle_Parallelogram; auto.
    + split; [|split]; Between.
    + split; [auto|split]; assert_diffs; Between.
  - cut (perpendicular A B B C); Perp.
    apply perp_col4 with A B B E; Col.
    cut (rightAngle A B E); [apply per_perp; assert_diffs; auto|].
    apply rect_per2 with F; auto.
  }
repeat (split; [assumption|]); assumption.
Qed.

Lemma rect_cut_exists : forall A B C D P,
  rectangle A B C D -> betweenNonStrict A P B -> A <> P -> P <> B ->
  exists Q, betweenNonStrict D Q C /\ rectangle A P Q D /\ rectangle P B C Q.
Proof.
intros A B C D P HR HB HAP HPB.
destruct (rect_distincts A B C D HR) as [HAB [HBC _]].
destruct (plg_existence P B C) as [Q HPlg]; [auto|].
assert (HR1 : rectangle P B C Q).
  {
  apply plg_per_rect2_neq; [auto|assert_diffs; auto|assert_diffs; auto|].
  apply per_col with A; [auto|apply l8_2, rect_per2 with D; auto|Col].
  }
assert (HAD : A <> D).
  {
  intro H; treat_equalities.
  apply rect_permut, rect_permut, degenerated_rect_eq in HR; auto.
  }
assert (HPQ : P <> Q).
  {
  intro H; treat_equalities.
  apply rect_permut, rect_permut, degenerated_rect_eq in HR1; auto.
  }
destruct (rect_cut__rect D A P Q B C) as [_ [_ [_ [HB1 HR2]]]];
  try solve [auto|intro; subst; auto|apply rect_permut; assumption
            |do 3 apply rect_permut; assumption].
exists Q; split; [assumption|split; [|assumption]].
Rect.
Qed.

Lemma rect_cut_exists' : forall A B C D P,
  rectangle A B C D -> betweenNonStrict A P B -> A <> P ->
  exists Q, collinear D C Q /\ rectangle A P Q D.
Proof.
intros A B C D P HR HB HAP.
destruct (rect_distincts A B C D HR) as [HAB [HBC _]].
destruct (eq_dec_points P B) as [|HPB];
[subst; exists C; split; [Col|assumption]|].
destruct (rect_cut_exists A B C D P) as [Q [HB' [HR' _]]]; [assumption..|].
exists Q; split; [Col|assumption].
Qed.

Lemma rect_mid2__rect : forall A B C D M N,
  rectangle A B C D -> midpoint M B C -> midpoint N A D ->
  rectangle A B M N.
Proof.
intros A B C D M N HR HM1 HM2.
destruct (rect_distincts A B C D HR) as [HAB [HBC _]].
assert (HC : congruent B C A D)
  by (apply rect_cong in HR; spliter; Cong).
assert (HAD : A <> D) by (intro; treat_equalities; auto).
apply plg_per_rect1_neq; [|assumption|assert_diffs; auto|].
- do 3 apply plg_permut.
  apply plg_out_plg with C D.
  + apply plg_permut, Rectangle_Parallelogram; auto.
  + repeat split; [intro; treat_equalities; auto..|right; Between].
  + repeat split; [intro; treat_equalities; auto..|right; Between].
  + apply cong_cong_half_1 with C D; assumption.
- cut (rightAngle D A B); [intro; apply l8_2, per_col with D; Col; Perp|].
  apply l8_2, rect_per1 with C; assumption.
Qed.

End Vectors.