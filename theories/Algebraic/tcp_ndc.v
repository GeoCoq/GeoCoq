Require Import GeoCoq.Algebraic.coplanarity.
Require Import GeoCoq.Main.Annexes.parallel_inter_dec.
Require Import GeoCoq.Main.Annexes.quadrilaterals_inter_dec.
Require Import GeoCoq.Main.Highschool.gravityCenter.

Section tcp_ndc.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma tcp_aligned_plane_exists : forall A B M,
  A <> B -> midpoint M A B ->
  exists P Q R MAR MBR,
    ~ collinear A B R /\ midpoint MAR A R /\ midpoint MBR B R /\
    ~ collinear P Q R /\ midpoint MAR MBR P /\ midpoint MBR MAR Q.
Proof.
intros A B M HAB HM.
destruct (not_col_exists A B) as [R HR]; [auto|].
destruct (midpoint_existence A R) as [MAR HMAR].
destruct (midpoint_existence B R) as [MBR HMBR].
destruct (symmetric_point_construction MBR MAR) as [P HP].
destruct (symmetric_point_construction MAR MBR) as [Q HQ].
exists P, Q, R, MAR, MBR; repeat (split; finish).
assert (HTS : oppositeSides P Q A R);[|destruct HTS as [_ [? _]]; Col].
assert (HD : MAR <> MBR) by (intro; treat_equalities; Col).
apply col_preserves_two_sides with MAR Q; [intro; treat_equalities|ColR|Col|];
[apply HD, between_equality with P; Between|].
apply bet__ts; [intro; treat_equalities; Col| |Between].
intro H; apply HR; ColR.
Qed.

Lemma tcp_aligned_inplane : forall A B M P Q R MAR MBR,
  midpoint M A B -> ~ collinear A B R -> ~ collinear P Q R ->
  midpoint MAR A R -> midpoint MBR B R ->
  midpoint MAR MBR P -> midpoint MBR MAR Q ->
  (exists X, (collinear P Q X /\ P <> Q /\ P <> X /\ Q <> X) /\
             (collinear R A X /\ R <> A /\ R <> X /\ A <> X)) /\
  (exists X, (collinear P Q X /\ P <> Q /\ P <> X /\ Q <> X) /\
             (collinear R B X /\ R <> B /\ R <> X /\ B <> X)) /\
  (exists X, (collinear P Q X /\ P <> Q /\ P <> X /\ Q <> X) /\
             (collinear R M X /\ R <> M /\ R <> X /\ M <> X)).
Proof.
intros A B M P Q R MAR MBR HM HABR HPQR HMAR HMBR HP HQ.
assert (HD : MAR <> MBR) by (intro; treat_equalities; Col).
split; [exists MAR; repeat split; [ColR| | | |ColR|..];
        intro; treat_equalities; Col|].
split; [exists MBR; repeat split; [ColR| | | |ColR|..];
        intro; treat_equalities; Col|].
assert (HPQ : P <> Q) by (assert_diffs; auto).
assert (HParS : parallelNonReflexive A B MAR MBR)
  by (apply Ch13_1_projections.triangle_mid_par with R; Between).
assert (HPQA : ~ collinear P Q A)
  by (intro; destruct HParS as [_ HF]; apply HF; exists A; split; [Col|ColR]).
assert (HPQB : ~ collinear P Q B)
  by (intro; destruct HParS as [_ HF]; apply HF; exists B; split; [Col|ColR]).
assert (HX : oppositeSides P Q M R).
  {
  apply l9_8_2 with A; [repeat split|apply l9_17 with B; [|Between]];
  [intro; apply HABR; ColR..|exists MAR; split; [ColR|Between]|].
  exists R; split; split; Col; split; Col; [exists MAR|exists MBR];
  split; [ColR|Between|ColR|Between].
  }
destruct HX as [HPQM [_ [X [HC HMXR]]]].
assert (HTS : oppositeSides M R P Q).
  {
  apply bet_ts__ts with MBR;
  [|apply outer_transitivity_between2 with MAR; Between].
  apply l9_2, bet_ts__ts with MAR; [apply l9_2|Between].
  apply invert_two_sides, l9_31.

    {
    apply one_side_transitivity with B;
    [apply out_one_side_1 with A|apply out_one_side_1 with R];
    [|Col|apply bet_out; [intro; treat_equalities; Col|Between]|
     |Col|apply l6_6, bet_out; [intro; treat_equalities; Col|Between]];
    intro; apply HABR; ColR.
    }

    {
    apply one_side_transitivity with A;
    [apply out_one_side_1 with B|apply out_one_side_1 with R];
    [|Col|apply bet_out; [intro; treat_equalities; Col|Between]|
     |Col|apply l6_6, bet_out; [intro; treat_equalities; Col|Between]];
    intro; apply HABR; ColR.
    }
  }
destruct HTS as [HMPR [HMQR _]].
exists X; repeat split; [Col|intro; treat_equalities..|Col| | |];
[apply HPQ|apply HMPR|apply HMQR|intro; treat_equalities..]; Col.
Qed.

Lemma tcp_ncols_ndc : forall A B C X MAB MAC MBC,
  ~ collinear A B C -> congruent A X B X -> congruent A X C X ->
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  ~ collinear MAB MAC X \/ ~ collinear MAB MBC X \/ ~ collinear MAC MBC X.
Proof.
intros A B C X MAB MAC MBC HNC HC1 HC2 HMAB HMAC HMBC.
assert (HF : ~ collinear MAB MAC MBC).
  {
  assert (HF : parallelNonReflexive B C MAB MAC)
    by (apply Ch13_1_projections.triangle_mid_par with A;
        Between; Midpoint; ColR).
  intro H; destruct HF as [_ HF]; apply HF; exists MBC; split; Col.
  }
elim (col_dec MAB MAC X); [intro HNC1|left; auto].
elim (col_dec MAB MBC X); [intro HNC2|right; left; auto].
elim (col_dec MAC MBC X); [intro HNC3|right; right; auto].
assert (HX1 : X = MAB)
  by (assert_diffs; apply l6_21 with MAB MAC MBC MAB; Col).
assert (HX2 : X = MAC)
  by (assert_diffs; apply l6_21 with MAC MAB MBC MAC; Col).
exfalso; apply HF; treat_equalities; Col.
Qed.

Lemma tcp_ncol_midpoints : forall A B C MAB MAC MBC,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  ~ collinear A B C ->
  ~ collinear MAB MAC MBC.
Proof.
intros A B C MAB MAC MBC HMAB HMAC HMBC HNC.
cut (parallelNonReflexive A B MAC MBC);
[intros [_ H]; intro; apply H; exists MAB; Col|].
apply Ch13_1_projections.triangle_mid_par with C; Col.
Qed.

Lemma tcp_pars : forall A B C MAB MAC MBC,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  ~ collinear A B C ->
  parallelNonReflexive MAB MAC MBC B.
Proof.
intros A B C MAB MAC MBC HMAB HMAC HMBC HNC.
eapply par_strict_col2_par_strict; [|apply par_strict_symmetry|..];
[|apply Ch13_1_projections.triangle_mid_par with A; eCol; Midpoint|..];
finish; intro; treat_equalities; Col.
Qed.

(** The midpoint M of A B, and the midpoint MM of A M, are points of the
    open segment A B. *)

Lemma tcp_mid_bet : forall A B C M,
  ~ collinear A B C -> midpoint M A B ->
  betweenNonStrict A M B /\ A <> M /\ M <> B.
Proof.
intros A B C M HNC HM.
split; [apply HM|split; intro; treat_equalities; Col].
Qed.

Lemma tcp_mid_half : forall A B C M MM,
  ~ collinear A B C -> midpoint M A B -> midpoint MM A M ->
  betweenNonStrict A MM B /\ A <> MM /\ MM <> B.
Proof.
intros A B C M MM HNC HM HMM.
destruct (tcp_mid_bet A B C M HNC HM) as [HBet1 [HAM HMB]].
assert (HNC' : ~ collinear A M C) by (intro; apply HNC; ColR).
destruct (tcp_mid_bet A M C MM HNC' HMM) as [HBet2 [HAMM _]].
split; [apply between_exchange4 with M; assumption|split; [assumption|]].
intro; subst MM; apply HMB; symmetry.
apply between_equality_2 with A; Between.
Qed.

Local Notation "'Lines_meet' A1 A2 B1 B2" :=
  (exists Y, (collinear A1 A2 Y /\ A1 <> A2 /\ A1 <> Y /\ A2 <> Y) /\
             (collinear B1 B2 Y /\ B1 <> B2 /\ B1 <> Y /\ B2 <> Y))
  (at level 10, A1, A2, B1, B2 at level 0).

Local Ltac contra_ncol :=
  match goal with
  | H : ~ collinear _ _ _ |- _ => exfalso; apply H; solve [Col]
  end.

Lemma tcp_meet_swapl : forall A1 A2 B1 B2,
  Lines_meet A1 A2 B1 B2 -> Lines_meet A2 A1 B1 B2.
Proof.
intros A1 A2 B1 B2 [Y [HA HB]]; exists Y; spliter; repeat split; ColR.
Qed.

Lemma tcp_meet_swapr : forall A1 A2 B1 B2,
  Lines_meet A1 A2 B1 B2 -> Lines_meet A1 A2 B2 B1.
Proof.
intros A1 A2 B1 B2 [Y [HA HB]]; exists Y; spliter; repeat split; ColR.
Qed.

Lemma tcp_ncol_inplane_4 : forall A1 A2 B1 B2,
  Coplanar A1 A2 B1 B2 -> ~ parallelNonReflexive A1 A2 B1 B2 -> A1 <> A2 ->
  ~ collinear A1 B1 B2 -> ~ collinear A2 B1 B2 ->
  ~ collinear B1 A1 A2 -> ~ collinear B2 A1 A2 ->
  Lines_meet A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 HCop HNP HNE HNC1 HNC2 HNC3 HNC4.
destruct (cop_npars__inter_exists A1 A2 B1 B2) as [Y []]; auto.
exists Y; repeat split; Col; intro; treat_equalities; Col.
Qed.

Lemma tcp_ts2__meet : forall A1 A2 B1 B2,
  oppositeSides A1 A2 B1 B2 -> oppositeSides B1 B2 A1 A2 ->
  Lines_meet A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 HTS1 HTS2.
destruct (ts2__ex_bet2 A1 B1 A2 B2) as [Y [HBet1 HBet2]]; auto.
destruct HTS1 as [HNC1 [HNC2 _]]; destruct HTS2 as [HNC3 [HNC4 _]].
exists Y; repeat split; Col; intro; treat_equalities; contra_ncol.
Qed.

Lemma tcp_os2_npars__meet : forall A1 A2 B1 B2,
  sameSide A1 A2 B1 B2 -> sameSide B1 B2 A1 A2 ->
  ~ parallelNonReflexive A1 A2 B1 B2 ->
  Lines_meet A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 HOS1 HOS2 HNP.
assert (HNC1 := one_side_not_col123 _ _ _ _ HOS1).
assert (HNC2 := one_side_not_col124 _ _ _ _ HOS1).
assert (HNC3 := one_side_not_col123 _ _ _ _ HOS2).
assert (HNC4 := one_side_not_col124 _ _ _ _ HOS2).
apply tcp_ncol_inplane_4; Col; [apply os__coplanar; auto|].
intro H; treat_equalities; Col.
Qed.

(** The generic configuration: MBC is the midpoint of B C, SA the symmetric
    of A with respect to MBC, P a point of the ray A SA beyond SA, E a point
    of the segment A B and F a point of the segment A C, both distinct from
    A. The lines MAB MAC, MMAB MAC, MAB MMAC and MMAB MMAC used below are
    instances of E F. *)

Section tcp_generic.

Variables A B C MBC SA P E F : Tpoint.
Hypothesis HMBC : midpoint MBC B C.
Hypothesis HSA : midpoint MBC SA A.
Hypothesis HNC : ~ collinear A B C.
Hypothesis HBetP : betweenNonStrict A SA P.
Hypothesis HBetE : betweenNonStrict A E B.
Hypothesis HAE : A <> E.
Hypothesis HBetF : betweenNonStrict A F C.
Hypothesis HAF : A <> F.

Lemma tcp_ts_ef_a_mbc : E <> B -> F <> C -> oppositeSides E F A MBC.
Proof.
intros HEB HFC.
assert (HNEF : ~ collinear A E F) by (intro; apply HNC; ColR).
assert (HTS_B : oppositeSides E F A B)
  by (apply bet__ts; [apply HEB|intro; apply HNEF; ColR|Between]).
assert (HTS_C : oppositeSides E F A C)
  by (apply invert_two_sides, bet__ts; [apply HFC|intro; apply HNEF; ColR|
      Between]).
assert (HOS_BC : sameSide E F B C)
  by (apply (l9_8_1 E F B C A); [apply l9_2, HTS_B|apply l9_2, HTS_C]).
assert (HOS_BM : sameSide E F B MBC)
  by (apply (l9_17 B MBC C E F); [apply HOS_BC|Between]).
apply l9_2, (l9_8_2 E F B MBC A); [apply l9_2, HTS_B|apply HOS_BM].
Qed.

Lemma tcp_ts_mbc_a_ef : oppositeSides A MBC E F.
Proof.
assert (HNE : A <> MBC) by (intro; treat_equalities; Col).
apply l9_8_2 with B; [|apply out_one_side_1 with A];
[|intro; apply HNC; ColR|Col|assert_diffs; repeat split; Between].
apply l9_2, l9_8_2 with C; [|apply out_one_side_1 with A];
[|intro; apply HNC; ColR|Col|assert_diffs; repeat split; Between].
repeat split; [intro; apply HNC; ColR..|exists MBC; split; [Col|Between]].
Qed.

Lemma tcp_ts_ef_a_p : E <> B -> F <> C -> oppositeSides E F A P.
Proof.
intros HEB HFC; apply bet_ts__ts with MBC;
[apply tcp_ts_ef_a_mbc; assumption|apply between_exchange4 with SA; Between].
Qed.

Lemma tcp_ts_a_p_ef : oppositeSides A P E F.
Proof.
assert (HAP : A <> P) by (intro; treat_equalities; Col).
assert (HAS : A <> SA) by (intro; treat_equalities; Col).
apply col_two_sides with MBC; [ColR|assumption|apply tcp_ts_mbc_a_ef].
Qed.

Lemma tcp_os_ef_b_p : E <> B -> F <> C -> sameSide E F B P.
Proof.
intros HEB HFC.
assert (HTS_B : oppositeSides E F A B)
  by (apply bet__ts; [apply HEB|intro; apply HNC; ColR|Between]).
apply (l9_8_1 E F B P A); [apply l9_2, HTS_B|].
apply l9_2, tcp_ts_ef_a_p; assumption.
Qed.

Lemma tcp_os_b_p_ac : sameSide B P A C.
Proof.
assert (HMB : MBC <> B) by (intro; subst MBC; apply HNC; ColR).
assert (HMP : MBC <> P).
  {
  intro; subst P.
  assert (SA = MBC) by (apply between_equality with A; Between).
  treat_equalities; Col.
  }
assert (HBetM : betweenNonStrict A MBC P)
  by (apply between_exchange4 with SA; Between).
assert (HNColB : ~ collinear B P MBC) by (intro; apply HNC; ColR).
assert (HOutA : onRay P MBC A)
  by (apply bet_out; [assumption|apply between_symmetry, HBetM]).
assert (HOutC : onRay B MBC C)
  by (apply bet_out; [assumption|apply (proj1 HMBC)]).
apply (one_side_transitivity B P A MBC C).
- apply one_side_symmetry, (out_one_side_1 B P MBC A P); [|Col|]; assumption.
- apply (out_one_side_1 B P MBC C B); [|Col|]; assumption.
Qed.

Lemma tcp_os_b_p_ef : E <> B -> sameSide B P E F.
Proof.
intro HEB.
assert (HAP : A <> P) by (intro; treat_equalities; Col).
assert (HAS : A <> SA) by (intro; treat_equalities; Col).
assert (HMB : MBC <> B) by (intro; subst MBC; apply HNC; ColR).
assert (HCol : collinear A MBC P) by ColR.
assert (HNBE : ~ collinear B P E) by (intro; apply HNC; ColR).
apply (one_side_transitivity B P E A F).
- apply (out_one_side B P E A); [left; assumption|].
  apply bet_out; [assumption|apply between_symmetry, HBetE].
- apply (l9_17 A F C B P); [apply tcp_os_b_p_ac|Between].
Qed.

Lemma tcp_meet_ef_a : E <> B -> F <> C -> Lines_meet E F P A.
Proof.
intros HEB HFC; apply tcp_meet_swapr, tcp_ts2__meet;
[apply tcp_ts_ef_a_p; assumption|apply tcp_ts_a_p_ef].
Qed.

Lemma tcp_meet_ef_b : E <> B -> F <> C ->
  ~ parallelNonReflexive E F B P -> Lines_meet E F P B.
Proof.
intros HEB HFC HNP; apply tcp_meet_swapr, tcp_os2_npars__meet;
[apply tcp_os_ef_b_p; assumption|apply tcp_os_b_p_ef; assumption|assumption].
Qed.

End tcp_generic.

(** Closes the side conditions of the generic lemmas above. *)
Local Ltac tcp_close :=
  solve [assumption|Between|Midpoint|Col
        |apply par_strict_left_comm; assumption].

Lemma tcp_meet_ef_c : forall A B C MBC SA P E F,
  midpoint MBC B C -> midpoint MBC SA A -> ~ collinear A B C ->
  betweenNonStrict A SA P -> betweenNonStrict A E B -> A <> E ->
  betweenNonStrict A F C -> A <> F -> E <> B -> F <> C ->
  ~ parallelNonReflexive E F C P -> Lines_meet E F P C.
Proof.
intros A B C MBC SA P E F HMBC HSA HNC HBetP HBetE HAE HBetF HAF HEB HFC HNP.
apply tcp_meet_swapl, (tcp_meet_ef_b A C B MBC SA P F E); try tcp_close.
intro HP; apply HNP, par_strict_left_comm, HP.
Qed.

Lemma tcp_npars_mab_mac_b_p : forall A B C MAB MAC MBC SA P,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C -> betweenNonStrict A SA P ->
  ~ parallelNonReflexive MAB MAC B P.
Proof.
intros A B C MAB MAC MBC SA P HMAB HMAC HMBC HSA HNC HBP.
assert (HNE1 : A <> SA) by (intro; treat_equalities; Col).
assert (HNE2 : A <> P) by (intro; treat_equalities; Col).
assert (HPar : parallelNonReflexive MAB MAC MBC B)
  by (apply tcp_pars with A C; Between).
intro HPF; assert (HC : collinear B MBC P)
  by (destruct (parallel_uniqueness MAB MAC B MBC B P B); repeat solve
    [Par|Col|Between|assumption|Cong]).
cut (MBC = P); [intro; subst P|apply l6_21 with B C A P; ColR; ColR].
assert (SA = MBC) by (apply between_equality with A; Between).
treat_equalities; Col.
Qed.

Lemma tcp_npars_mab_mmac_b_p : forall A B C MAB MAC MBC SA P MMAC,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C -> betweenNonStrict A SA P ->
  midpoint MMAC A MAC ->
  ~ parallelNonReflexive MAB MMAC B P.
Proof.
intros A B C MAB MAC MBC SA P MMAC HMAB HMAC HMBC HSA HNC HBP HMMAC.
assert (HNC2 : ~ collinear MAB MAC MBC)
  by (apply tcp_ncol_midpoints with A B C; auto).
assert (HP : parallelNonReflexive B MAC MAB MMAC)
  by (apply Ch13_1_projections.triangle_mid_par with A; finish;
      intro; apply HNC2; ColR).
cut (~ parallel B MAC B P);
[intros HF ?; apply HF; apply par_trans with MAB MMAC; Par|].
clear HP; intros [[_ HF]|[HNE2 [HNE3 [_ HC]]]]; [apply HF; exists B; ColR|].
destruct (tcp_mid_bet A B C MAB HNC HMAB) as [HBetE [HAE HEB]].
destruct (tcp_mid_bet A C B MAC ltac:(Col) HMAC) as [HBetF [HAF HFC]].
assert (HOS : sameSide B P MAB MAC)
  by (apply (tcp_os_b_p_ef A B C MBC SA P MAB MAC); assumption).
apply (one_side_not_col124 _ _ _ _ HOS); Col.
Qed.

Lemma tcp_npars_mmab_mac_b_p : forall A B C MAB MAC MBC SA P MMAB,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C -> betweenNonStrict A SA P ->
  midpoint MMAB A MAB ->
  ~ parallelNonReflexive MMAB MAC B P.
Proof.
intros A B C MAB MAC MBC SA P MMAB HMAB HMAC HMBC HSA HNC HBP HMMAB HPar.
assert (HAS : A <> SA) by (intro; treat_equalities; Col).
assert (HAP : A <> P) by (intro; treat_equalities; Col).
assert (HAMAB : A <> MAB) by (intro; treat_equalities; Col).
assert (HMB : MBC <> B) by (intro; treat_equalities; Col).
assert (HMC : MBC <> C) by (intro; treat_equalities; Col).
assert (HColP : collinear A MBC P) by ColR.
assert (HNC1 : ~ collinear MAB C B) by (intro; apply HNC; ColR).
assert (HTS : oppositeSides MAB C A MBC).
  {
  apply l9_2, l9_8_2 with B.
  - apply bet__ts; [auto|assumption|Between].
  - apply out_one_side_1 with C; [assumption|Col|].
    apply l6_6, bet_out; [assumption|Between].
  }
destruct (midpoint_existence A P) as [M HM].
assert (HBetM : betweenNonStrict A MBC M)
  by (apply (bet_half_bet A SA P MBC M); [assumption|Midpoint|assumption]).
assert (HNC2 : ~ collinear B P A) by (intro; apply HNC; ColR).
assert (HPar1 : parallelNonReflexive MAB C MMAB MAC)
  by (apply Ch13_1_projections.triangle_mid_par with A;
      [intro; apply HNC; ColR|Midpoint|Midpoint]).
assert (HPar2 : parallelNonReflexive B P MAB M)
  by (apply Ch13_1_projections.triangle_mid_par with A;
      [Col|Midpoint|Midpoint]).
assert (HPar3 : parallel B P MAB C)
  by (apply par_trans with MMAB MAC; [apply par_symmetry|apply par_symmetry];
      left; assumption).
destruct (parallel_uniqueness B P MAB C MAB M MAB) as [_ HCol];
[assumption|Col|left; assumption|Col|].
apply (two_sides_not_col MAB C M A); [|Col].
apply l9_2, bet_ts__ts with MBC; assumption.
Qed.

Lemma tcp_ncol_ndc_ncol : forall A B C MAB MAC MBC SA MMAB MMAC X P,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C ->
  midpoint MMAB A MAB -> midpoint MMAC A MAC -> ~ collinear MAB MAC X ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  betweenNonStrict A SA P -> P <> X -> collinear MMAB MAC X ->
  ~ collinear MMAB MAC P -> ~ collinear MAC P X -> ~ collinear MAB MMAC X ->
  ~ collinear MAB P X.
Proof.
intros A B C MAB MAC MBC SA MMAB MMAC X P HMAB HMAC HMBC HSA HNC1 HMMAB HMMAC.
intros HNC2 HC1 HC2 HCop HBet1 HNE1 HCol1 HNC4 HNC5 HNC6 HCol2.
assert (HXMAB : X <> MAB) by (intro; subst; apply HNC6; Col).
assert (HXMAC : X <> MAC) by (intro; subst; apply HNC5; Col).
assert (HMMABMAC : MMAB <> MAC) by (intro; subst; apply HNC4; Col).
assert (HCong : congruent P A P B).
  {
  apply per_double_cong with MAB; [|Midpoint].
  apply l8_2, per_col with X; auto; [apply l8_2; exists B; split; Cong|Col].
  }
assert (HPer1 : rightAngle A C MAB).
  {
  assert (HPer : rightAngle MMAB MAC A)
    by (apply l8_2, per_col with X; auto;
        [apply l8_2; exists C; split; Cong|Col]).
  assert (HPerp : perpendicular MMAB MAC C A).
    {
    apply perp_col4 with MMAB MAC MAC A; Col; [intro; subst; Col|].
    apply per_perp; auto; intro; treat_equalities; Col.
    }
  apply perp_per_1, perp_sym, cop_par_perp__perp with MMAB MAC; [|auto|Cop].
  apply par_symmetry, triangle_mid_par with A; Midpoint.
  intro H; treat_equalities; apply HNC1; Col.
  }
assert (HCSA : C <> SA)
  by (intro; subst SA; apply HNC1;
      assert (A = B) by (apply symmetric_point_uniqueness with C MBC; Midpoint);
      subst; Col).
assert (HLt1 : lessThan C A A SA).
  {
  destruct (inner_pasch A C B MAB MBC) as [I [HI1 HI2]]; Between.
  assert (HCI : C <> I) by (intro; subst; apply HNC1; ColR).
  assert (HLeA : lessEqualAngles A C MAB A C SA).
    {
    apply inangle__lea; repeat split; [intro; subst; Col|auto|
                                       intro; subst; apply HNC1; Col|].
    exists I; split; [apply between_exchange4 with MBC; Between|right].
    apply bet_out; Between.
    }
  assert (HAC : A <> C) by (intro; subst; Col).
  apply l11_46; auto.
  elim (angle_partition A C SA); [intro HAcute; exfalso|auto].
  apply (lea__nlta A C MAB A C SA); auto.
  apply acute_per__lta; auto; intro; treat_equalities; apply HNC1; Col.
  }
destruct (segment_construction P SA SA B) as [D [HBet2 HCong2]].
apply (lt__nle P B P A); [|apply cong__le; Cong].
apply le1234_lt__lt with P D; [apply triangle_inequality with SA; Cong|].
apply bet2_lt_le__lt with SA SA; Between; Cong.
apply cong2_lt__lt with C A A SA; Cong.
apply cong_transitivity with SA B; Cong.
apply cong_right_commutativity, l7_13 with MBC; Midpoint.
Qed.

(** tcp_good E F P X: E F P X is in the position needed to apply
    tcp_ncol_inplane_4 to the two lines E F and P X. The condition
    ~ collinear E F X is stated separately in the lemmas below because it
    only holds for some choices of the line E F. *)

Local Notation tcp_good E F P X :=
  (~ collinear E P X /\ ~ collinear F P X /\
   ~ parallelNonReflexive E F P X).

Lemma tcp_ncol_ndc_choice_col : forall A B C MAB MAC MBC SA MMAB MMAC X P,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C ->
  midpoint MMAB A MAB -> midpoint MMAC A MAC -> ~ collinear MAB MAC X ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  betweenNonStrict A SA P -> P <> X -> collinear MMAB MAC X ->
  tcp_good MAB MAC P X \/
  tcp_good MAB MMAC P X /\ ~ collinear MAB MMAC X.
Proof.
intros A B C MAB MAC MBC SA MMAB MMAC X P.
intros HMAB HMAC HMBC MSA HNC1 HMMAB HMMAC HNC2 HC1 HC2 HCop HBet1 HNE1 HCol1.
destruct (tcp_mid_bet A B C MAB HNC1 HMAB) as [HBetMAB [HAMAB HMABB]].
destruct (tcp_mid_bet A C B MAC ltac:(Col) HMAC) as [HBetMAC [HAMAC HMACC]].
destruct (tcp_mid_half A B C MAB MMAB HNC1 HMAB HMMAB)
  as [HBetMMAB [HAMMAB HMMABB]].
assert (HNC3 : ~ collinear MAB MAC MBC)
  by (apply tcp_ncol_midpoints with A B C; auto).
assert (HNE2 : A <> SA) by (intro; treat_equalities; Col).
assert (HNC4 : ~ collinear MMAB MAC P).
  {
  apply (two_sides_not_col MMAB MAC P A), l9_2.
  apply (tcp_ts_ef_a_p A B C MBC SA P MMAB MAC); assumption.
  }
assert (HNC5 : ~ collinear MAC P X).
  {
  intro HF; cut (MAC = X); [|apply l6_21 with MMAB MAC P X; Col].
  intro H; treat_equalities; Col.
  }
elim (col_dec MAB MMAC X); [intro HCol2|intro HNC6].

  {
  assert (HBet2 : betweenNonStrict A X MBC).
    {
    assert (HPlg : parallelogram MAC MBC MAB A).
      {
      apply (varignon' A C B A); [left|Midpoint|Midpoint|Midpoint|apply l7_3_2].
      intro; subst; Col.
      }
    destruct (plg_mid MAC MBC MAB A HPlg) as [M [HM2 HM1]].
    cut (betweenNonStrict A X M);
    [intro; apply between_exchange4 with M; Between|].
    assert (HCol4 : collinear A X M).
      {
      cut (collinear X M A);
      [|apply is_gravity_center_col with MAB MAC]; finish.
      split; [intro; apply HNC3; ColR|exists MMAC, MMAB].
      repeat split; finish.
      }
    cut (oppositeSides MMAB MAC A M); [intros [_ [_ [I []]]]; cut (X = I)|];
    [intro; subst; auto|apply l6_21 with MMAB MAC A M; Col; intro|];
    [apply HNC3; ColR|treat_equalities; Col|].
    apply l9_2, l9_8_2 with MAB;
    [split; [|split]; [intro; apply HNC3; ColR..|exists MMAB; finish]|].
    apply invert_one_side, out_one_side; [left; intro; apply HNC3; ColR|].
    repeat split; finish; intro; treat_equalities; Col.
    }
  left; split; [|split]; [intro; apply HNC3; ColR..|].
  intros [_ HF]; apply HF; clear HF.
  cut (oppositeSides MAB MAC A P);
  [intros [_ [_ [I []]]]; exists I; split; ColR|].
  apply (tcp_ts_ef_a_p A B C MBC SA P MAB MAC); assumption.
  }

  {
  assert (HNC7 : ~ collinear MAB P X)
    by (apply tcp_ncol_ndc_ncol with A B C MAC MBC SA MMAB MMAC; auto).
  assert (HPE : ~ parallelNonReflexive MAB MAC P X \/
                ~ parallelNonReflexive MAB MMAC P X).
    {
    elim (par_dec MAB MAC P X); [|intro HF; left; intro; apply HF; Par].
    elim (par_dec MAB MMAC P X); [|intros HF; right; intro; apply HF; Par].
    intros HP1 HP2; exfalso; cut (collinear MAB MAC MMAC);
    [intro; apply HNC3; ColR|].
    destruct (parallel_uniqueness P X MAB MAC MAB MMAC MAB); finish.
    }
  elim (col_dec MMAC P X); [intro HCol2; left|tauto].
  split; [|split]; Col; intros [_ HF]; apply HF; clear HF.
  assert (HNE3 : MMAC <> P) by (intro; treat_equalities; apply HNC3; ColR).
  cut (oppositeSides MAB MAC MMAC P);
  [intros [_ [_ [I []]]]; exists I; split; ColR|].
  apply l9_8_2 with A; [|apply invert_one_side, out_one_side];
  [|left; intro; apply HNC3; ColR|assert_diffs; repeat split; Between].
  apply bet_ts__ts with MBC;
  [apply (tcp_ts_ef_a_mbc A B C MBC SA P MAB MAC); assumption|].
  apply between_exchange4 with SA; Between.
  }
Qed.

(** If MAB P X and MMAB MAC P X were parallel, the line MAB P would be
    parallel to both MMAB MAC and MAB C, impossible since MMAB MAC and
    MAB C meet; hence P is on the median C MAB. *)

Lemma tcp_mid_par_ncol : forall A B C MAB MAC P X MMAB,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MMAB A MAB ->
  ~ collinear A B C -> collinear MAB P X ->
  parallelNonReflexive MMAB MAC P X -> collinear C MAB P.
Proof.
intros A B C MAB MAC P X MMAB HMAB HMAC HMMAB HNC HC HF.
destruct (parallel_uniqueness MMAB MAC MAB C P X MAB); finish;
apply par_symmetry, par_strict_par,
Ch13_1_projections.triangle_mid_par with A; finish.
intro; apply HNC; ColR.
Qed.

Lemma tcp_ndc_ncol_side : forall A B C M N MBC SA P,
  midpoint M A B -> midpoint N A C -> midpoint MBC B C -> midpoint MBC SA A ->
  ~ collinear A B C -> betweenNonStrict A SA P -> ~ collinear C M P.
Proof.
intros A B C M N MBC SA P HMID HMAC HMBC HSA HNC HBet.
assert (HNE2 : A <> MBC) by (intro; treat_equalities; Col).
assert (HNC3 : ~ collinear M N MBC)
  by (apply tcp_ncol_midpoints with A B C; auto).
intro HF; cut (oppositeSides M C A SA); [intros [? [? [I []]]]|];
[cut (I <> P); intro; [apply HNC3; ColR|treat_equalities; Col]|].
apply bet_ts__ts with MBC; [|Between].
apply l9_2, l9_8_2 with B; [|apply invert_one_side, out_one_side];
[|left; intro; apply HNC3; ColR|repeat split; finish; assert_diffs; auto].
split; [|split]; [intro; apply HNC3; ColR..|exists M; finish].
Qed.

Lemma tcp_ncol_ndc_choice_P : forall A B C MAB MAC MBC SA P MMAB MMAC X,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> ~ collinear A B C ->
  midpoint MMAB A MAB -> midpoint MMAC A MAC -> ~ collinear MAB MAC X ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  betweenNonStrict A SA P -> P <> X ->
  tcp_good MAB MAC P X \/
  tcp_good MMAB MAC P X /\ ~ collinear MMAB MAC X \/
  tcp_good MAB MMAC P X /\ ~ collinear MAB MMAC X.
Proof.
intros A B C MAB MAC MBC SA P MMAB MMAC X.
intros HMAB HMAC HMBC MSA HNC1 HMMAB HMMAC HNC2 HC1 HC2 HCop HBet HNE1.
assert (HNE2 : A <> MBC) by (intro; treat_equalities; Col).
assert (HNC3 : ~ collinear MAB MAC MBC)
  by (apply tcp_ncol_midpoints with A B C; auto).
assert (HNC4 : ~ collinear C MAB P)
  by (apply (tcp_ndc_ncol_side A B C MAB MAC MBC SA P); auto).
assert (HNC5 : ~ collinear B MAC P)
  by (apply (tcp_ndc_ncol_side A C B MAC MAB MBC SA P);
      [exact HMAC|exact HMAB|exact (l7_2 MBC B C HMBC)|exact MSA|
       apply (not_col_permutation_5 _ _ _ HNC1)|exact HBet]).
assert (HNC6 : ~ collinear MMAB MMAC P).
  {
  apply (two_sides_not_col MMAB MMAC P A), l9_2.
  destruct (tcp_mid_half A B C MAB MMAB HNC1 HMAB HMMAB)
    as [HBetE [HAE HEB]].
  destruct (tcp_mid_half A C B MAC MMAC ltac:(Col) HMAC HMMAC)
    as [HBetF [HAF HFC]].
  apply (tcp_ts_ef_a_p A B C MBC SA P MMAB MMAC); assumption.
  }
assert (HE : ~ collinear MMAB MAC X /\ ~ collinear MAB MMAC X \/
             collinear MMAB MAC X \/ collinear MAB MMAC X)
  by (elim (col_dec MMAB MAC X); elim (col_dec MAB MMAC X); auto).
destruct HE as [[HNC7 HNC8]|HE].
  {
  elim (col_dec MAB P X); [|elim (col_dec MAC P X)];
  [intro HC; right; left|intros HC _; right; right|];
  [repeat split; intro HF..|]; Col;
  try solve [destruct (col2__eq _ _ _ _ HC HF); [intro; apply HNC1; ColR|auto]];
  try solve [destruct (col2__eq _ _ _ _ HC HF); [intro; apply HNC2; ColR|auto]];
  [apply HNC4|apply HNC5|];
  [apply (tcp_mid_par_ncol A B C MAB MAC P X MMAB); auto|
   apply (tcp_mid_par_ncol A C B MAC MAB P X MMAC HMAC HMAB HMMAC
          (not_col_permutation_5 _ _ _ HNC1) HC
          (par_strict_left_comm _ _ _ _ HF))|];
  [intro; apply HNC2; ColR..|intros HNC9 HNC10].
  elim (par_dec MAB MAC P X); [intro HP; right|];
  [|intro HNP; left; repeat split; [..|intro; apply HNP]; Par].
  elim (col_dec MMAB P X); intro HC; [right|left]; repeat split; auto;
  intro HF; [destruct (col2__eq _ _ _ _ HC HF); Col|..];
  [cut (collinear MAB MAC MMAC)|cut (collinear MAB MAC MMAB)];
  try (intro; apply HNC3; ColR);
  [destruct (parallel_uniqueness P X MAB MAC MAB MMAC MAB); finish|
   destruct (parallel_uniqueness P X MAB MAC MAC MMAB MAC); finish].
  }

  {
  destruct HE;
  [assert (HEE := tcp_ncol_ndc_choice_col A B C MAB MAC MBC SA MMAB MMAC X P)|
   assert (HEE := tcp_ncol_ndc_choice_col A C B MAC MAB MBC SA MMAC MMAB X P)];
  destruct HEE as [|]; finish; [left|right; left];
  spliter; repeat split; finish.
  }
Qed.

Lemma tcp_ncol_ndc_choice : forall A B C MAB MAC MBC SA SSA MMAB MMAC X,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  midpoint MBC SA A -> midpoint SA MBC SSA -> ~ collinear A B C ->
  midpoint MMAB A MAB -> midpoint MMAC A MAC -> ~ collinear MAB MAC X ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  exists P, betweenNonStrict A SA P /\
  (tcp_good MAB MAC P X \/
   tcp_good MMAB MAC P X /\ ~ collinear MMAB MAC X \/
   tcp_good MAB MMAC P X /\ ~ collinear MAB MMAC X).
Proof.
intros A B C MAB MAC MBC SA SSA MMAB MMAC X.
intros HMAB HMAC HMBC MSA HSSA HNC1 HMMAB HMMAC HNC2 HC1 HC2 HCop.
assert (HBet : betweenNonStrict A SA SSA)
  by (apply outer_transitivity_between2 with MBC; finish; intro;
      treat_equalities; Col).
assert (HNEE : SA <> X \/ SSA <> X).
  {
  elim (eq_dec_points SA X); [elim (eq_dec_points SSA X); [|auto]|auto].
  intros H H0; treat_equalities; exfalso; Col.
  }
assert (HBet1 : betweenNonStrict A SA SA) by Between.
destruct HNEE as [HNE|HNE].
- exists SA; split; [apply HBet1|].
  apply (tcp_ncol_ndc_choice_P A B C MAB MAC MBC SA SA MMAB MMAC X); auto.
- exists SSA; split; [apply HBet|].
  apply (tcp_ncol_ndc_choice_P A B C MAB MAC MBC SA SSA MMAB MMAC X); auto.
Qed.

Lemma tcp_ef_witness : forall A B C E F P X,
  ~ collinear E F P -> ~ collinear E F X -> tcp_good E F P X ->
  Lines_meet E F P A -> Lines_meet E F P B -> Lines_meet E F P C ->
  Coplanar E F P X ->
  exists E1 F1 G, ~ collinear E1 F1 G /\
                  Lines_meet E1 F1 G A /\ Lines_meet E1 F1 G B /\
                  Lines_meet E1 F1 G C /\ Lines_meet E1 F1 G X.
Proof.
intros A B C E F P X HNC1 HNC2 [HNE1 [HNE2 HNP]] HM1 HM2 HM3 HCop.
assert (HEF : E <> F) by (destruct HM1 as [_ [[_ [H _]] _]]; exact H).
exists E, F, P; split; [exact HNC1|]; split; [exact HM1|]; split;
  [exact HM2|]; split; [exact HM3|].
apply (tcp_ncol_inplane_4 E F P X);
[exact HCop|exact HNP|exact HEF|exact HNE1|exact HNE2|Col|Col].
Qed.

Lemma tcp_ncol_inplane_aux : forall A B C MAB MAC MBC X,
  midpoint MAB A B -> midpoint MAC A C -> midpoint MBC B C ->
  ~ collinear A B C -> ~ collinear MAB MAC X ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  exists E F G, ~ collinear E F G /\
                Lines_meet E F G A /\ Lines_meet E F G B /\
                Lines_meet E F G C /\ Lines_meet E F G X.
Proof.
intros A B C MAB MAC MBC X HMAB HMAC HMBC HNC1 HNC2 HC1 HC2 HCop.
destruct (symmetric_point_construction A MBC) as [SA HSA].
destruct (symmetric_point_construction MBC SA) as [SSA HSSA].
destruct (midpoint_existence A MAB) as [MMAB HMMAB].
destruct (midpoint_existence A MAC) as [MMAC HMMAC].
destruct (tcp_ncol_ndc_choice A B C MAB MAC MBC SA SSA MMAB MMAC X)
  as [P [HBP HE]]; finish; clear dependent SSA.
assert (HNE : A <> SA) by (intro; treat_equalities; Col).
assert (HAM : A <> MBC) by (intro; treat_equalities; Col).
assert (HCopP : Coplanar A B C P)
  by (apply coplanar_perm_12, col_cop__cop with MBC; [CopR|assumption|ColR]).
assert (HSA' : midpoint MBC SA A) by Midpoint.
destruct (tcp_mid_bet A B C MAB HNC1 HMAB) as [HBetMAB [HAMAB HMABB]].
destruct (tcp_mid_bet A C B MAC ltac:(Col) HMAC) as [HBetMAC [HAMAC HMACC]].
destruct (tcp_mid_half A B C MAB MMAB HNC1 HMAB HMMAB)
  as [HBetMMAB [HAMMAB HMMABB]].
destruct (tcp_mid_half A C B MAC MMAC ltac:(Col) HMAC HMMAC)
  as [HBetMMAC [HAMMAC HMMACC]].
assert (HCopEF : forall E F, Coplanar A B C E -> Coplanar A B C F ->
                 Coplanar E F P X)
  by (intros; apply coplanar_pseudo_trans with A B C; assumption).
destruct HE as [HE|[HE|HE]]; spliter.
- apply (tcp_ef_witness A B C MAB MAC P X);
  [| |repeat split; assumption| | | |].
  + apply (one_side_not_col124 _ _ B), (tcp_os_ef_b_p A B C MBC SA P MAB MAC);
    assumption.
  + assumption.
  + apply (tcp_meet_ef_a A B C MBC SA P MAB MAC); assumption.
  + apply (tcp_meet_ef_b A B C MBC SA P MAB MAC); try assumption.
    apply (tcp_npars_mab_mac_b_p A B C MAB MAC MBC SA P); assumption.
  + apply (tcp_meet_ef_c A B C MBC SA P MAB MAC); try assumption.
    intro HP; apply (tcp_npars_mab_mac_b_p A C B MAC MAB MBC SA P); tcp_close.
  + apply HCopEF; CopR.
- apply (tcp_ef_witness A B C MMAB MAC P X);
  [| |repeat split; assumption| | | |].
  + apply (one_side_not_col124 _ _ B), (tcp_os_ef_b_p A B C MBC SA P MMAB MAC);
    assumption.
  + assumption.
  + apply (tcp_meet_ef_a A B C MBC SA P MMAB MAC); assumption.
  + apply (tcp_meet_ef_b A B C MBC SA P MMAB MAC); try assumption.
    apply (tcp_npars_mmab_mac_b_p A B C MAB MAC MBC SA P MMAB); assumption.
  + apply (tcp_meet_ef_c A B C MBC SA P MMAB MAC); try assumption.
    intro HP; apply (tcp_npars_mab_mmac_b_p A C B MAC MAB MBC SA P MMAB);
    tcp_close.
  + apply HCopEF; [apply coplanar_perm_1, col__coplanar; ColR|CopR].
- apply (tcp_ef_witness A B C MAB MMAC P X);
  [| |repeat split; assumption| | | |].
  + apply (one_side_not_col124 _ _ B), (tcp_os_ef_b_p A B C MBC SA P MAB MMAC);
    assumption.
  + assumption.
  + apply (tcp_meet_ef_a A B C MBC SA P MAB MMAC); assumption.
  + apply (tcp_meet_ef_b A B C MBC SA P MAB MMAC); try assumption.
    apply (tcp_npars_mab_mmac_b_p A B C MAB MAC MBC SA P MMAC); assumption.
  + apply (tcp_meet_ef_c A B C MBC SA P MAB MMAC); try assumption.
    intro HP; apply (tcp_npars_mmab_mac_b_p A C B MAC MAB MBC SA P MMAC);
    tcp_close.
  + apply HCopEF;
    [CopR|apply coplanar_perm_2, coplanar_perm_1, col__coplanar; ColR].
Qed.

Lemma tcp_ncol_inplane : forall A B C X,
  ~ collinear A B C ->
  congruent A X B X -> congruent A X C X -> Coplanar A B C X ->
  exists E F G, ~ collinear E F G /\
                (exists Y, (collinear E F Y /\ E <> F /\ E <> Y /\ F <> Y) /\
                           (collinear G A Y /\ G <> A /\ G <> Y /\ A <> Y)) /\
                (exists Y, (collinear E F Y /\ E <> F /\ E <> Y /\ F <> Y) /\
                           (collinear G B Y /\ G <> B /\ G <> Y /\ B <> Y)) /\
                (exists Y, (collinear E F Y /\ E <> F /\ E <> Y /\ F <> Y) /\
                           (collinear G C Y /\ G <> C /\ G <> Y /\ C <> Y)) /\
                (exists Y, (collinear E F Y /\ E <> F /\ E <> Y /\ F <> Y) /\
                           (collinear G X Y /\ G <> X /\ G <> Y /\ X <> Y)).
Proof.
intros A B C X HNC1 HC1 HC2 HCop.
destruct (midpoint_existence A B) as [MAB HMAB].
destruct (midpoint_existence A C) as [MAC HMAC].
destruct (midpoint_existence B C) as [MBC HMBC].
destruct (tcp_ncols_ndc A B C X MAB MAC MBC) as [HNC2|HNC2]; auto;
[apply tcp_ncol_inplane_aux with MAB MAC MBC; auto|].
destruct HNC2 as [HNC2|HNC2];
[destruct (tcp_ncol_inplane_aux B A C MAB MBC MAC X) as [E [F [G H]]]|
 destruct (tcp_ncol_inplane_aux C A B MAC MBC MAB X) as [E [F [G H]]]];
finish; [CongR| |CongR|]; exists E, F, G; spliter; repeat split; Col.
Qed.

End tcp_ndc.