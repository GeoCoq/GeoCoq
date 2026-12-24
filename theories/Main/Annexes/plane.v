Require Export GeoCoq.Main.Tarski_dev.Ch09_plane.
Require Export GeoCoq.Main.Tactics.CoincR_for_cop.

(** Results about half-planes and planes that are not in chapter 9 of SST. *)

Section T9.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma col_preserves_two_sides : forall P Q A B X Y,
  A <> B -> collinear P Q A -> collinear P Q B -> oppositeSides P Q X Y ->
  oppositeSides A B X Y.
Proof.
intros P Q A B X Y HAB HA HB [HX [HY [T [HT HXTY]]]].
assert (HPQ : P <> Q) by (intro; subst; apply HX; Col).
split; [intro; apply HX; ColR|].
split; [intro; apply HY; ColR|exists T; split; [ColR|assumption]].
Qed.

Lemma col2_os__os : forall P Q A B X Y,
  A <> B -> collinear P Q A -> collinear P Q B -> sameSide P Q X Y ->
  sameSide A B X Y.
Proof.
intros P Q A B X Y HAB HA HB [D [H1 H2]].
exists D; split; apply col_preserves_two_sides with P Q; assumption.
Qed.

Lemma col_one_side : forall A B C P Q,
  collinear A B C -> A <> C -> sameSide A B P Q -> sameSide A C P Q.
Proof. intros A B C P Q HC HAC; apply col2_os__os; Col. Qed.

Lemma ts_distincts : forall A B P Q,
  oppositeSides A B P Q ->
  A <> B /\ A <> P /\ A <> Q /\ B <> P /\ B <> Q /\ P <> Q.
Proof.
intros A B P Q [HNC1 [HNC2 [T [HC HB]]]].
assert_diffs; repeat split; auto; intro; treat_equalities; auto.
Qed.

Lemma mid_preserves_col : forall A B C M A' B' C',
  collinear A B C ->
  midpoint M A A' -> midpoint M B B' -> midpoint M C C' ->
  collinear A' B' C'.
Proof.
intros A B C M A' B' C' [HB|[HB|HB]] HM1 HM2 HM3;
[left; apply (l7_15 A B C A' B' C' M)
|right; left; apply (l7_15 B C A B' C' A' M)
|right; right; apply (l7_15 C A B C' A' B' M)]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma per_mid_per : forall A B X Y M,
  rightAngle X A B ->
  midpoint M A B -> midpoint M X Y ->
  congruent A X B Y /\ rightAngle Y B A.
Proof.
intros A B X Y M HP HM1 HM2.
destruct (eq_dec_points A B) as [HAB|HAB]; [treat_equalities; finish|].
assert (HC : congruent A X B Y) by (apply (l7_13 M); apply l7_2; assumption).
split; [assumption|apply (l8_10 X A B); [assumption|]].
repeat split; [Cong|apply (l7_13 M); [apply l7_2|]; assumption|Cong].
Qed.

(* Unused in GeoCoq. *)
Lemma sym_preserve_diff : forall A B M A' B',
  A <> B -> midpoint M A A' -> midpoint M B B' -> A' <> B'.
Proof.
intros A B M A' B' HAB HM1 HM2 HE; subst B'.
apply HAB, (l7_9 A B M A'); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma per_col_eq : forall A B C,
  rightAngle A B C -> collinear A B C -> B <> C -> A = B.
Proof.
intros A B C HP HC HBC.
destruct (l8_9 A B C HP HC) as [|HCB]; [assumption|exfalso; apply HBC; auto].
Qed.

Lemma mid_two_sides : forall A B M X Y,
  midpoint M A B -> ~ collinear A B X -> midpoint M X Y ->
  oppositeSides A B X Y.
Proof.
intros A B M X Y HM1 HNC HM2.
repeat split; [Col| |exists M; split; [Col|Between]].
assert_diffs; assert (X <> Y) by (intro; treat_equalities; apply HNC; Col).
intro H5; apply HNC; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma out_out_two_sides : forall A B X Y U V I,
  A <> B -> oppositeSides A B X Y ->
  collinear I A B -> collinear I X Y -> onRay I X U -> onRay I Y V ->
  oppositeSides A B U V.
Proof.
intros A B X Y U V I HAB HTS HC1 HC2 HO1 HO2.
apply l9_2, (l9_5 A B Y U I V); [apply l9_2, (l9_5 A B X Y I U)|..];
assumption.
Qed.

Lemma os_distincts : forall A B X Y,
  sameSide A B X Y ->
  A <> B /\ A <> X /\ A <> Y /\ B <> X /\ B <> Y.
Proof.
intros A B X Y [Z [HTS1 HTS2]].
apply ts_distincts in HTS1; apply ts_distincts in HTS2; spliter.
repeat split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma one_side_chara : forall P Q A B,
  sameSide P Q A B -> (forall X, collinear X P Q -> ~ betweenNonStrict A X B).
Proof.
intros P Q A B HOS X HC HB; apply (l9_9_bis P Q A B HOS).
destruct HOS as [R [[HA _] [HB' _]]].
repeat split; [assumption|assumption|exists X; split; assumption].
Qed.

Lemma col_two_sides : forall A B C P Q,
  collinear A B C -> A <> C -> oppositeSides A B P Q ->
  oppositeSides A C P Q.
Proof.
intros A B C P Q HC HAC HTS; apply (col_preserves_two_sides A B); Col.
Qed.

Lemma out_out_one_side : forall A B X Y Z,
  sameSide A B X Y -> onRay A Y Z -> sameSide A B X Z.
Proof.
intros A B X Y Z HOS HO; apply (one_side_transitivity A B X Y Z); [assumption|].
apply out_one_side; [left; apply (one_side_not_col124 A B X), HOS|assumption].
Qed.

Lemma bet__ts : forall A B X Y,
  A <> Y -> ~ collinear A B X -> betweenNonStrict X A Y ->
  oppositeSides A B X Y.
Proof.
intros A B X Y HAY HNC HB.
repeat split; [Col| |exists A; split; [Col|assumption]].
intro H; apply HNC; ColR.
Qed.

Lemma bet_ts__ts : forall A B X Y Z,
  oppositeSides A B X Y -> betweenNonStrict X Y Z -> oppositeSides A B X Z.
Proof.
intros A B X Y Z [HNC1 [HNC2 [T [HC HB1]]]] HB2.
repeat split; [assumption| |exists T; split; [assumption|eBetween]].
intro H; assert (Z = T); [apply (l6_21 A B X Y); Col; intro|];
treat_equalities; auto.
Qed.

Lemma bet_ts__os : forall A B X Y Z,
  oppositeSides A B X Y -> betweenNonStrict X Y Z -> sameSide A B Y Z.
Proof.
intros A B X Y Z HTS HB; exists X; split; apply l9_2;
[assumption|apply (bet_ts__ts A B X Y Z); assumption].
Qed.

Lemma col123__nos : forall A B P Q,
  collinear P Q A -> ~ sameSide P Q A B.
Proof. intros A B P Q HC HOS; apply (one_side_not_col123 P Q A B HOS), HC. Qed.

Lemma col124__nos : forall A B P Q,
  collinear P Q B -> ~ sameSide P Q A B.
Proof. intros A B P Q HC HOS; apply (one_side_not_col124 P Q A B HOS), HC. Qed.

Lemma os_out_os : forall A B C D C' P,
  collinear A B P -> sameSide A B C D -> onRay P C C' -> sameSide A B C' D.
Proof.
intros A B C D C' P HC HOS HO.
apply (one_side_transitivity A B C' C D); [|assumption].
apply one_side_symmetry, (out_one_side_1 A B C C' P);
[apply (one_side_not_col123 A B C D HOS)|assumption|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma ts_ts_os : forall A B C D,
  oppositeSides A B C D -> oppositeSides C D A B -> sameSide A C B D.
Proof.
intros A B C D [HNC1 [HNC2 [T1 [HC1 HB1]]]] [HNC3 [HNC4 [T [HC2 HB2]]]].
assert (T1 = T); [|subst T1].
  {
  apply (l6_21 C D A B); Col; intro; subst; apply HNC1; Col.
  }
assert (HOS1 : sameSide A C T B).
  {
  apply out_one_side; [right; Col|].
  repeat split; [intro; subst T; contradiction|intro; subst; apply HNC1; Col
                |left; assumption].
  }
assert (HOS2 : sameSide C A T D).
  {
  apply out_one_side; [right; Col|].
  repeat split; [intro; subst T; contradiction|intro; subst; apply HNC3; Col
                |left; assumption].
  }
apply (one_side_transitivity A C B T D);
[apply one_side_symmetry, HOS1|apply invert_one_side, HOS2].
Qed.

Lemma col_one_side_out : forall A B X Y,
  collinear A X Y -> sameSide A B X Y -> onRay A X Y.
Proof.
intros A B X Y HC HOS; destruct (l9_19 A B X Y A) as [HE _]; [Col|Col|].
destruct (HE HOS) as [HO _]; exact HO.
Qed.

Lemma col_two_sides_bet : forall A B X Y,
  collinear A X Y -> oppositeSides A B X Y -> betweenNonStrict X A Y.
Proof.
intros A B X Y HC HTS; destruct (l9_18 A B X Y A) as [HE _]; [Col|Col|].
destruct (HE HTS) as [HB _]; exact HB.
Qed.

Lemma os_ts1324__os : forall A X Y Z,
  sameSide A X Y Z -> oppositeSides A Y X Z -> sameSide A Z X Y.
Proof.
intros A X Y Z HOS [HNC1 [HNC2 [P [HC HB]]]].
assert (HNC3 : ~ collinear A X Z) by (apply (one_side_not_col124 A X Y Z), HOS).
apply (one_side_transitivity A Z X P Y).
- apply invert_one_side, one_side_symmetry, out_one_side; [right; Col|].
  apply bet_out; [intro; subst P; contradiction|Between].
- apply out_one_side; [right; Col|].
  apply (col_one_side_out A X); [Col|].
  apply (one_side_transitivity A X P Z Y); [|apply one_side_symmetry, HOS].
  apply invert_one_side, out_one_side; [right; Col|].
  apply bet_out; [intro; subst P; contradiction|assumption].
Qed.

Lemma ts2__ex_bet2 : forall A B C D,
  oppositeSides A C B D -> oppositeSides B D A C ->
  exists X, betweenNonStrict A X C /\ betweenNonStrict B X D.
Proof.
intros A B C D [HNC1 [HNC2 [X [HC HB]]]] HTS.
exists X; split; [|assumption].
apply (col_two_sides_bet X B); [Col|].
apply (col_preserves_two_sides B D); [intro; subst; contradiction|Col|Col|].
assumption.
Qed.

Lemma out_two_sides_two_sides : forall A B X Y P PX,
  A <> PX -> collinear A B PX -> onRay PX X P -> oppositeSides A B P Y ->
  oppositeSides A B X Y.
Proof.
intros A B X Y P PX HAPX HC HO HTS.
apply (l9_5 A B P Y PX); [assumption|Col|apply l6_6, HO].
Qed.

(* Unused in GeoCoq. *)
Lemma l8_21_bis : forall A B C X Y,
  X <> Y -> ~ collinear C A B ->
  exists P : Tpoint, congruent A P X Y /\ perpendicular A B P A /\
                     oppositeSides A B C P.
Proof.
intros A B C X Y HXY HNC.
assert (HAB : A <> B) by (intro; subst; apply HNC; Col).
destruct (l8_21 A B C HAB) as [P [T [HP [HC HB]]]].
assert (HNC' : ~ collinear A B P) by (apply perp_not_col, HP).
assert (HTS : oppositeSides A B C P).
  {
  repeat split; [assumption|intro; apply HNC'; Col|exists T; split; Col].
  }
destruct (perp_distinct A B P A HP) as [_ HPA].
destruct (segment_construction_3 A P X Y) as [P' [HO HC']]; [auto|assumption|].
exists P'; split; [assumption|split].
- apply (perp_col2_bis A B P A P' A);
  [assumption|apply out_col in HO; Col|Col|apply (out_diff2 A P P' HO)].
- apply l9_2, (l9_8_2 A B P P' C); [apply l9_2, HTS|].
  apply out_one_side; [left|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ts__ncol : forall A B X Y,
  oppositeSides A B X Y -> ~ collinear A X Y \/ ~ collinear B X Y.
Proof.
intros A B X Y [HNC1 [HNC2 [T [HC HB]]]].
assert (HXY : X <> Y) by (intro; treat_equalities; contradiction).
destruct (eq_dec_points A T) as [|HAT]; [subst T; right|left];
intro; apply HNC1; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma bet_cop__cop : forall A B C D E,
  Coplanar A B C E -> betweenNonStrict C D E -> Coplanar A B C D.
Proof.
intros A B C D E HCop HB.
destruct (eq_dec_points C E) as [|HCE]; [treat_equalities; assumption|].
apply (col_cop__cop A B C E); Col.
Qed.

Lemma col2_cop__cop : forall A B C D E F,
  Coplanar A B C D -> C <> D -> collinear C D E -> collinear C D F ->
  Coplanar A B E F.
Proof.
intros A B C D E F HCop HCD HE HF.
destruct (eq_dec_points E C) as [|HEC];
[subst E; apply (col_cop__cop A B C D F); assumption|].
apply (col_cop__cop A B E C F);
[apply coplanar_perm_1, (col_cop__cop A B C D E)|auto|apply (l6_16_1 C D F E)];
Col.
Qed.

Lemma bet_cop2__cop : forall A B C U V W,
  Coplanar A B C U -> Coplanar A B C W -> betweenNonStrict U V W ->
  Coplanar A B C V.
Proof.
intros A B C U V W HU HW HB.
destruct (eq_dec_points U W) as [|HUW]; [treat_equalities; assumption|].
apply (col_cop2__cop A B C U W); Col.
Qed.

Lemma two_sides_dec : forall A B C D,
  oppositeSides A B C D \/ ~ oppositeSides A B C D.
Proof.
intros A B C D.
destruct (col_dec C A B) as [HC|HNC1]; [right; intros [HNC _]; contradiction|].
destruct (col_dec D A B) as [HD|HNC2];
[right; intros [_ [HNC _]]; contradiction|].
destruct (l8_18_existence A B C) as [C0 [HC1 HP1]]; [Col|].
destruct (l8_18_existence A B D) as [D0 [HC2 HP2]]; [Col|].
assert_diffs.
destruct (midpoint_existence C0 D0) as [M HM].
assert (HC3 : collinear M A B)
  by (destruct (eq_dec_points C0 D0); [treat_equalities; Col|ColR]).
destruct (l6_11_existence D0 C0 C D) as [D' [HO HC4]]; [auto|auto|].
destruct (bet_dec C M D') as [HB|HNB].
- left; apply l9_2, (l9_5 A B D' C D0 D); [|Col|assumption].
  repeat split; [intro; apply HNC2; ColR|assumption|exists M; split; Between].
- right; intro HTS; apply HNB.
  assert (HTS1 : oppositeSides A B D' C)
    by (apply (l9_5 A B D C D0 D'); [apply l9_2|Col|apply l6_6]; assumption).
  destruct (eq_dec_points C0 D0) as [|HC0D0].
  + treat_equalities.
    assert (HC5 : collinear M C D)
      by (apply (cop_perp2__col M C D A B); Perp; Cop).
    destruct (distinct A B M) as [HMA|HMB]; [assumption| |].
    * apply (col_two_sides_bet M A); [ColR|].
      apply invert_two_sides, (col_two_sides A B M); [Col|auto|].
      Side.
    * apply (col_two_sides_bet M B); [ColR|].
      apply invert_two_sides, (col_two_sides B A M); [Col|auto|].
      Side.
  + destruct HTS1 as [HNC' [_ [M' [HC6 HB']]]].
    destruct (l8_22 C0 D0 C D' M') as [_ [HM' _]];
    [assumption|auto|apply perp_per_1, (perp_col2 A B); assumption| |Cong
    |ColR|Between|].
    * apply (per_col C0 D0 D D'); [auto| |apply out_col in HO; Col].
      apply perp_per_1, (perp_col2 A B); [assumption|auto|assumption..].
    * replace M with M'; [Between|apply (l7_17 C0 D0); assumption].
Qed.

Lemma cop_nts__os : forall A B C D,
  Coplanar A B C D ->
  ~ collinear C A B -> ~ collinear D A B -> ~ oppositeSides A B C D ->
  sameSide A B C D.
Proof.
intros A B C D HCop HC HD HNTS.
destruct (cop__one_or_two_sides A B C D HCop HC HD); [contradiction|assumption].
Qed.

Lemma cop_nos__ts : forall A B C D,
  Coplanar A B C D ->
  ~ collinear C A B -> ~ collinear D A B -> ~ sameSide A B C D ->
  oppositeSides A B C D.
Proof.
intros A B C D HCop HC HD HNOS.
destruct (cop__one_or_two_sides A B C D HCop HC HD); [assumption|contradiction].
Qed.

Lemma one_side_dec : forall A B C D,
  sameSide A B C D \/ ~ sameSide A B C D.
Proof.
intros A B C D.
destruct (col_dec A B D) as [HC|HNC]; [right; apply (col124__nos C D A B HC)|].
destruct (l9_10 A B D) as [D' HTS]; [Col|].
destruct (two_sides_dec A B C D') as [HTS'|HNTS];
[left; apply (l9_8_1 A B C D D'); assumption|].
right; intro HOS; apply HNTS, (l9_8_2 A B D C D');
[assumption|apply one_side_symmetry, HOS].
Qed.

Lemma cop_dec : forall A B C D,
  Coplanar A B C D \/ ~ Coplanar A B C D.
Proof.
intros A B C D.
destruct (col_dec C A B) as [HC|HNC1]; [left; exists C; left; split; Col|].
destruct (col_dec D A B) as [HD|HNC2]; [left; exists D; left; split; Col|].
destruct (two_sides_dec A B C D) as [HTS|HNTS];
[left; apply ts__coplanar, HTS|].
destruct (one_side_dec A B C D) as [HOS|HNOS];
[left; apply os__coplanar, HOS|].
right; intro HCop; destruct (cop__one_or_two_sides A B C D); auto.
Qed.

Lemma ex_diff_cop : forall A B C D,
  exists E, Coplanar A B C E /\ D <> E.
Proof.
intros A B C D.
destruct (eq_dec_points A D) as [|HAD];
[destruct (eq_dec_points B D) as [|HBD]; subst|].
- destruct (another_point D) as [E HE]; exists E; split; Cop.
- exists B; split; Cop.
- exists A; split; Cop.
Qed.

Lemma ex_ncol_cop : forall A B C D E,
  D <> E -> exists F, Coplanar A B C F /\ ~ collinear D E F.
Proof.
intros A B C D E HDE.
destruct (col_dec A B C) as [HC|HNC].
  {
  destruct (not_col_exists D E HDE) as [F HF]; exists F; split; Cop.
  }
destruct (col_dec D E A) as [HA|HNA]; [destruct (col_dec D E B) as [HB|HNB]|].
- exists C; split; [Cop|intro; apply HNC; ColR].
- exists B; split; Cop.
- exists A; split; Cop.
Qed.

Lemma ex_ncol_cop2 : forall A B C D,
  exists E F, Coplanar A B C E /\ Coplanar A B C F /\ ~ collinear D E F.
Proof.
intros A B C D.
destruct (ex_diff_cop A B C D) as [E [HE HDE]].
destruct (ex_ncol_cop A B C D E HDE) as [F [HF HNC]].
exists E, F; repeat split; assumption.
Qed.

Lemma cong3_cop2__col : forall A B C P Q,
  Coplanar A B C P -> Coplanar A B C Q ->
  P <> Q -> congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  collinear A B C.
Proof.
intros A B C P Q HP HQ HPQ HA HB HC.
destruct (col_dec A B C) as [|HNC]; [assumption|].
destruct (midpoint_existence P Q) as [M HM].
assert (HP1 : rightAngle A M P) by (exists Q; split; Cong).
assert (HP2 : rightAngle B M P) by (exists Q; split; Cong).
assert (HP3 : rightAngle C M P) by (exists Q; split; Cong).
destruct (eq_dec_points A M) as [|HAM].
- treat_equalities; assert_diffs.
  apply col_permutation_2, (cop_per2__col P); Cop.
- assert (HC1 : collinear A B M).
    {
    apply (cop_per2__col P); [|assert_diffs; auto|assumption..].
    apply coplanar_perm_12, (col_cop__cop _ _ _ Q); Col.
    apply (coplanar_trans_1 C); Cop; Col.
    }
  assert (HC2 : collinear A C M).
    {
    apply (cop_per2__col P); [|assert_diffs; auto|assumption..].
    apply coplanar_perm_12, (col_cop__cop _ _ _ Q); Col.
    apply (coplanar_trans_1 B); Cop; Col.
    }
  apply (col_transitivity_1 A M); Col.
Qed.

Lemma cop3_tsp__tsp : forall A B C D E F P Q,
  ~ collinear D E F ->
  Coplanar A B C D -> Coplanar A B C E -> Coplanar A B C F ->
  TSP A B C P Q -> TSP D E F P Q.
Proof.
intros A B C D E F P Q HNC HD HE HF [HP [HQ [T [HT HB]]]].
assert (HNC' : ~ collinear A B C) by (apply (ncop__ncol A B C P), HP).
assert (HCop : Coplanar D E F A /\ Coplanar D E F B /\
               Coplanar D E F C /\ Coplanar D E F T)
  by (repeat split; apply (coplanar_pseudo_trans _ _ _ _ A B C); Cop).
destruct HCop as [HA [HB' [HC HT']]].
repeat split; [| |exists T; split; assumption];
intro; [apply HP|apply HQ]; apply (coplanar_pseudo_trans _ _ _ _ D E F); Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma cop3_osp__osp : forall A B C D E F P Q,
  ~ collinear D E F ->
  Coplanar A B C D -> Coplanar A B C E -> Coplanar A B C F ->
  OSP A B C P Q -> OSP D E F P Q.
Proof.
intros A B C D E F P Q HNC HD HE HF [R [HPR HQR]].
exists R; split; apply (cop3_tsp__tsp A B C); assumption.
Qed.

Lemma tsp__ncop1 : forall A B C P Q,
  TSP A B C P Q -> ~ Coplanar A B C P.
Proof. intros A B C P Q [HP _]; exact HP. Qed.

Lemma tsp__ncop2 : forall A B C P Q,
  TSP A B C P Q -> ~ Coplanar A B C Q.
Proof. intros A B C P Q [_ [HQ _]]; exact HQ. Qed.

Lemma osp__ncop1 : forall A B C P Q,
  OSP A B C P Q -> ~ Coplanar A B C P.
Proof. intros A B C P Q [R [HPR _]]; exact (tsp__ncop1 A B C P R HPR). Qed.

Lemma osp__ncop2 : forall A B C P Q,
  OSP A B C P Q -> ~ Coplanar A B C Q.
Proof. intros A B C P Q [R [_ HQR]]; exact (tsp__ncop1 A B C Q R HQR). Qed.

Lemma bet_cop__tsp : forall A B C X Y P,
  ~ Coplanar A B C X -> P <> Y -> Coplanar A B C P -> betweenNonStrict X P Y ->
  TSP A B C X Y.
Proof.
intros A B C X Y P HX HPY HP HB.
apply (l9_18_3 A B C X Y P); Col.
repeat split; [assumption..|].
intro H; apply HX, (col_cop2__cop A B C P Y); Col.
Qed.

Lemma cop2_ts__tsp : forall A B C D E X Y,
  ~ Coplanar A B C X ->
  Coplanar A B C D -> Coplanar A B C E -> oppositeSides D E X Y ->
  TSP A B C X Y.
Proof.
intros A B C D E X Y HX HD HE [HNC1 [HNC2 [T [HC HB]]]].
assert (HT : Coplanar A B C T)
  by (assert_diffs; apply (col_cop2__cop A B C D E); Col).
repeat split; [assumption| |exists T; split; assumption].
intro H; apply HX, (col_cop2__cop A B C T Y); Col.
intro H0; subst; apply HNC2; Col.
Qed.

Lemma cop2_os__osp : forall A B C D E X Y,
  ~ Coplanar A B C X ->
  Coplanar A B C D -> Coplanar A B C E -> sameSide D E X Y ->
  OSP A B C X Y.
Proof.
intros A B C D E X Y HX HD HE [Z [HXZ HYZ]].
assert (HTS : TSP A B C X Z) by (apply (cop2_ts__tsp A B C D E); assumption).
exists Z; split; [assumption|destruct HTS as [_ [HZ _]]].
apply l9_38, (cop2_ts__tsp A B C D E); [assumption..|apply l9_2, HYZ].
Qed.

(* Unused in GeoCoq. *)
Lemma cop3_tsp__ts : forall A B C D E X Y,
  D <> E ->
  Coplanar A B C D -> Coplanar A B C E -> Coplanar D E X Y ->
  TSP A B C X Y -> oppositeSides D E X Y.
Proof.
intros A B C D E X Y HDE HD HE HCop HTSP.
assert (HX : ~ Coplanar A B C X) by (apply (tsp__ncop1 A B C X Y), HTSP).
assert (HY : ~ Coplanar A B C Y) by (apply (tsp__ncop2 A B C X Y), HTSP).
apply cop_nos__ts; [assumption|..];
[intro; apply HX, (col_cop2__cop A B C D E); Col
|intro; apply HY, (col_cop2__cop A B C D E); Col|].
intro HOS; apply (tsp__nosp A B C X Y HTSP), (cop2_os__osp A B C D E);
assumption.
Qed.

Lemma cop3_osp__os : forall A B C D E X Y,
  D <> E ->
  Coplanar A B C D -> Coplanar A B C E -> Coplanar D E X Y ->
  OSP A B C X Y -> sameSide D E X Y.
Proof.
intros A B C D E X Y HDE HD HE HCop HOSP.
assert (HX : ~ Coplanar A B C X) by (apply (osp__ncop1 A B C X Y), HOSP).
assert (HY : ~ Coplanar A B C Y) by (apply (osp__ncop2 A B C X Y), HOSP).
apply cop_nts__os; [assumption|..];
[intro; apply HX, (col_cop2__cop A B C D E); Col
|intro; apply HY, (col_cop2__cop A B C D E); Col|].
intro HTS; apply (osp__ntsp A B C X Y HOSP), (cop2_ts__tsp A B C D E);
assumption.
Qed.

Lemma cop_tsp__ex_cop2 : forall A B C D E P,
  Coplanar A B C P -> TSP A B C D E ->
  exists Q, Coplanar A B C Q /\ Coplanar D E P Q /\ P <> Q.
Proof.
intros A B C D E P HCop HTSP.
destruct (col_dec D E P) as [HC|HNC].
- apply tsp_distincts in HTSP; spliter.
  destruct (eq_dec_points P A); [subst; exists B|exists A]; repeat split; Cop.
- destruct HTSP as [_ [_ [Q [HQ HB]]]].
  exists Q; repeat split; [assumption|Cop|intro; subst; apply HNC; Col].
Qed.

Lemma cop_osp__ex_cop2 : forall A B C D E P,
  Coplanar A B C P -> OSP A B C D E ->
  exists Q, Coplanar A B C Q /\ Coplanar D E P Q /\ P <> Q.
Proof.
intros A B C D E P HCop HOSP.
destruct (col_dec D E P) as [HC|HNC].
- apply osp_distincts in HOSP; spliter.
  destruct (eq_dec_points P A); [subst; exists B|exists A]; repeat split; Cop.
- destruct (segment_construction E P P E) as [E' [HB HC]].
  assert (HNC' : ~ collinear D E' P) by (intro; apply HNC; ColR).
  destruct (cop_tsp__ex_cop2 A B C D E' P) as [Q [HQ1 [HQ2 HPQ]]];
  [assumption| |].
  + apply (l9_41_2 A B C E D E'); [|apply osp_symmetry, HOSP].
    assert_diffs; destruct HOSP as [F [_ [HE _]]].
    apply (bet_cop__tsp A B C E E' P); Cop.
  + exists Q; repeat split; [assumption| |assumption].
    apply coplanar_perm_2, (coplanar_trans_1 E'); Col; Cop.
Qed.

End T9.

Ltac assert_cops_step_ch10 :=
 match goal with
      | H:perpendicular ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply perp__coplanar, H)
      | H:oppositeSides ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply ts__coplanar, H)
      | H:sameSide ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply os__coplanar, H)
      | H:reflectionStrict ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply reflectl__coplanar, H)
      | H:reflection ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply reflect__coplanar, H)
      | H:insideAngle ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply inangle__coplanar, H)
      | H:parallelNonReflexive ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply pars__coplanar, H)
      | H:parallel ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply par__coplanar, H)
      | H:parallelogram ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply plg__coplanar, H)
      | H:parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply plgs__coplanar, H)
      | H:parallelogramFlat ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply plgf__coplanar, H)
      | H:rhombus ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply rhombus__coplanar, H)
      | H:rectangle ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply rectangle__coplanar, H)
      | H:square ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply square__coplanar, H)
      | H:saccheri ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply sac__coplanar, H)
      | H:lambert ?X1 ?X2 ?X3 ?X4 |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4; assert (Coplanar X1 X2 X3 X4)
       by (apply lambert__coplanar, H)
 end.

(** Later files add cases by redefining assert_cops_step. *)
Ltac assert_cops_step := assert_cops_step_ch10.

Ltac assert_cops := repeat assert_cops_step.

Ltac Cop := auto; try (intros; solve [apply col__coplanar; Col
     |apply coplanar_perm_1, col__coplanar;
     Col|apply coplanar_perm_4, col__coplanar; Col
     |apply coplanar_perm_18, col__coplanar; Col
     |assert_cops; auto 2 with cop_perm]).

Ltac exist_hyp_perm_col A B C :=
  first [exist_hyp (collinear A B C)|exist_hyp (collinear A C B)
        |exist_hyp (collinear B A C)|exist_hyp (collinear B C A)
        |exist_hyp (collinear C A B)|exist_hyp (collinear C B A)].

Ltac copr_aux :=
 repeat match goal with
      | H: ~ collinear ?X1 ?X2 ?X3, X4 : Tpoint |- _ =>
     not_exist_hyp_perm_cop X1 X2 X3 X4;
     first[exist_hyp_perm_col X1 X2 X4; assert (Coplanar X1 X2 X4 X3)
       by (apply col__coplanar; Col)
          |exist_hyp_perm_col X2 X3 X4; assert (Coplanar X2 X3 X4 X1)
            by (apply col__coplanar; Col)
          |exist_hyp_perm_col X1 X3 X4; assert (Coplanar X1 X3 X4 X2)
            by (apply col__coplanar; Col)]
 end.

Ltac CopR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
 let cop := constr:(Coplanar) in
   treat_equalities; assert_cols; clean; assert_ncols; assert_cops;
   auto 2 with cop_perm;
   solve[apply col__coplanar; Col|apply coplanar_perm_1, col__coplanar; Col
        |apply coplanar_perm_4, col__coplanar;
        Col|apply coplanar_perm_18, col__coplanar; Col
        |copr_aux; Cop_refl tpoint col cop] || fail "Can not be deduced".
