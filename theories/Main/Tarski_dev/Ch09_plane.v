Require Export GeoCoq.Main.Annexes.orthogonality.
Require Export GeoCoq.Main.Annexes.coplanar.

Section T9.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l9_2 : forall A B P Q,
  oppositeSides A B P Q -> oppositeSides A B Q P.
Proof.
intros A B P Q [HP [HQ [T [HT HBet]]]].
split; [assumption|split; [assumption|exists T; split; [assumption|Between]]].
Qed.

Lemma l9_3 : forall P Q A C M R B,
  oppositeSides P Q A C ->
  collinear M P Q -> midpoint M A C -> collinear R P Q -> onRay R A B ->
  oppositeSides P Q B C.
Proof.
intros P Q A C M R B [HA [HC _]] HM HMid HR HOut.
assert (HPQ : P <> Q) by (intro; subst; apply HA; Col).
assert (HRB : R <> B) by (destruct HOut as [_ [HRB _]]; auto).
split; [intro HB; apply HA; ColR|].
split; [assumption|].
destruct (eq_dec_points R M) as [|HRM].
  {
  subst R; exists M; split; [assumption|].
  apply bet_out__bet with A; [apply midpoint_bet|]; assumption.
  }
assert (HCol : forall X, collinear R M X -> collinear X P Q) by (intros; ColR).
destruct HOut as [HAR [_ [HBet|HBet]]].
- destruct (symmetric_point_construction B M) as [B' HB'].
  destruct (symmetric_point_construction R M) as [R' HR'].
  assert (HMR' : M <> R') by (intro; treat_equalities; auto).
  assert (HBet' : betweenNonStrict R' C B')
    by (apply l7_15 with R A B M; assumption).
  destruct (inner_pasch B R' B' M C) as [X [HX1 HX2]];
    [apply midpoint_bet; assumption|Between|].
  exists X; split; [apply HCol|Between].
  assert (collinear R M R') by (apply midpoint_col in HR'; Col).
  assert (collinear M X R') by Col; ColR.
- destruct (inner_pasch C R A M B) as [X [HX1 HX2]];
    [apply between_symmetry, midpoint_bet|Between|].
  + assumption.
  + exists X; split; [apply HCol; Col|Between].
Qed.

Lemma l9_4_1 : forall P Q A C R S M,
  oppositeSides P Q A C ->
  collinear R P Q -> perpendicular P Q A R ->
  collinear S P Q -> perpendicular P Q C S ->
  midpoint M R S ->
  forall U C', midpoint M U C' -> (onRay R U A <-> onRay S C C').
Proof.
intros P Q A C R S M HTS HR HPA HS HPC HM U C' HM'.
assert (Haux : forall A C R S U C',
          lessEqual S C R A -> oppositeSides P Q A C ->
          collinear R P Q -> perpendicular P Q A R ->
          collinear S P Q -> perpendicular P Q C S ->
          midpoint M R S -> midpoint M U C' ->
          (onRay R U A <-> onRay S C C')).
  {
  clear A C R S U C' HTS HR HPA HS HPC HM HM'.
  intros A C R S U C' HLe HTS HR HPerpA HS HPerpC HM HM'.
  assert (HTS' := HTS); destruct HTS' as [HNCA [HNCC [T [HT1 HT2]]]].
  assert (HPQ : P <> Q) by (intro; subst; apply HNCA; Col).
  assert (HAR : A <> R) by (apply perp_distinct in HPerpA; spliter; auto).
  assert (HCS : C <> S) by (apply perp_distinct in HPerpC; spliter; auto).
  assert (HD : exists D, onRay R D A /\ midpoint M D C).
    {
    elim (eq_dec_points R S); intro HRS.
    - subst S; apply l7_3 in HM; subst M.
      assert (R = T).
        {
        apply l8_6 with A C; auto;
        [apply (l8_16_1 P Q A T R)|apply (l8_16_1 P Q C T R)]; Col.
        }
      subst T.
      destruct (symmetric_point_construction C R) as [D HD].
      exists D; split; [|Midpoint].
      assert (HDR : D <> R)
        by (intro; subst D; apply l7_2, is_midpoint_id in HD; auto).
      assert (HBet' : betweenNonStrict D R C)
        by (apply between_symmetry, midpoint_bet; auto).
      apply (l6_2 D A C R HDR HAR HCS HBet'); auto.
    - destruct HLe as [D [HBet HCong]].
      assert (HP1 : perpendicular C S S R)
        by (apply perp_sym, perp_left_comm, perp_col2 with P Q; Col).
      assert (HP2 : perpendicular A R S R)
        by (apply perp_right_comm, perp_sym, perp_col2 with P Q; Col).
      assert (HCol : collinear S R T) by ColR.
      destruct (l8_24 S R C A D T HP1 HP2 HCol) as [M' [HM1 HM2]]; Between.
      assert (M = M') by (apply l7_17 with R S; Midpoint).
      subst M'.
      exists D; split; [|Midpoint].
      apply bet_out; auto; intro; subst; apply HCS, cong_identity with R; Cong.
    }
  destruct HD as [D [HD1 HD2]].
  split; intro HOut.
    apply l6_6, midpoint_preserves_out with R U D M; auto.
    apply l6_7 with A; auto; apply l6_6; auto.
  apply l6_7 with D; auto.
  apply midpoint_preserves_out with S C' C M; Midpoint.
  apply l6_6; auto.
  }
destruct (le_cases S C R A) as [HLe|HLe]; [apply Haux; assumption|].
assert (HE := Haux C A S R C' U HLe (l9_2 P Q A C HTS) HS HPC HR HPA
                   (l7_2 _ _ _ HM) (l7_2 _ _ _ HM')).
split; intro; apply l6_6, HE, l6_6; assumption.
Qed.

Lemma l9_4_2 : forall P Q A C R S U V,
  oppositeSides P Q A C ->
  collinear R P Q -> perpendicular P Q A R ->
  collinear S P Q -> perpendicular P Q C S ->
  onRay R U A -> onRay S V C -> oppositeSides P Q U V.
Proof.
intros P Q A C R S U V HTS HR HPA HS HPC HU HV.
assert (HA := proj1 HTS).
assert (HPQ : P <> Q) by (intro; subst; apply HA; Col).
destruct (midpoint_existence R S) as [M HM].
destruct (symmetric_point_construction U M) as [U' HU'].
assert (HMPQ : collinear M P Q).
  {
  destruct (eq_dec_points R S) as [|HRS];
  [subst; apply l7_3 in HM; subst; assumption|].
  assert (collinear M R S) by (apply midpoint_col; assumption); ColR.
  }
assert (HNU : ~ collinear U P Q).
  {
  assert (HUR : U <> R) by (destruct HU; assumption).
  assert (collinear R U A) by (apply out_col; assumption).
  intro H0; apply HA; ColR.
  }
assert (HTS' : oppositeSides P Q U U').
  {
  split; [assumption|].
  split; [|exists M; split; [Col|apply midpoint_bet; assumption]].
  assert (HMU' : M <> U').
    {
    intro H; subst U'; apply HNU; apply l7_2, is_midpoint_id in HU';
    subst; assumption.
    }
  assert (collinear M U U') by (apply midpoint_col; assumption).
  intro H0; apply HNU; ColR.
  }
assert (HOut : onRay S C U').
  {
  apply (l9_4_1 P Q A C R S M HTS HR HPA HS HPC HM U U' HU');
  assumption.
  }
apply l9_2, (l9_3 P Q U' U M S V);
  [apply l9_2|assumption|apply l7_2|assumption|]; [assumption..|].
apply l6_7 with C; apply l6_6; assumption.
Qed.

Lemma l9_5 : forall P Q A C R B,
  oppositeSides P Q A C -> collinear R P Q -> onRay R A B ->
  oppositeSides P Q B C.
Proof.
intros P Q A C R B HTS HR HOut.
assert (HA := proj1 HTS); assert (HC := proj1 (proj2 HTS)).
assert (HPQ : P <> Q) by (intro; subst; apply HA; Col).
assert (HB : ~ collinear B P Q).
  {
  assert (HRB : B <> R) by (destruct HOut as [_ [HRB _]]; assumption).
  assert (collinear R A B) by (apply out_col; assumption).
  intro H0; apply HA; ColR.
  }
destruct (l8_18_existence P Q A) as [X [HX HPX]]; [Col|].
destruct (l8_18_existence P Q B) as [Y [HY HPY]]; [Col|].
destruct (l8_18_existence P Q C) as [Z [HZ HPZ]]; [Col|].
destruct (midpoint_existence X Z) as [M HM].
destruct (symmetric_point_construction A M) as [D HD].
assert (HXA : onRay X A A) by (apply out_trivial; intro; subst; apply HA; Col).
assert (HZD : onRay Z D C).
  {
  apply l6_6, (l9_4_1 P Q A C X Z M HTS) with A;
    [Col|assumption|Col|assumption..].
  }
assert (HAD : oppositeSides P Q A D).
  {
  apply (l9_4_2 P Q A C X Z);
  [assumption|Col|assumption|Col|assumption..].
  }
assert (HMPQ : collinear M P Q).
  {
  destruct (eq_dec_points X Z) as [|HXZ];
  [subst; apply l7_3 in HM; subst; Col|].
  assert (collinear M X Z) by (apply midpoint_col; assumption); ColR.
  }
assert (HBD : oppositeSides P Q B D) by (apply l9_3 with A M R; assumption).
apply l9_2, (l9_4_2 P Q D B Z Y);
[|Col| |Col|assumption|apply l6_6; assumption|].
- apply l9_2; assumption.
- assert (HDZ : D <> Z) by (destruct HZD; assumption).
  apply perp_right_comm, perp_col1 with C; [auto|Perp|Col].
- apply out_trivial; intro; subst; apply HB; Col.
Qed.

Lemma outer_pasch : forall A B C P Q,
  betweenNonStrict A C P -> betweenNonStrict B Q C ->
  exists X, betweenNonStrict A X B /\ betweenNonStrict P Q X.
Proof.
intros A B C P Q HB1 HB2.
destruct (col_dec P Q C) as [HCol|HNCol].
- destruct (bet_dec P Q C) as [HB3|HNB].
  + exists A; split; [Between|apply between_exchange4 with C; Between].
  + exists B; split; [Between|].
    apply bet_out__bet with C; [Between|apply l6_6, l6_4_2; split; assumption].
- destruct (eq_dec_points B Q) as [|HBQ].
  + subst Q; exists B; split; Between.
  + assert (HCP : C <> P) by (intro; subst; apply HNCol; Col).
    assert (HAP : A <> P) by (intro; treat_equalities; auto).
    assert (HBC : B <> C) by (intro; treat_equalities; auto).
    assert (HTS : oppositeSides P Q C B).
      {
      split; [Col|split; [|exists Q; split; [Col|Between]]].
      intro H; apply HNCol; assert (collinear B Q C) by Col; ColR.
      }
    assert (HTS' : oppositeSides P Q A B).
      {
      apply l9_5 with C P; [assumption|Col|].
      split; [assumption|split; [assumption|left; Between]].
      }
    destruct HTS' as [_ [HNB [X [HX HB3]]]].
    exists X; split; [assumption|].
    destruct (inner_pasch B P A X C) as [T [HT1 HT2]]; [Between..|].
    assert (HT : collinear P Q T).
      {
      destruct (eq_dec_points X P) as [|HXP].
      - subst X; apply between_identity in HT1; subst T; Col.
      - assert (collinear X T P) by Col; ColR.
      }
    assert (T = Q) by (apply l6_21 with P Q C B; Col); subst T; Between.
Qed.

Lemma l9_8_1 : forall P Q A B C,
  oppositeSides P Q A C -> oppositeSides P Q B C -> sameSide P Q A B.
Proof. intros P Q A B C HA HB; exists C; split; assumption. Qed.

Lemma not_two_sides_id : forall A P Q,
  ~ oppositeSides P Q A A.
Proof.
intros A P Q [HNC [_ [T [HC HB]]]].
apply between_identity in HB; subst T; exact (HNC HC).
Qed.

Lemma l9_8_2 : forall P Q A B C,
  oppositeSides P Q A C -> sameSide P Q A B -> oppositeSides P Q B C.
Proof.
intros P Q A B C HTS [D [[HA [HD [X [HX HAXD]]]] [HB [_ [Y [HY HBYD]]]]]].
assert (HPQ : P <> Q) by (intro; subst; apply HA; Col).
destruct (eq_dec_points X Y) as [|HXY].
- subst Y; apply l9_5 with A X; [assumption..|].
  split; [intro; subst; apply HA; Col|split; [intro; subst; apply HB; Col|]].
  apply l5_2 with D; [intro; subst; apply HD; Col|Between..].
- destruct (inner_pasch A B D X Y HAXD HBYD) as [Z [HXZB HYZA]].
  assert (HZY : Z <> Y)
    by (intro; subst Z; apply HB; assert (collinear X Y B) by Col; ColR).
  assert (HZX : Z <> X)
    by (intro; subst Z; apply HA; assert (collinear Y X A) by Col; ColR).
  apply l9_5 with Z X; [|assumption|apply bet_out; assumption].
  apply l9_5 with A Y;
  [assumption|assumption|apply l6_6, bet_out; assumption].
Qed.

Lemma l9_9 : forall P Q A B,
  oppositeSides P Q A B -> ~ sameSide P Q A B.
Proof.
intros P Q A B HTS HOS.
apply (l9_8_2 P Q A B B) in HTS; [|exact HOS].
exact (not_two_sides_id B P Q HTS).
Qed.

Lemma l9_9_bis : forall P Q A B,
  sameSide P Q A B -> ~ oppositeSides P Q A B.
Proof. intros P Q A B HOS HTS; exact (l9_9 P Q A B HTS HOS). Qed.

Lemma l9_10 : forall P Q A,
  ~ collinear A P Q -> exists C, oppositeSides P Q A C.
Proof.
intros P Q A HNC.
destruct (point_construction_different A P) as [C [HB HPC]].
exists C; split; [assumption|split; [|exists P; split; [Col|exact HB]]].
intro HC; apply HNC.
apply col_permutation_2, (col_transitivity_1 P C); [exact HPC|Col|].
apply col_permutation_4, bet_col, between_symmetry, HB.
Qed.

Lemma one_side_reflexivity : forall P Q A,
  ~ collinear A P Q -> sameSide P Q A A.
Proof.
intros P Q A HNC; destruct (l9_10 P Q A HNC) as [C HC].
exists C; split; assumption.
Qed.

Lemma one_side_symmetry : forall P Q A B,
  sameSide P Q A B -> sameSide P Q B A.
Proof. intros P Q A B [C []]; exists C; split; assumption. Qed.

Lemma one_side_transitivity : forall P Q A B C,
  sameSide P Q A B -> sameSide P Q B C -> sameSide P Q A C.
Proof.
intros P Q A B C [X []] [Y []]; apply (l9_8_1 P Q A C X); [assumption|].
apply l9_2, (l9_8_2 P Q Y).
- apply l9_2; assumption.
- apply (l9_8_1 P Q Y X B); apply l9_2; assumption.
Qed.

Lemma l9_17 : forall A B C P Q,
  sameSide P Q A C -> betweenNonStrict A B C -> sameSide P Q A B.
Proof.
intros A B C P Q HOS HB.
assert (HOS' := HOS); destruct HOS' as [D [HAD HCD]].
assert (HAD' := HAD); destruct HAD' as [HA [HD [X [HX HAXD]]]].
destruct HCD as [HC [_ [Y [HY HCYD]]]].
assert (HPQ : P <> Q) by (intro; subst; apply HA; Col).
destruct (l3_17 A X D C Y B HAXD HCYD HB) as [T [HBTD HXTY]]; exists D; split;
[assumption|split; [|split; [assumption|exists T; split; [|assumption]]]].
- intro HBPQ; apply (l9_9_bis P Q A C HOS).
  split; [assumption|split; [assumption|exists B; split; [Col|assumption]]].
- destruct (eq_dec_points X Y) as [|HXY].
  + subst Y; apply between_identity in HXTY; subst; assumption.
  + assert (collinear X Y T) by Col; ColR.
Qed.

Lemma l9_18 : forall X Y A B P,
  collinear X Y P -> collinear A B P ->
  (oppositeSides X Y A B <->
   (betweenNonStrict A P B /\ ~ collinear X Y A /\ ~ collinear X Y B)).
Proof.
intros X Y A B P HC1 HC2; split.
- intros [HNC1 [HNC2 [T [HC HB]]]].
  cut (P = T); [intro; subst T; split; Col|].
  apply (l6_21 X Y A B); Col.
  intro H; treat_equalities; exact (HNC1 HC).
- intros [HB [HNC1 HNC2]]; split; [|split; [|exists P]]; Col.
Qed.

Lemma l9_19 : forall X Y A B P,
  collinear X Y P -> collinear A B P ->
  (sameSide X Y A B <-> onRay P A B /\ ~ collinear X Y A).
Proof.
intros X Y A B P HP HABP.
assert (HAC : forall C, ~ collinear X Y A -> betweenNonStrict A P C -> C <> P ->
                          oppositeSides X Y A C).
  {
  intros C HA HB HCP.
  assert (HXY : X <> Y) by (intro; subst; apply HA; Col).
  apply (proj2 (l9_18 X Y A C P HP ltac:(Col))).
  split; [assumption|split; [assumption|intro; apply HA; ColR]].
  }
split.
- intro HOS.
  assert (HA : ~ collinear X Y A) by (destruct HOS as [D [[HA _] _]]; Col).
  assert (HXY : X <> Y) by (intro; subst; apply HA; Col).
  assert (HAP : A <> P) by (intro; subst; apply HA; Col).
  destruct (point_construction_different A P) as [C [HB HPC]].
  assert (HTS : oppositeSides X Y B C)
    by (apply l9_8_2 with A; [apply HAC|]; auto).
  assert (collinear A P C) by Col.
  destruct (proj1 (l9_18 X Y B C P HP ltac:(ColR)) HTS) as [HB' [HNB _]].
  split; [|assumption].
  assert (HBP : B <> P) by (intro; subst; apply HNB; Col).
  assert (HCP : C <> P) by auto.
  apply (proj1 (l6_2 A B C P HAP HBP HCP HB) HB').
- intros [HOut HA].
  assert (HXY : X <> Y) by (intro; subst; apply HA; Col).
  destruct HOut as [HAP [HBP HBet]].
  destruct (point_construction_different A P) as [C [HB HPC]].
  assert (HBPC : betweenNonStrict B P C).
    {
    assert (HCP : C <> P) by auto.
    apply (proj2 (l6_2 A B C P HAP HBP HCP HB)).
    split; [|split]; assumption.
    }
  assert (HTS := HAC C HA HB ltac:(auto)).
  apply l9_8_1 with C; [assumption|].
  apply (proj2 (l9_18 X Y B C P HP ltac:(Col))).
  split; [assumption|split; [|destruct HTS as [_ [HNC _]]; Col]].
  assert (collinear P A B) by (destruct HBet; Col); intro; apply HA; ColR.
Qed.

Lemma out_one_side_1 : forall A B C D X,
  ~ collinear A B C -> collinear A B X -> onRay X C D -> sameSide A B C D.
Proof.
intros A B C D X HNC HX HOut.
apply (proj2 (l9_19 A B C D X HX ltac:(apply out_col in HOut; Col))).
split; assumption.
Qed.

Lemma one_side_not_col123 : forall A B X Y,
  sameSide A B X Y -> ~ collinear A B X.
Proof. intros A B X Y [C [[HX _] _]] HC; apply HX; Col. Qed.

Lemma out_one_side : forall A B X Y,
  (~ collinear A B X \/ ~ collinear A B Y) -> onRay A X Y -> sameSide A B X Y.
Proof.
intros A B X Y [HNC|HNC] HOut; [|apply one_side_symmetry];
apply out_one_side_1 with A;
[assumption|Col|assumption|assumption|Col|apply l6_6; assumption].
Qed.

Lemma invert_two_sides : forall A B P Q,
  oppositeSides A B P Q -> oppositeSides B A P Q.
Proof.
intros A B P Q [HNC1 [HNC2 [T []]]]; split; [|split; [|exists T]]; Col.
Qed.
Lemma invert_one_side : forall A B P Q, sameSide A B P Q -> sameSide B A P Q.
Proof.
intros A B P Q [T []]; exists T; split; apply invert_two_sides; assumption.
Qed.

Lemma col2__ts_or_os : forall A B C X P,
  ~ collinear A B C -> ~ collinear A B X ->
  collinear A B P -> collinear C X P ->
  oppositeSides A B C X \/ sameSide A B C X.
Proof.
intros A B C X P HC HX HP HCX.
destruct (or_bet_out C P X) as [HB|[HOut|HNC]];
[left|right|exfalso; apply HNC; Col].
- apply (proj2 (l9_18 A B C X P HP HCX)); split; [|split]; assumption.
- apply out_one_side_1 with P; assumption.
Qed.

Lemma one_or_two_sides_aux : forall A B C D X,
  ~ collinear C A B -> ~ collinear D A B ->
  collinear A C X -> collinear B D X ->
  oppositeSides A B C D \/ sameSide A B C D.
Proof.
intros A B C D X HC HD HCX HDX.
assert (HC' : ~ collinear A B C) by (intro; apply HC; Col).
assert (HD' : ~ collinear A B D) by (intro; apply HD; Col).
assert (HAB : A <> B) by (intro; subst; apply HC; Col).
assert (HX : ~ collinear A B X).
  {
  intro H; destruct (eq_dec_points X A); [subst; apply HD; Col|apply HC; ColR].
  }
destruct (col2__ts_or_os A B C X A HC' HX ltac:(Col) ltac:(Col)) as [H1|H1];
destruct (col2__ts_or_os A B D X B HD' HX ltac:(Col) ltac:(Col)) as [H2|H2].
- right; apply l9_8_1 with X; assumption.
- left; apply l9_2, l9_8_2 with X;
    [apply l9_2|apply one_side_symmetry]; assumption.
- left; apply l9_8_2 with X;
  [apply l9_2|apply one_side_symmetry]; assumption.
- right; apply one_side_transitivity with X;
  [|apply one_side_symmetry]; assumption.
Qed.

Lemma cop__one_or_two_sides : forall A B C D,
  Coplanar A B C D -> ~ collinear C A B -> ~ collinear D A B ->
  oppositeSides A B C D \/ sameSide A B C D.
Proof.
intros A B C D [X [[H1 H2]|[[H1 H2]|[H1 H2]]]] HC HD.
- apply col2__ts_or_os with X;
  [intro; apply HC; Col|intro; apply HD; Col|assumption..].
- apply one_or_two_sides_aux with X; assumption.
- destruct (one_or_two_sides_aux A B D C X HD HC H1 H2);
    [left; apply l9_2|right; apply one_side_symmetry]; assumption.
Qed.

Lemma l9_31 : forall A X Y Z,
  sameSide A X Y Z -> sameSide A Z Y X -> oppositeSides A Y X Z.
Proof.
intros A X Y Z HOS1 HOS2.
assert (HY : ~ collinear A X Y)
  by (apply one_side_not_col123 with Z; assumption).
assert (HZ : ~ collinear A X Z)
  by (apply one_side_not_col123 with Y, one_side_symmetry; assumption).
assert (HY' : ~ collinear A Z Y)
  by (apply one_side_not_col123 with X; assumption).
assert (HAX : A <> X) by (intro; subst; apply HY; Col).
assert (HAZ : A <> Z) by (intro; subst; apply HY'; Col).
destruct (point_construction_different Z A) as [Z' [HZAZ' HAZ']].
assert (collinear Z A Z') by Col.
assert (HTS1 : oppositeSides A X Z Z').
  {
  apply (proj2 (l9_18 A X Z Z' A ltac:(Col) ltac:(Col))).
  split; [assumption|split; [assumption|intro; apply HZ; ColR]].
  }
assert (HTS2 : oppositeSides A X Y Z').
  {
  apply l9_8_2 with Z;
  [|apply one_side_symmetry]; assumption.
  }
destruct HTS2 as [_ [HZ' [T [HT HYTZ']]]].
assert (HTZ' : T <> Z') by (intro; subst; apply HZ'; assumption).
assert (HTA : T <> A).
  {
  intro H0; subst T; apply HY'; assert (collinear Y A Z') by Col; ColR.
  }
assert (HOS3 : sameSide A Z T X).
  {
  apply one_side_transitivity with Y; [apply one_side_symmetry|assumption].
  apply out_one_side_1 with Z'; [assumption|Col|apply l6_6, bet_out; Between].
  }
destruct (proj1 (l9_19 A Z T X A ltac:(Col) ltac:(Col)) HOS3) as [HOut _].
assert (HYZ : ~ collinear A Y Z) by (intro; apply HY'; Col).
assert (HTS3 : oppositeSides A Y Z' Z).
  {
  apply l9_2, (proj2 (l9_18 A Y Z Z' A ltac:(Col) ltac:(Col))).
  split; [assumption|split; [assumption|intro; apply HYZ; ColR]].
  }
apply l9_8_2 with Z'; [assumption|].
apply one_side_transitivity with T.
- apply out_one_side_1 with Y;
  [destruct HTS3; Col|Col|apply l6_6, bet_out; [|Between]].
  intro H0; subst; apply HY; Col.
- apply out_one_side; [right; intro; apply HY; Col|assumption].
Qed.

Lemma os__coplanar : forall A B C D,
  sameSide A B C D -> Coplanar A B C D.
Proof.
intros A B C D HOS.
assert (HNCol : ~ collinear A B C) by (apply one_side_not_col123 with D, HOS).
destruct (segment_construction C B B C) as [C'[]].
assert (HT : oppositeSides A B D C').
  {
  apply l9_8_2 with C; [|assumption].
  split; [|split]; [Col| |exists B; split; Col].
  intro H1; apply HNCol; ColR.
  }
destruct HT as [HNCol1 [HNCol2 [T []]]].
assert (C' <> T) by (intro; treat_equalities; auto).
destruct (col_dec T B C) as [|HNCol3]; [exists B; left; split; ColR|].
destruct (bet_dec T B A) as [|HOut].
- apply coplanar_perm_18, ts__coplanar.
  apply l9_8_2 with T; [repeat split; Col; exists B; split; Col|].
  apply out_one_side_1 with C'; Col.
  apply bet_out; Between.
- apply coplanar_perm_19, ts__coplanar, l9_31;
  [|apply one_side_symmetry, invert_one_side, HOS].
  apply one_side_transitivity with T.
  + apply out_one_side_1 with C';
    [intro; apply HNCol3; ColR|Col|apply l6_6, bet_out; Between].
  + apply out_one_side; Col; apply not_bet_out; Col.
Qed.

Lemma coplanar_trans_1 : forall P Q R A B,
  ~ collinear P Q R ->
  Coplanar P Q R A -> Coplanar P Q R B ->
  Coplanar Q R A B.
Proof.
intros P Q R A B HNCol HCop1 HCop2.
destruct (col_dec Q R A); [exists A; left; split; Col|].
destruct (col_dec Q R B); [exists B; left; split; Col|].
destruct (col_dec Q A B); [exists Q; left; split; Col|].
assert (HDij : oppositeSides Q R A B \/ sameSide Q R A B).
  {
  assert (HA : oppositeSides Q R P A \/ sameSide Q R P A)
    by (apply cop__one_or_two_sides; Col; Cop).
  assert (HB : oppositeSides Q R P B \/ sameSide Q R P B)
    by (apply cop__one_or_two_sides; Col; Cop).
  destruct HA; destruct HB.
  - right; apply l9_8_1 with P; apply l9_2; assumption.
  - left; apply l9_2, l9_8_2 with P; assumption.
  - left; apply l9_8_2 with P; assumption.
  - right; apply one_side_transitivity with P;
    [apply one_side_symmetry|]; assumption.
  }
destruct HDij; [apply ts__coplanar|apply os__coplanar]; assumption.
Qed.

Lemma col_cop__cop : forall A B C D E,
  Coplanar A B C D -> C <> D -> collinear C D E ->
  Coplanar A B C E.
Proof.
intros A B C D E HCop HCD HCol.
destruct (col_dec D A C).
- assert (collinear A C E) by (apply l6_16_1 with D; Col); Cop.
- apply coplanar_perm_2, (coplanar_trans_1 D); Cop.
Qed.

Lemma col_cop2__cop : forall A B C U V P,
  U <> V ->
  Coplanar A B C U -> Coplanar A B C V -> collinear U V P ->
  Coplanar A B C P.
Proof.
intros A B C U V P HUV HU HV HCol.
destruct (col_dec A B C) as [HCol1|HNCol]; [apply col__coplanar, HCol1|].
generalize dependent C.
revert A B.
assert (Haux : forall A B C, ~ collinear A B C -> ~ collinear U A B ->
                             Coplanar A B C U -> Coplanar A B C V ->
                             Coplanar A B C P).
  {
  intros A B C HNCol HNCol' HU HV.
  apply (coplanar_trans_1 U); [Cop..|].
  apply coplanar_perm_12, col_cop__cop with V; auto.
  apply (coplanar_trans_1 C); Col; Cop.
  }
intros A B C HU HV HNCol.
destruct (col_dec U A B); [destruct (col_dec U A C)|].
- apply coplanar_perm_12, Haux; Col; Cop.
  intro H1; apply HNCol; destruct (eq_dec_points U A); ColR.
- apply coplanar_perm_2, Haux; Col; Cop.
- apply Haux; assumption.
Qed.

Lemma coplanar_pseudo_trans : forall A B C D P Q R,
  ~ collinear P Q R ->
  Coplanar P Q R A -> Coplanar P Q R B ->
  Coplanar P Q R C -> Coplanar P Q R D ->
  Coplanar A B C D.
Proof.
assert (Haux : forall P Q R A B C,
  ~ collinear P Q R ->
  Coplanar P Q R A -> Coplanar P Q R B -> Coplanar P Q R C ->
  Coplanar A B C R).
  {
  intros P Q R A B C HNC HCop1 HCop2 HCop3.
  assert_diffs.
  elim (col_dec R Q A); intro HQRA.
    apply coplanar_perm_18, col_cop__cop with Q; auto.
    apply coplanar_perm_17, (coplanar_trans_1 P); assumption.
  apply coplanar_perm_9, (coplanar_trans_1 Q);
  [Col|apply (coplanar_trans_1 P); assumption..].
  }
intros A B C D P Q R HNC HCop1 HCop2 HCop3 HCop4.
elim (col_dec P Q D); intro HPQD.
- apply col_cop2__cop with P Q;
  [assert_diffs|apply (Haux Q R)|apply (Haux P R)|]; Col; Cop.
- apply (Haux P Q); [assumption|apply (coplanar_trans_1 R); Col; Cop..].
Qed.

Lemma l9_30 : forall A B C D E F P X Y Z,
  ~ Coplanar A B C P -> ~ collinear D E F -> Coplanar D E F P ->
  Coplanar A B C X -> Coplanar A B C Y -> Coplanar A B C Z ->
  Coplanar D E F X -> Coplanar D E F Y -> Coplanar D E F Z ->
  collinear X Y Z.
Proof.
intros A B C D E F P X Y Z HNCop HNCol HP HX1 HY1 HZ1 HX2 HY2 HZ2.
destruct (col_dec X Y Z); [assumption|].
assert (~ collinear A B C) by (apply ncop__ncol with P, HNCop).
exfalso; apply HNCop; apply coplanar_pseudo_trans with X Y Z;
[assumption|apply coplanar_pseudo_trans with A B C; Cop..
|apply coplanar_pseudo_trans with D E F; assumption].
Qed.

Lemma l9_38 : forall A B C P Q,
  TSP A B C P Q -> TSP A B C Q P.
Proof.
intros A B C P Q [HP [HQ [T [HT HBet]]]].
split; [assumption|split; [assumption|exists T; split; [assumption|Between]]].
Qed.

Lemma l9_39 : forall A B C D P Q R,
  TSP A B C P R -> Coplanar A B C D -> onRay D P Q ->
  TSP A B C Q R.
Proof.
intros A B C D P Q R [HP [HR [T [HT HBet]]]] HCop HOut.
assert (HNCol : ~ collinear A B C) by (apply ncop__ncol with P, HP).
split; [intro; assert_diffs; apply HP, col_cop2__cop with D Q; Col|].
split; [assumption|].
destruct (eq_dec_points D T);
[subst T; exists D; split; [|apply (bet_out__bet P)]; assumption|].
assert (HTS : oppositeSides D T Q R).
  {
  assert (~ collinear P D T) by (intro; apply HP, col_cop2__cop with D T; Col).
  apply l9_8_2 with P; [|apply out_one_side; Col].
  repeat split; auto; [|exists T; split; Col].
  intro H1; apply HR, col_cop2__cop with D T; Col.
  }
destruct HTS as [HNCol1 [HNCol2 [T' []]]].
exists T'; split; [|assumption].
apply col_cop2__cop with D T; Col.
Qed.

Lemma l9_41_1 : forall A B C P Q R,
  TSP A B C P R -> TSP A B C Q R -> OSP A B C P Q.
Proof. intros A B C P Q R H1 H2; exists R; split; assumption. Qed.

Lemma col2_cop2__eq : forall A B C U V P Q, ~ Coplanar A B C U -> U <> V ->
  Coplanar A B C P -> Coplanar A B C Q -> collinear U V P -> collinear U V Q ->
  P = Q.
Proof.
intros A B C U V P Q HNCop; intros.
destruct (eq_dec_points P Q); [assumption|].
exfalso; apply HNCop, col_cop2__cop with P Q; ColR.
Qed.

Lemma l9_41_2 : forall A B C P Q R,
  TSP A B C P R -> OSP A B C P Q -> TSP A B C Q R.
Proof.
intros A B C P Q R HPR [S [[HP [_ [X []]]] [HQ [HS [Y []]]]]].
assert (P <> X /\ S <> X /\ Q <> Y /\ S <> Y)
  by (repeat split; intro; subst; auto); spliter.
destruct (col_dec P Q S) as [|HNCol].
  {
  assert (X = Y) by (assert_diffs; apply (col2_cop2__eq A B C Q S); ColR).
  subst Y; apply l9_39 with X P; trivial.
  apply l6_2 with S; auto.
  }
destruct (inner_pasch P Q S X Y) as [Z []]; trivial.
assert (X <> Z) by (intro; subst; apply HNCol; ColR).
apply l9_39 with X Z; [|assumption|apply bet_out; auto].
assert (Y <> Z) by (intro; subst; apply HNCol; ColR).
apply l9_39 with Y P; [assumption..|apply l6_6, bet_out; auto].
Qed.

Lemma ncop_distincts : forall A B C D,
  ~ Coplanar A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof. intros A B C D H; repeat split; intro; subst; apply H; Cop. Qed.

Lemma tsp_distincts : forall A B C P Q,
  TSP A B C P Q ->
  A <> B /\ A <> C /\ B <> C /\ A <> P /\ B <> P /\
  C <> P /\ A <> Q /\ B <> Q /\ C <> Q /\ P <> Q.
Proof.
intros A B C P Q [HP [HQ HT]].
assert (HP' := ncop_distincts A B C P HP).
assert (HQ' := ncop_distincts A B C Q HQ).
spliter; clean.
repeat split; auto.
destruct HT; spliter.
intro H2; apply HP; treat_equalities; assumption.
Qed.

Lemma osp_symmetry : forall A B C P Q,
  OSP A B C P Q -> OSP A B C Q P.
Proof. intros A B C P Q [R []]; exists R; split; assumption. Qed.

Lemma tsp__nosp : forall A B C P Q,
  TSP A B C P Q -> ~ OSP A B C P Q.
Proof.
intros A B C P Q HTS HOS.
absurd (TSP A B C P P).
- intro Habs; apply tsp_distincts in Habs; spliter; auto.
- apply l9_41_2 with Q; [apply l9_38 | apply osp_symmetry]; assumption.
Qed.

Lemma tsp_exists : forall A B C P,
  ~ Coplanar A B C P -> exists Q, TSP A B C P Q.
Proof.
intros A B C P HP.
destruct (segment_construction P A A P) as [Q []].
assert (HA : Coplanar A B C A) by Cop.
exists Q; repeat split; [assumption| |exists A; split; assumption].
assert (A <> P) by (intro; subst; apply HP, HA); assert_diffs.
intro H4; apply HP, col_cop2__cop with A Q; Col.
Qed.

Lemma osp_reflexivity : forall A B C P,
  ~ Coplanar A B C P -> OSP A B C P P.
Proof.
intros A B C P HP.
destruct (tsp_exists A B C P HP) as [Q].
exists Q; split; assumption.
Qed.

Lemma osp_transitivity : forall A B C P Q R,
  OSP A B C P Q -> OSP A B C Q R -> OSP A B C P R.
Proof.
intros A B C P Q R [S [HPS HQS]] HQR.
exists S; split; [|apply l9_41_2 with Q]; assumption.
Qed.

Lemma osp_bet__osp : forall A B C P Q R,
  OSP A B C P R -> betweenNonStrict P Q R -> OSP A B C P Q.
Proof.
intros A B C P Q R HOSP HBet.
assert (HOSP' := HOSP); destruct HOSP' as [S [HPS HRS]].
assert (HPS' := HPS); destruct HPS' as [HP [HS [X [HX HPXS]]]].
destruct HRS as [HR [_ [Y [HY HRYS]]]].
destruct (l3_17 P X S R Y Q HPXS HRYS HBet) as [T [HQTS HXTY]].
exists S; split; [assumption|].
split; [|split; [assumption|exists T; split; [|assumption]]].
- intro HQ; apply (tsp__nosp A B C P R); [|assumption].
  split; [assumption|split; [assumption|exists Q; split; assumption]].
- destruct (eq_dec_points X Y) as [|HXY].
  + subst Y; apply between_identity in HXTY; subst; assumption.
  + apply col_cop2__cop with X Y; Col.
Qed.

Lemma l9_18_3 : forall A B C X Y P,
  Coplanar A B C P -> collinear X Y P ->
  (TSP A B C X Y <->
   betweenNonStrict X P Y /\ ~ Coplanar A B C X /\ ~ Coplanar A B C Y).
Proof.
intros A B C X Y P HP HCol; split;
[|intros [HBet [HX HY]]; repeat split; trivial; exists P; split; assumption].
intros [HX [HY [T [HT HBet]]]].
repeat split; trivial.
replace P with T; trivial.
apply (col2_cop2__eq A B C X Y); Col.
intro H; treat_equalities; auto.
Qed.

Lemma cop_out__osp : forall A B C X Y P,
  ~ Coplanar A B C X -> Coplanar A B C P -> onRay P X Y -> OSP A B C X Y.
Proof.
intros A B C X Y P HX HP HOut.
assert (~ Coplanar A B C Y)
  by (assert_diffs; intro; apply HX, col_cop2__cop with P Y; Col).
destruct (segment_construction X P P X) as [X' []].
assert (~ Coplanar A B C X')
  by (assert_diffs; intro; apply HX, col_cop2__cop with P X'; Col).
exists X'; repeat split; trivial; exists P; split; trivial.
apply bet_out__bet with X; assumption.
Qed.

Lemma osp__ntsp : forall A B C P Q,
  OSP A B C P Q -> ~ TSP A B C P Q.
Proof. intros A B C P Q HOS HTS; apply (tsp__nosp A B C P Q); assumption. Qed.

Lemma l9_19_3 : forall A B C X Y P,
  Coplanar A B C P -> collinear X Y P ->
  OSP A B C X Y <-> onRay P X Y /\ ~ Coplanar A B C X.
Proof.
intros A B C X Y P HP HCol.
split; [intro HOS|intros []; apply cop_out__osp with P; assumption].
assert (HNCops : ~ Coplanar A B C X /\ ~ Coplanar A B C Y)
  by (destruct HOS as [Z [[] []]]; spliter; split; assumption).
destruct HNCops as [HNCop1 HNCop2].
split; [apply not_bet_out; [Col|]|assumption].
intro HBet; apply osp__ntsp in HOS; apply HOS.
repeat split; trivial; exists P; split; assumption.
Qed.

Lemma one_side_not_col124 : forall A B X Y,
  sameSide A B X Y -> ~ collinear A B Y.
Proof.
intros A B X Y HOS; apply (one_side_not_col123 A B Y X), one_side_symmetry, HOS.
Qed.

Lemma two_sides_not_col : forall A B X Y,
  oppositeSides A B X Y -> ~ collinear A B X.
Proof. intros A B X Y [HNC _] HC; apply HNC; Col. Qed.

Lemma cop_per2__col : forall A X Y Z,
  Coplanar A X Y Z -> A <> Z -> rightAngle X Z A -> rightAngle Y Z A ->
  collinear X Y Z.
Proof.
assert (HC : forall A B I X Y Z,
               congruent X A X B -> midpoint Z A B -> congruent Y A Y B ->
               X <> Y -> X <> Z -> Y <> Z -> A <> Z ->
               collinear A X I -> collinear Y Z I ->
               collinear X Y Z).
  {
  intros A B I X Y Z HC1 HM HC2 HXY HXZ HYZ HAZ HC3 HC4.
  destruct (eq_dec_points X I) as [|HXI]; [treat_equalities; Col|].
  assert (HC5 : congruent I A I B) by (apply (l4_17 Y Z I A B); Cong).
  destruct HC3 as [HB1|[HB1|HB1]].
  - assert (HL : lessEqual A X B I).
      {
      apply (l5_6 A X A I); Cong.
      apply l6_13_2; [|Between].
      repeat split; [intro; treat_equalities; Col..|left; Between].
      }
    destruct (le_bet B I A X HL) as [X' [HB2 HC6]].
    assert (HC7 : congruent A X' B X).
      {
      apply (five_segment I I X X' A B X' X);
      [|Cong| |Cong|Between|Between|auto].
      - apply (l4_3 I X A I X' B); Cong; Between.
      - apply (l4_3 I X' B I X A); Cong; Between.
      }
    assert (X = X'); [|treat_equalities].
      {
      apply (l4_18 A I); [intro; treat_equalities; easy|Col|..].
      - apply (cong_transitivity A X B X); Cong.
      - apply (l4_3 I X A I X' B); Cong; Between.
      }
    assert (A = B)
      by (apply (construction_uniqueness I X X A A B); Cong; Between).
    treat_equalities; easy.
  - destruct (segment_construction B I I X) as [X' [HB2 HC6]].
    assert (HC7 : congruent A X' B X)
      by (apply (five_segment X X' I I A B X' X); Cong; Between).
    assert (X = X'); [|treat_equalities].
      {
      apply (l4_18 A I); [intro; treat_equalities; easy|Col| |Cong].
      apply (cong_transitivity A X B X); Cong.
      }
    assert (A = B)
      by (apply (construction_uniqueness X I I A A B); Cong; Between).
    treat_equalities; easy.
  - destruct (segment_construction I B A X) as [X' [HB2 HC6]].
    assert (HC7 : congruent X B X' A).
      {
      apply (five_segment I I A B X X' B A); Cong.
      intro H; treat_equalities; Col.
      }
    assert (X = X'); [|treat_equalities].
      {
      apply (l4_18 A I); [intro; treat_equalities; easy|Col|..].
      - apply (cong_transitivity A X B X); Cong.
      - apply (l2_11 I A X I B X'); Cong.
      }
    assert (A = B) by (apply (between_cong_2 I X A B); Col).
    treat_equalities; easy.
  }
intros A X Y Z HCop HAZ HP1 HP2.
destruct HP1 as [B' [HM1 HC1]], HP2 as [B [HM2 HC2]]; treat_equalities.
destruct (eq_dec_points X Y) as [|HXY]; [treat_equalities; Col|].
destruct (eq_dec_points X Z) as [|HXZ]; [treat_equalities; Col|].
destruct (eq_dec_points Y Z) as [|HYZ]; [treat_equalities; Col|].
destruct HCop as [I [[HC3 HC4]|[[HC3 HC4]|[HC3 HC4]]]].
- apply (HC A B I); Col.
- cut (collinear Y X Z); [Col|apply (HC A B I); Col].
- destruct (eq_dec_points Z I) as [|HZI]; [treat_equalities; Col|].
  assert (HC5 : congruent I A I B) by (apply (l4_17 X Y); Col).
  destruct (l7_20 I A B); [ColR|easy| |ColR].
  treat_equalities; exfalso; auto.
Qed.

Lemma cop_perp2__col : forall X Y Z A B,
  Coplanar A B Y Z -> perpendicular X Y A B -> perpendicular X Z A B ->
  collinear X Y Z.
Proof.
intros X Y Z A B HCop HP1 HP2.
destruct (col_dec A B X) as [HC|HNC].
- destruct (eq_dec_points X A) as [|HXA].
  + subst A; destruct (perp_distinct X Y X B HP1) as [_ HXB].
    apply col_permutation_2, (cop_per2__col B); [Cop|auto|..];
    apply perp_in_per, perp_in_comm, perp_perp_in, perp_right_comm; assumption.
  + assert (HP3 : perpendicular A X X Y)
      by (apply (perp_col A B); [auto|Perp|Col]).
    assert (HP4 : perpendicular A X X Z)
      by (apply (perp_col A B); [auto|Perp|Col]).
    apply col_permutation_2, (cop_per2__col A); [|auto|..];
    [|apply perp_in_per, perp_in_comm, perp_perp_in, perp_sym; assumption..].
    assert_diffs; apply coplanar_perm_12, (col_cop__cop _ _ _ B); Cop.
- destruct (HP1) as [Y0 HY0]; destruct (HP2) as [Z0 HZ0].
  destruct (perp_in_col X Y A B Y0 HY0) as [HC1 HC2].
  destruct (perp_in_col X Z A B Z0 HZ0) as [HC3 HC4].
  assert (HXY0 : X <> Y0) by (intro; subst Y0; contradiction).
  assert (HXZ0 : X <> Z0) by (intro; subst Z0; contradiction).
  assert (Y0 = Z0); [|subst Z0].
    {
    apply (l8_18_uniqueness A B X); [assumption|assumption| |assumption|];
    apply perp_sym; [apply (perp_col X Y A B)|apply (perp_col X Z A B)];
    assumption.
    }
  apply (col_transitivity_1 X Y0); Col.
Qed.

Lemma osp_distincts : forall A B C P Q,
  OSP A B C P Q ->
  A <> B /\ A <> C /\ B <> C /\ A <> P /\ B <> P /\ C <> P /\
  A <> Q /\ B <> Q /\ C <> Q.
Proof.
intros A B C P Q [R [HPR HQR]].
apply tsp_distincts in HPR; apply tsp_distincts in HQR; spliter.
repeat split; assumption.
Qed.

Lemma sac__coplanar : forall A B C D,
  saccheri A B C D -> Coplanar A B C D.
Proof. intros A B C D [_ [_ [_ HOS]]]; apply os__coplanar in HOS; Cop. Qed.

End T9.

#[global]
Hint Resolve l9_2 invert_two_sides invert_one_side one_side_symmetry l9_9
             l9_9_bis l9_31 l9_38 osp_symmetry osp__ntsp tsp__nosp : side.

Ltac Side := auto 4 with side.

#[global]
Hint Resolve os__coplanar sac__coplanar : cop.

Ltac not_exist_hyp_perm_ncol4 A B C D := first
  [not_exist_hyp_perm_ncol A B C|not_exist_hyp_perm_ncol A B D|
   not_exist_hyp_perm_ncol A C D|not_exist_hyp_perm_ncol B C D].

Ltac assert_ncols :=
repeat
  match goal with
  | H : sameSide ?A ?B ?X ?Y      |- _ =>
      not_exist_hyp_perm_ncol A B X;
      assert (~ collinear A B X) by (apply(one_side_not_col123 A B X Y H))
  | H : sameSide ?A ?B ?X ?Y      |- _ =>
      not_exist_hyp_perm_ncol A B Y;
      assert (~ collinear A B Y) by (apply(one_side_not_col124 A B X Y H))
  | H : oppositeSides ?A ?B ?X ?Y |- _ =>
      not_exist_hyp_perm_ncol A B X;
      assert (~ collinear A B X) by (apply(two_sides_not_col A B X Y H))
  | H : oppositeSides ?A ?B ?X ?Y |- _ =>
      not_exist_hyp_perm_ncol A B Y;
      assert (~ collinear A B Y) by (apply(two_sides_not_col A B Y X); Side)
  | H : ~ Coplanar ?A ?B ?C ?D    |- _ =>
      let h := fresh in
      not_exist_hyp_perm_ncol4 A B C D;
      assert (h := ncop__ncols A B C D H);
      decompose [and] h;clear h; clean_reap_hyps
  end.

Ltac assert_diffs_new_ch09 :=
  match goal with
  | H : TSP ?A ?B ?C ?P ?Q |- _ =>
      let T := fresh in
      first [not_exist_hyp3 A B A C B C|not_exist_hyp3 A P B P C P
            |not_exist_hyp3 A Q B Q C Q|not_exist_hyp_comm P Q];
      assert (T := tsp_distincts A B C P Q H);
      decompose [and] T; clear T
  | H : OSP ?A ?B ?C ?P ?Q |- _ =>
      let T := fresh in
      first [not_exist_hyp3 A B A C B C|not_exist_hyp3 A P B P C P
            |not_exist_hyp3 A Q B Q C Q];
      assert (T := osp_distincts A B C P Q H);
      decompose [and] T; clear T
  end.

Ltac assert_diffs_step_ch09 :=
  first [assert_diffs_step_orth|assert_diffs_new_ch09].

Ltac assert_diffs :=
  try (assert_diffs_step_ch09; clean_reap_hyps;
       repeat (assert_diffs_step_ch09; clean_new_diffs)).

Ltac ColR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
   treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.