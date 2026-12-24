Require Export GeoCoq.Main.Annexes.midpoint.

Section T8.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l8_2 : forall A B C,
  rightAngle A B C -> rightAngle C B A.
Proof.
intros A B C [C' [HM1 HC]].
destruct (symmetric_point_construction A B) as [A' HM2].
exists A'; split; [exact HM2|].
apply (cong_transitivity C A C' A); [Cong|].
apply (l7_13 B); [exact HM1|apply l7_2, HM2].
Qed.

Lemma l8_3 : forall A B C A',
  rightAngle A B C -> A <> B -> collinear B A A' -> rightAngle A' B C.
Proof.
intros A B C A' [C' [[HB HC1] HC2]] HAB HC.
exists C'; split; [split; assumption|apply (l4_17 A B); Col; Cong].
Qed.

Lemma l8_4 : forall A B C C',
  rightAngle A B C -> midpoint B C C' -> rightAngle A B C'.
Proof.
intros A B C C' [B' [HM1 HC]] HM2.
exists C; split; [apply l7_2, HM2|].
assert (B' = C') by (apply (symmetric_point_uniqueness C B); assumption).
subst B'; Cong.
Qed.

Lemma l8_5 : forall A B,
  rightAngle A B B.
Proof. intros A B; exists B; split; [apply l7_3_2|Cong]. Qed.

Lemma l8_6 : forall A B C A',
  rightAngle A B C -> rightAngle A' B C -> betweenNonStrict A C A' -> B = C.
Proof.
intros A B C A' [C' [HM1 HC1]] [C'' [HM2 HC2]] HB.
assert (C' = C'') by (apply (symmetric_point_uniqueness C B); assumption).
subst C''; assert (C = C') by (apply (l4_19 A A'); assumption).
subst C'; apply l7_3, HM1.
Qed.

Lemma l8_7 : forall A B C,
  rightAngle A B C -> rightAngle A C B -> B = C.
Proof.
intros A B C [C' [HM1 HC1]] HP1.
destruct (symmetric_point_construction A C) as [A' HM2].
destruct (eq_dec_points B C) as [|HBC]; [assumption|].
assert (HP2 : rightAngle C' C A).
  {
  apply (l8_3 B C A C'); [apply l8_2, HP1|assumption|].
  left; apply midpoint_bet, HM1.
  }
assert (HC2 : congruent A C' A' C').
  {
  destruct HP2 as [A'' [HM3 HC2]].
  assert (A' = A'') by (apply (symmetric_point_uniqueness A C); assumption).
  subst A''; Cong.
  }
apply (l8_6 A B C A'); [exists C'; split; assumption| |apply midpoint_bet, HM2].
exists C'; split; [assumption|].
destruct HM2 as [_ HC3]; apply (cong_transitivity A' C A C); [Cong|eCong].
Qed.

Lemma l8_8 : forall A B,
  rightAngle A B A -> A = B.
Proof. intros A B HP; apply (l8_7 A A B); [apply l8_2, l8_5|assumption]. Qed.

Lemma l8_9 : forall A B C,
  rightAngle A B C -> collinear A B C -> A = B \/ C = B.
Proof.
intros A B C HP HC.
destruct (eq_dec_points A B) as [|HAB]; [left; assumption|right].
apply l8_8, (l8_3 A); [assumption|assumption|Col].
Qed.

Lemma l8_10 : forall A B C A' B' C',
  rightAngle A B C -> congruentTriangles A B C A' B' C' -> rightAngle A' B' C'.
Proof.
intros A B C A' B' C' [D [HM1 HC1]] [HC2 [HC3 HC4]].
destruct (symmetric_point_construction C' B') as [D' HM2].
exists D'; split; [exact HM2|].
destruct (eq_dec_points C B) as [|HCB]; [treat_equalities; Cong|].
assert (HC5 : congruent D A D' A').
  {
  destruct HM1 as [HB1 HC5]; destruct HM2 as [HB2 HC6].
  apply (five_segment_with_def C B D A C' B' D' A'); [|auto].
  repeat split; Cong.
  apply (cong_transitivity B D C B); [Cong|].
  apply (cong_transitivity C B C' B'); Cong.
  }
apply (cong_transitivity A' C' A C); [Cong|].
apply (cong_transitivity A C A D); Cong.
Qed.

Lemma col_col_per_per : forall A X C U V,
  A <> X -> C <> X ->
  collinear U A X -> collinear V C X ->
  rightAngle A X C ->
  rightAngle U X V.
Proof.
intros A X C U V HAX HCX HC1 HC2 HP.
apply l8_2, (l8_3 C X U V); [apply l8_2, (l8_3 A X C U); Col|auto|Col].
Qed.

Lemma perp_distinct : forall A B C D,
  perpendicular A B C D -> A <> B /\ C <> D.
Proof. intros A B C D [X [HAB [HCD _]]]; split; assumption. Qed.

Lemma l8_12 : forall A B C D X,
  perpendicularAt X A B C D -> perpendicularAt X C D A B.
Proof.
intros A B C D X [HAB [HCD [HC1 [HC2 HP]]]]; repeat split; [assumption..|].
intros U V HU HV; apply l8_2, HP; assumption.
Qed.

Lemma per_col : forall A B C D,
  B <> C -> rightAngle A B C -> collinear B C D -> rightAngle A B D.
Proof.
intros A B C D HBC HP HC.
apply l8_2, (l8_3 C); [apply l8_2, HP|auto|assumption].
Qed.

Lemma l8_13_2 : forall A B C D X,
  A <> B -> C <> D -> collinear X A B -> collinear X C D ->
  (exists U, exists V,
     collinear U A B /\ collinear V C D /\
     U <> X /\ V <> X /\ rightAngle U X V) ->
  perpendicularAt X A B C D.
Proof.
intros A B C D X HAB HCD HC1 HC2 [U [V [HU [HV [HUX [HVX HP]]]]]].
repeat split; [assumption..|intros U' V' HU' HV'].
apply (col_col_per_per U X V); [assumption|assumption|ColR|ColR|assumption].
Qed.

Lemma l8_14_1 : forall A B,
  ~ perpendicular A B A B.
Proof.
intros A B [X [HAB [_ [_ [_ HP]]]]].
assert (A = X) by (apply l8_8, HP; Col).
assert (B = X) by (apply l8_8, HP; Col).
apply HAB; congruence.
Qed.

Lemma l8_14_2_1a : forall X A B C D,
  perpendicularAt X A B C D -> perpendicular A B C D.
Proof. intros X A B C D HP; exists X; exact HP. Qed.

Lemma l8_14_2_1b : forall X A B C D Y,
  perpendicularAt X A B C D -> collinear Y A B -> collinear Y C D -> X = Y.
Proof.
intros X A B C D Y [_ [_ [_ [_ HP]]]] HC1 HC2.
symmetry; apply l8_8, HP; assumption.
Qed.

Lemma l8_14_2_1b_bis : forall A B C D X,
  perpendicular A B C D -> collinear X A B -> collinear X C D ->
  perpendicularAt X A B C D.
Proof.
intros A B C D X [Y HP] HC1 HC2.
assert (Y = X) by (apply (l8_14_2_1b Y A B C D X); assumption).
subst Y; exact HP.
Qed.

Lemma l8_14_2_2 : forall X A B C D,
  perpendicular A B C D ->
  (forall Y, collinear Y A B -> collinear Y C D -> X = Y) ->
  perpendicularAt X A B C D.
Proof.
intros X A B C D HP HE; apply l8_14_2_1b_bis; [exact HP|..];
destruct HP as [Y [_ [_ [HC1 [HC2 _]]]]]; rewrite (HE Y HC1 HC2); assumption.
Qed.

Lemma l8_14_3 : forall A B C D X Y,
  perpendicularAt X A B C D -> perpendicularAt Y A B C D -> X = Y.
Proof.
intros A B C D X Y HP [_ [_ [HC1 [HC2 _]]]].
apply (l8_14_2_1b X A B C D Y); assumption.
Qed.

Lemma l8_15_1 : forall A B C X,
  collinear A B X -> perpendicular A B C X -> perpendicularAt X A B C X.
Proof. intros A B C X HC HP; apply l8_14_2_1b_bis; Col. Qed.

Lemma l8_15_2 : forall A B C X,
  collinear A B X -> perpendicularAt X A B C X -> perpendicular A B C X.
Proof. intros A B C X HC HP; exists X; exact HP. Qed.

Lemma perp_in_per : forall A B C,
  perpendicularAt B A B B C -> rightAngle A B C.
Proof. intros A B C [_ [_ [_ [_ HP]]]]; apply HP; Col. Qed.

Lemma perp_sym : forall A B C D,
  perpendicular A B C D -> perpendicular C D A B.
Proof. intros A B C D [X HP]; exists X; apply l8_12, HP. Qed.

Lemma perp_col0 : forall A B C D X Y,
  perpendicular A B C D -> X <> Y -> collinear A B X -> collinear A B Y ->
  perpendicular C D X Y.
Proof.
intros A B C D X Y [X0 [HAB [HCD [HC1 [HC2 HP]]]]] HXY HC3 HC4.
exists X0; repeat split; [assumption|assumption|assumption|ColR|].
intros U V HU HV; apply l8_2, HP; [ColR|assumption].
Qed.

Lemma per_perp_in : forall A B C,
  A <> B -> B <> C -> rightAngle A B C -> perpendicularAt B A B B C.
Proof.
intros A B C HAB HBC HP; repeat split; [assumption|assumption|Col|Col|].
intros U V HU HV; apply (col_col_per_per A B C); Col.
Qed.

Lemma per_perp : forall A B C,
  A <> B -> B <> C -> rightAngle A B C -> perpendicular A B B C.
Proof. intros A B C HAB HBC HP; exists B; apply per_perp_in; assumption. Qed.

Lemma perp_left_comm : forall A B C D,
  perpendicular A B C D -> perpendicular B A C D.
Proof.
intros A B C D [X [HAB [HCD [HC1 [HC2 HP]]]]].
exists X; repeat split; [auto|assumption|Col|assumption|].
intros U V HU HV; apply HP; Col.
Qed.

Lemma perp_right_comm : forall A B C D,
  perpendicular A B C D -> perpendicular A B D C.
Proof.
intros A B C D [X [HAB [HCD [HC1 [HC2 HP]]]]].
exists X; repeat split; [assumption|auto|assumption|Col|].
intros U V HU HV; apply HP; Col.
Qed.

Lemma perp_comm : forall A B C D,
  perpendicular A B C D -> perpendicular B A D C.
Proof. intros A B C D HP; apply perp_left_comm, perp_right_comm, HP. Qed.

Lemma perp_in_left_comm : forall A B C D X,
  perpendicularAt X A B C D -> perpendicularAt X B A C D.
Proof.
intros A B C D X [HAB [HCD [HC1 [HC2 HP]]]].
repeat split; [auto|assumption|Col|assumption|].
intros U V HU HV; apply HP; Col.
Qed.

Lemma perp_in_right_comm : forall A B C D X,
  perpendicularAt X A B C D -> perpendicularAt X A B D C.
Proof.
intros A B C D X HP; apply l8_12, perp_in_left_comm, l8_12, HP.
Qed.

Lemma perp_in_comm : forall A B C D X,
  perpendicularAt X A B C D -> perpendicularAt X B A D C.
Proof.
intros A B C D X HP; apply perp_in_left_comm, perp_in_right_comm, HP.
Qed.

Lemma perp_in_col : forall A B C D X,
  perpendicularAt X A B C D -> collinear A B X /\ collinear C D X.
Proof. intros A B C D X [_ [_ [HC1 [HC2 _]]]]; split; Col. Qed.

Lemma perp_perp_in : forall A B C,
  perpendicular A B C A -> perpendicularAt A A B C A.
Proof. intros A B C HP; apply l8_15_1; Col. Qed.

Lemma perp_per_1 : forall A B C,
  perpendicular A B C A -> rightAngle B A C.
Proof.
intros A B C HP; destruct (perp_perp_in A B C HP) as [_ [_ [_ [_ HP']]]].
apply HP'; Col.
Qed.

Lemma perp_per_2 : forall A B C,
  perpendicular A B A C -> rightAngle B A C.
Proof. intros A B C HP; apply perp_per_1, perp_right_comm, HP. Qed.

Lemma perp_col : forall A B C D E,
  A <> E -> perpendicular A B C D -> collinear A B E -> perpendicular A E C D.
Proof.
intros A B C D E HAE HP HC; apply perp_sym, (perp_col0 A B C D A E); Col.
Qed.

Lemma perp_col2 : forall A B C D X Y,
  perpendicular A B X Y ->
  C <> D -> collinear A B C -> collinear A B D ->
  perpendicular C D X Y.
Proof.
intros A B C D X Y HP HCD HC1 HC2.
apply perp_sym, (perp_col0 A B X Y C D); assumption.
Qed.

Lemma perp_not_eq_1 : forall A B C D,
  perpendicular A B C D -> A <> B.
Proof. intros A B C D HP; destruct (perp_distinct A B C D HP); assumption. Qed.

Lemma perp_not_eq_2 : forall A B C D,
  perpendicular A B C D -> C <> D.
Proof. intros A B C D HP; destruct (perp_distinct A B C D HP); assumption. Qed.

Lemma per_not_col : forall A B C,
  A <> B -> B <> C -> rightAngle A B C -> ~ collinear A B C.
Proof.
intros A B C HAB HBC HP HC.
destruct (l8_9 A B C HP HC); [apply HAB|apply HBC]; auto.
Qed.

Lemma perp_not_col2 : forall A B C D,
  perpendicular A B C D -> ~ collinear A B C \/ ~ collinear A B D.
Proof.
intros A B C D HP.
destruct (col_dec A B C) as [HC|]; [right; intro HD|left; assumption].
apply (perp_not_eq_2 A B C D HP), (l8_14_3 A B C D);
apply l8_14_2_1b_bis; Col.
Qed.

Lemma perp_not_col : forall A B P,
  perpendicular A B P A -> ~ collinear A B P.
Proof.
intros A B P HP HC; destruct (perp_distinct A B P A HP) as [HAB HPA].
apply (per_not_col B A P); [auto|auto|apply perp_per_1, HP|Col].
Qed.

Lemma perp_col2_bis : forall A B C D P Q,
  perpendicular A B C D ->
  collinear C D P -> collinear C D Q -> P <> Q ->
  perpendicular A B P Q.
Proof.
intros A B C D P Q HP HC1 HC2 HPQ.
apply perp_sym, (perp_col2 C D P Q A B); [apply perp_sym, HP|assumption..].
Qed.

Lemma per_double_cong : forall A B C C',
  rightAngle A B C -> midpoint B C C' -> congruent A C A C'.
Proof.
intros A B C C' [C'' [HM1 HC]] HM2.
assert (C' = C'') by (apply (symmetric_point_uniqueness C B); assumption).
subst C''; exact HC.
Qed.

Lemma l8_16_1 : forall A B C U X,
  collinear A B X -> collinear A B U -> perpendicular A B C X ->
  ~ collinear A B C /\ rightAngle C X U.
Proof.
intros A B C U X HC1 HC2 HP.
destruct (perp_distinct A B C X HP) as [HAB HCX].
assert (HP' : perpendicularAt X A B C X) by (apply l8_15_1; assumption).
destruct (eq_dec_points U X) as [|HUX].
- subst U; split; [|apply l8_5].
  destruct (perp_not_col2 A B C X HP) as [|HNC]; [assumption|].
  exfalso; apply HNC; Col.
- split; [|destruct HP' as [_ [_ [_ [_ HP'']]]]; apply l8_2, HP''; Col].
  intro HC; apply HUX; symmetry.
  apply (l8_14_2_1b X A B C X U HP'); [Col|ColR].
Qed.

Lemma l8_16_2 : forall A B C U X,
  collinear A B X -> collinear A B U ->
  U <> X -> ~ collinear A B C -> rightAngle C X U ->
  perpendicular A B C X.
Proof.
intros A B C U X HC1 HC2 HUX HNC HP.
assert (HCX : C <> X) by (intro; subst; contradiction).
destruct (not_col_distincts A B C HNC) as [_ [HAB _]].
exists X; apply l8_13_2; [assumption|assumption|Col|Col|].
exists U, C; repeat split; [Col|Col|assumption|assumption|apply l8_2, HP].
Qed.

Lemma l8_18_uniqueness : forall A B C X Y,
  ~ collinear A B C ->
  collinear A B X -> perpendicular A B C X ->
  collinear A B Y -> perpendicular A B C Y ->
  X = Y.
Proof.
intros A B C X Y HNC HC1 HP1 HC2 HP2.
destruct (l8_15_1 A B C X HC1 HP1) as [_ [_ [_ [_ HP3]]]].
destruct (l8_15_1 A B C Y HC2 HP2) as [_ [_ [_ [_ HP4]]]].
apply (l8_7 C); apply l8_2; [apply HP3|apply HP4]; Col.
Qed.

Lemma l8_20_1 : forall A B C C' D P,
  rightAngle A B C -> midpoint P C' D -> midpoint A C' C -> midpoint B D C ->
  rightAngle B A P.
Proof.
intros A B C C' D P HP HM1 HM2 HM3.
destruct (symmetric_point_construction B A) as [B' HM4].
destruct (symmetric_point_construction D A) as [D' HM5].
destruct (symmetric_point_construction P A) as [P' HM6].
destruct (eq_dec_points A B) as [|HAB].
- subst B; apply l8_2, l8_5.
- assert (HP1 : rightAngle B' B C)
    by (apply (l8_3 A); [assumption|assumption|left; apply midpoint_bet, HM4]).
  assert (HP2 : rightAngle B B' C').
    {
    apply (l8_10 B' B C); [assumption|].
    repeat split; [Cong|apply (l7_13 A); assumption|].
    apply (l7_13 A); [apply l7_2|]; assumption.
    }
  assert (HM7 : midpoint B' D' C').
    {
    apply (symmetry_preserves_midpoint D B C D' B' C' A);
    [assumption|assumption|apply l7_2, HM2|assumption].
    }
  assert (HM8 : midpoint P' C D')
    by (apply (symmetry_preserves_midpoint C' P D C P' D' A); assumption).
  assert (HC1 : congruent B C' B D')
    by (apply (per_double_cong B B' C' D'); [|apply l7_2]; assumption).
  assert (HC2 : congruent C' D C D')
    by (apply (l7_13 A); apply l7_2; assumption).
  assert (HC3 : congruent P D P' D')
    by (apply (l7_13 A); apply l7_2; assumption).
  exists P'; split; [assumption|].
  destruct HM1 as [HB1 HC4]; destruct HM3 as [HB2 HC5];
  destruct HM8 as [HB3 HC6].
  apply cong_commutativity, (l4_2 C' P D B D' P' C B);
  repeat split; Between; Cong.
  apply (cong_transitivity P D P' D'); Cong.
Qed.

Lemma l8_20_2 : forall A B C C' D P,
  rightAngle A B C -> midpoint P C' D -> midpoint A C' C -> midpoint B D C ->
  B <> C -> A <> P.
Proof.
intros A B C C' D P HP HM1 HM2 HM3 HBC HAP; subst P.
assert (C = D) by (apply (symmetric_point_uniqueness C' A); assumption).
subst D; apply HBC, l7_3, HM3.
Qed.

Lemma l8_18_existence : forall A B C,
  ~ collinear A B C -> exists X, collinear A B X /\ perpendicular A B C X.
Proof.
intros A B C HNC.
destruct (not_col_distincts A B C HNC) as [_ [HAB [HBC HAC]]].
destruct (segment_construction B A A C) as [Y [HB1 HC1]].
destruct (l7_25 C Y A) as [P HM1]; [Cong|].
assert (HP1 : rightAngle A P Y) by (exists C; split; [apply l7_2|]; Cong).
destruct (segment_construction A Y Y P) as [Z [HB2 HC2]].
destruct (segment_construction P Y Y A) as [Q [HB3 HC3]].
destruct (segment_construction Q Z Q Z) as [Q' [HB4 HC4]].
assert (HM2 : midpoint Z Q Q') by (split; Cong).
destruct (segment_construction Q' Y Y C) as [C' [HB5 HC5]].
destruct (l7_25 C C' Y) as [X HM3]; [Cong|].
assert (HAY : A <> Y) by (intro; treat_equalities; auto).
assert (HPY : P <> Y) by (intro; treat_equalities; apply HNC; ColR).
assert (HC6 : congruent Z Q P A).
  {
  apply (five_segment_with_def A Y Z Q Q Y P A);
  [repeat split; Between; Cong|auto].
  }
assert (HP2 : rightAngle Q Z Y) by (apply (l8_10 A P Y); [|repeat split]; Cong).
assert (HC7 : congruent Y Q Y Q')
  by (apply (per_double_cong Y Z Q Q'); [apply l8_2, HP2|exact HM2]).
assert (HB6 : betweenNonStrict Q Y C).
  {
  destruct HM1 as [HB6 _].
  apply between_symmetry, (outer_transitivity_between2 C P Y Q); auto.
  }
assert (HB7 : betweenNonStrict Z Y X) by (apply (l7_22 Q C Q' C' Y Z X); Cong).
assert (HYZ : Y <> Z) by (intro; treat_equalities; auto).
assert (HYC : Y <> C) by (intro; subst; apply HNC; ColR).
assert (HQY : Q <> Y) by (intro; treat_equalities; auto).
assert (HYC' : Y <> C') by (intro; treat_equalities; auto).
assert (HQQ' : Q <> Q') by (intro; treat_equalities; apply HNC; ColR).
assert (HCX : C <> X) by (intro; treat_equalities; apply HNC; ColR).
assert (HXY : X <> Y) by (intro; treat_equalities; apply HNC; ColR).
exists X; split; [ColR|].
apply (perp_col2 Y Z A B C X); [|assumption|ColR|ColR].
exists X; apply l8_13_2; [assumption|assumption|Col|Col|].
exists Y, C; repeat split; Col.
exists C'; split; Cong.
Qed.

Lemma l8_21_aux : forall A B C,
  ~ collinear A B C ->
  exists P, exists T,
    perpendicular A B P A /\ collinear A B T /\ betweenNonStrict C T P.
Proof.
intros A B C HNC.
destruct (l8_18_existence A B C HNC) as [X [HC1 HP1]].
assert (HP2 : rightAngle A X C)
  by (destruct (l8_15_1 A B C X HC1 HP1) as [_ [_ [_ [_ H]]]]; apply H; Col).
destruct (symmetric_point_construction C X) as [C' HM1].
destruct (symmetric_point_construction C A) as [C'' HM2].
assert (HC2 : congruent A C A C')
  by (apply (per_double_cong A X C C'); assumption).
destruct (l7_25 C'' C' A) as [P HM3]; [destruct HM2; eCong|].
assert (HP3 : rightAngle X A P)
  by (apply (l8_20_1 A X C C'' C' P); [..|apply l7_2|apply l7_2]; assumption).
assert (HXC : X <> C) by (intro; subst; contradiction).
assert (HAP : A <> P)
  by (apply (l8_20_2 A X C C'' C' P); [..|apply l7_2|apply l7_2|]; assumption).
destruct (l3_17 C'' A C C' X P) as [T [HB1 HB2]];
[destruct HM2; Between|destruct HM1; Between|destruct HM3; assumption|].
exists P, T; destruct (eq_dec_points A X) as [|HAX].
- subst X; treat_equalities; split; [|split; [Col|Between]].
  apply (perp_col2_bis A B C A P A); [assumption|ColR|Col|auto].
- split; [|split; [ColR|Between]].
  exists A; apply l8_13_2; [apply (perp_not_eq_1 A B C X HP1)|auto|Col|Col|].
  exists X, P; repeat split; Col.
Qed.

Lemma l8_21 : forall A B C,
  A <> B ->
  exists P, exists T,
    perpendicular A B P A /\ collinear A B T /\ betweenNonStrict C T P.
Proof.
intros A B C HAB.
destruct (col_dec A B C) as [HC|HNC]; [|apply l8_21_aux, HNC].
destruct (not_col_exists A B HAB) as [C' HNC].
destruct (l8_21_aux A B C' HNC) as [P [T [HP [HC' HB]]]].
exists P, C; repeat split; [assumption|assumption|Between].
Qed.

Lemma per_cong : forall A B P R X,
  rightAngle B A P -> rightAngle A B R ->
  congruent A P B R -> collinear A B X -> betweenNonStrict P X R ->
  congruent A R P B.
Proof.
intros A B P R X HP1 HP2 HC1 HC2 HB1.
destruct (eq_dec_points A B) as [HAB|HAB]; [treat_equalities; finish|].
destruct (eq_dec_points A P) as [HAP|HAP]; [treat_equalities; finish|].
assert (HBR : B <> R) by (intro; treat_equalities; auto).
assert (HP3 : rightAngle P A X)
  by (apply (per_col P A B X); [assumption|apply l8_2, HP1|assumption]).
assert (HXA : X <> A).
  {
  intro H; subst X; apply HAB, (l8_7 R); apply l8_2; [|assumption].
  apply (per_col B A P R); [assumption|assumption|apply bet_col in HB1; Col].
  }
assert (HXR : X <> R)
  by (intro; subst X; destruct (l8_9 A B R HP2 HC2); auto).
assert (HPX : P <> X) by (intro; subst X; destruct (l8_9 P A P); Col).
destruct (symmetric_point_construction P A) as [P' HM1].
destruct (segment_construction P' X X R) as [R' [HB2 HC3]].
destruct (l7_25 R R' X) as [M HM2]; [Cong|].
assert (HC4 : congruent X P X P')
  by (apply (per_double_cong X A P P'); [apply l8_2|]; assumption).
assert (HB3 : betweenNonStrict A X M) by (apply (l7_22 P R P' R' X A M); Cong).
assert (HXR' : X <> R') by (intro; treat_equalities; auto).
assert (HPP' : P <> P') by (intro; treat_equalities; auto).
assert (HMX : M <> X)
  by (intro; subst M; destruct (l8_9 P A X); auto; ColR).
assert (HC5 : collinear A B M) by ColR.
assert (M = B); [|subst M].
  {
  apply (l8_7 R).
  - apply (per_col R M X B); [auto|apply l8_2; exists R'; split; Cong|ColR].
  - apply (per_col R B A M); [auto|apply l8_2, HP2|Col].
  }
assert (HC6 : congruent R P' R' P).
  {
  apply (five_segment_with_def P X R P' P' X R' P);
  [repeat split; Cong|assumption].
  }
apply cong_right_commutativity, (l4_2 P' A P R R' B R P).
repeat split; Between; Cong.
apply (l2_11 P' A P R' B R); Between; Cong.
apply (cong_transitivity P' A A P); [Cong|].
apply (cong_transitivity A P B R); Cong.
Qed.

Lemma perp_cong : forall A B P R X,
  perpendicular A B P A -> perpendicular A B R B ->
  congruent A P B R -> collinear A B X -> betweenNonStrict P X R ->
  congruent A R P B.
Proof.
intros A B P R X HP1 HP2 HC1 HC2 HB.
destruct (eq_dec_points A B) as [HAB|HAB]; [treat_equalities; finish|].
destruct (eq_dec_points A P) as [HAP|HAP]; [treat_equalities; finish|].
apply (per_cong A B P R X);
[apply perp_per_1, HP1|apply perp_per_1, perp_left_comm, HP2|assumption..].
Qed.

Lemma l8_24 : forall A B P Q R T,
  perpendicular P A A B -> perpendicular Q B A B ->
  collinear A B T ->
  betweenNonStrict P T Q -> betweenNonStrict B R Q -> congruent A P B R ->
  exists X, midpoint X A B /\ midpoint X P R.
Proof.
intros A B P Q R T HP1 HP2 HC1 HB1 HB2 HC2.
destruct (inner_pasch P B Q T R HB1 HB2) as [X [HB3 HB4]].
destruct (perp_distinct P A A B HP1) as [HPA HAB].
destruct (perp_distinct Q B A B HP2) as [HQB _].
assert (HNC1 : ~ collinear A B P) by (apply perp_not_col, perp_sym, HP1).
assert (HNC2 : ~ collinear A B Q)
  by (intro; apply (perp_not_col B A Q); [apply perp_left_comm, perp_sym|Col];
      assumption).
assert (HBR : B <> R) by (intro; treat_equalities; auto).
assert (HNC3 : ~ collinear A B R) by (intro; apply HNC2; ColR).
assert (HC3 : collinear A B X)
  by (destruct (eq_dec_points T B); [treat_equalities; Col|ColR]).
assert (HP3 : perpendicular A B R B)
  by (apply (perp_col2_bis A B Q B R B); [apply perp_sym, HP2|Col|Col|auto]).
assert (HC4 : congruent A R P B).
  {
  apply (perp_cong A B P R X); [apply perp_sym, HP1|assumption..|Between].
  }
exists X; apply (l7_21 A P B R X);
[intro; apply HNC1; Col|intro; treat_equalities; auto|Cong|Cong|Col|].
apply bet_col; Between.
Qed.

(** This following result is very important, it shows the existence of a
    midpoint. The proof is involved because we are not using continuity
    axioms. *)

(** This corresponds to l8_22 in Tarski's book. *)

Lemma midpoint_existence : forall A B,
  exists X, midpoint X A B.
Proof.
intros A B.
destruct (eq_dec_points A B) as [|HAB]; [subst B; exists A; apply l7_3_2|].
destruct (l8_21 B A A) as [Q [T' [HP1 _]]]; [auto|].
destruct (l8_21 A B Q HAB) as [P [T [HP2 [HC HB]]]].
destruct (le_cases A P B Q) as [[R [HB' HC']]|[R [HB' HC']]].
- destruct (l8_24 A B P Q R T) as [X [HM _]];
  [apply perp_sym, HP2|apply perp_right_comm, perp_sym, HP1|exact HC|
   apply between_symmetry, HB|exact HB'|exact HC'|].
  exists X; exact HM.
- destruct (l8_24 B A Q P R T) as [X [HM _]];
  [apply perp_sym, HP1|apply perp_right_comm, perp_sym, HP2|
   apply col_permutation_4, HC|exact HB|exact HB'|exact HC'|].
  exists X; apply l7_2, HM.
Qed.

Lemma l8_22 : forall A B P R X,
  A <> B -> A <> P ->
  rightAngle B A P -> rightAngle A B R ->
  congruent A P B R -> collinear A B X -> betweenNonStrict P X R ->
  congruent A R P B /\ midpoint X A B /\ midpoint X P R.
Proof.
intros A B P R X HAB HAP HP1 HP2 HC1 HC2 HB.
assert (HC3 : congruent A R P B) by (apply (per_cong A B P R X); assumption).
split; [assumption|].
assert (HNC : ~ collinear B A P) by (apply per_not_col; auto).
apply l7_21; Col; Cong.
intro H; treat_equalities; Col.
Qed.

Lemma perp_in_per_1 : forall A B C D X,
  perpendicularAt X A B C D -> rightAngle A X C.
Proof. intros A B C D X [_ [_ [_ [_ HP]]]]; apply HP; Col. Qed.

Lemma perp_in_per_2 : forall A B C D X,
  perpendicularAt X A B C D -> rightAngle A X D.
Proof. intros A B C D X [_ [_ [_ [_ HP]]]]; apply HP; Col. Qed.

Lemma perp_in_per_3 : forall A B C D X,
  perpendicularAt X A B C D -> rightAngle B X C.
Proof. intros A B C D X [_ [_ [_ [_ HP]]]]; apply HP; Col. Qed.

Lemma perp_in_per_4 : forall A B C D X,
  perpendicularAt X A B C D -> rightAngle B X D.
Proof. intros A B C D X [_ [_ [_ [_ HP]]]]; apply HP; Col. Qed.

End T8.

#[global]
Hint Resolve l8_2 : perp.
#[global]
Hint Resolve l8_5 : perp.
#[global]
Hint Resolve perp_sym perp_left_comm perp_right_comm perp_comm per_perp_in
             per_perp perp_in_per perp_in_left_comm perp_in_right_comm
             perp_in_comm l8_12 : perp.
#[global]
Hint Resolve perp_in_per_1 perp_in_per_2 perp_in_per_3 perp_in_per_4 : perp.
#[global]
Hint Resolve perp_per_1 perp_per_2 perp_col perp_perp_in l8_14_2_1a : perp.

Ltac Perp := auto with perp.

Ltac double A B A' :=
  assert (mp := symmetric_point_construction A B);
  elim mp; intros A'; intro; clear mp.

(** Collinearities given by perpendicularAt are added to assert_cols (and
    thus to ColR). *)
Ltac assert_cols ::=
repeat
  match goal with
  | H : betweenNonStrict ?X1 ?X2 ?X3      |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      assert (collinear X1 X2 X3) by (apply bet_col; apply H)
  | H : midpoint ?X1 ?X2 ?X3              |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      let N := fresh in assert (N := midpoint_col X2 X1 X3 H)
  | H : onRay ?X1 ?X2 ?X3                 |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      let N := fresh in assert (N := out_col X1 X2 X3 H)
  | H : perpendicularAt ?X ?A ?B ?C ?D    |- _ =>
      first [not_exist_hyp_perm_col A B X|not_exist_hyp_perm_col C D X];
      let N := fresh in assert (N := perp_in_col A B C D X H);
      decompose [and] N; clear N
  end.

Section T8_6.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Orthogonal projection. [Projp P Q A B] means that Q is the foot of the
    perpendicular from P to the line AB (Q = P when P is on the line). *)

Lemma projp_char : forall P Q A B,
  Projp P Q A B <->
  A <> B /\ (~ collinear A B P /\ perpendicular A B P Q /\ collinear A B Q \/
             collinear A B P /\ Q = P).
Proof.
intros P Q A B; split.
- intros [HAB [[HCol HPerp]|[HCol HEq]]]; split; auto.
  left; repeat split; auto.
  destruct (perp_not_col2 A B P Q HPerp); auto.
- intros [HAB [[_ [HPerp HCol]]|[HCol HEq]]]; split; auto.
Qed.

Lemma ncol__projp_char : forall P Q A B, ~ collinear A B P ->
  (Projp P Q A B <-> collinear A B Q /\ perpendicular A B P Q).
Proof.
intros P Q A B HNCol; split.
- intros [_ [HP|[HCol _]]]; [auto|contradiction].
- intros [HCol HPerp]; split; [assert_diffs; auto|left; auto].
Qed.

Lemma projp_existence : forall A B P, A <> B -> exists Q, Projp P Q A B.
Proof.
intros A B P HAB.
destruct (col_dec A B P) as [HCol|HNCol].
- exists P; split; auto.
- destruct (l8_18_existence A B P HNCol) as [Q [HCol HPerp]].
  exists Q; split; auto.
Qed.

Lemma projp_id : forall P P' Q' A B, Projp P P' A B -> Projp P Q' A B ->
  P' = Q'.
Proof.
intros P P' Q' A B HP1 HP2.
destruct HP1 as [HAB HE1]; destruct HP2 as [_ HE2].
destruct HE1 as [[HC1 HP1]|[HC1 HE1]]; destruct HE2 as [[HC2 HP2]|[HC2 HE2]].
- apply (l8_18_uniqueness A B P); [|Col..].
  apply perp_not_col2 in HP1; destruct HP1 as [|HNC]; [Col|].
  intro H; apply HNC; ColR.
- treat_equalities; apply perp_not_col2 in HP1.
  destruct HP1 as [HF|HF]; exfalso; apply HF; Col.
- treat_equalities; apply perp_not_col2 in HP2.
  destruct HP2 as [HF|HF]; exfalso; apply HF; Col.
- treat_equalities; easy.
Qed.

Lemma projp_diff : forall P Q A B, Projp P Q A B -> A <> B.
Proof. intros P Q A B [HAB _]; auto. Qed.

Lemma projp_col : forall A B P P', Projp P P' A B -> collinear A B P'.
Proof.
intros A B P P' H; destruct H as [H' H]; clear H'.
induction H; spliter; treat_equalities; Col.
Qed.

Lemma col_projp_eq : forall A B P P', collinear A B P -> Projp P P' A B ->
  P = P'.
Proof.
intros A B P P' HCol1 HProjp.
destruct HProjp as [HDiff HProjp]; elim HProjp; clear HProjp; intro HProjp;
[exfalso;  destruct HProjp as [HCol2 HPerp]|spliter; auto].
apply perp_not_col2 in HPerp; induction HPerp; intuition.
Qed.

Lemma perp_projp : forall P P' A B, perpendicularAt P' A B P P' ->
  Projp P P' A B.
Proof.
intros P P' A B H.
split; [apply l8_14_2_1a, perp_not_eq_1 in H; assumption|].
left; split; [apply perp_in_col in H; spliter; assumption|].
apply l8_14_2_1a in H; assumption.
Qed.

Lemma proj_distinct : forall P P' A B, Projp P P' A B -> P' <> A \/ P' <> B.
Proof.
intros P P' A B H.
destruct (eq_dec_points P' A) as [|HP'A]; [|left; assumption].
subst P'; right; destruct H as [HAB _]; auto.
Qed.

Lemma projp_idem : forall P P' A B, Projp P P' A B -> Projp P' P' A B.
Proof.
intros P P' A B H.
split; [apply projp_diff with P P'; assumption|].
right; split; [apply projp_col with P; assumption|reflexivity].
Qed.

Lemma projp_per : forall A B T P, Projp T P A B ->
  rightAngle T P A /\ rightAngle T P B /\ collinear A B P.
Proof.
intros A B T P HP.
assert (HCol : collinear A B P) by (apply projp_col with T; assumption).
destruct HP as [HAB [[_ HPerp]|[_ HEq]]].
- repeat split; auto.
    apply (l8_16_1 A B T A P); Col.
  apply (l8_16_1 A B T B P); Col.
- subst P; repeat split; Perp.
Qed.

Lemma per_projp : forall A B T P, A <> B ->
  rightAngle T P A -> rightAngle T P B -> collinear A B P -> Projp T P A B.
Proof.
intros A B T P HAB HPer1 HPer2 HCol.
split; auto.
elim (eq_dec_points T P); intro HTP; [subst; right; split; Col|left].
split; auto.
elim (eq_dec_points P A); intro HPA.
  subst P; apply perp_sym, per_perp; auto.
apply perp_col2 with P A; Col.
apply perp_sym, per_perp; auto.
Qed.

Lemma projp_col_projp : forall A B C T P,
  Projp T P A B -> A <> C -> collinear A B C -> Projp T P A C.
Proof.
intros A B C T P [HAB [[HCol HPerp]|[HCol HEq]]] HAC HCol'; split; auto.
- left; split; [ColR|].
  apply perp_col2 with A B; Col.
- right; split; [ColR|auto].
Qed.

End T8_6.

Ltac midpointTac_aux M A B :=
  let T := fresh in
  assert (T := midpoint_existence A B); ex_and T M.

Tactic Notation "midpointTac" ident(M) ident(A) ident(B) :=
  midpointTac_aux M A B.