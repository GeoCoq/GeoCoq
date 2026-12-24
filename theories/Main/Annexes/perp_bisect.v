Require Export GeoCoq.Main.Annexes.line_reflexivity.

Section PerpBisect_1.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma perp_bisect_equiv_def : forall P Q A B,
  perpendicularBisector P Q A B <-> Perp_bisect_bis P Q A B.
Proof.
intros P Q A B; unfold perpendicularBisector, Perp_bisect_bis, reflectionStrict.
split.
- intros [[[X [HMid HCol]] [HPerp|HEq]] HAB]; [|subst; contradiction].
  exists X; split; [|Midpoint].
  apply l8_14_2_1b_bis; Col; Perp.
- intros [I [HPerp HMid]].
  assert_diffs; split; [split|assumption].
  + exists I; split; [Midpoint|].
    destruct (perp_in_col _ _ _ _ _ HPerp); Col.
  + left; apply l8_14_2_1a with I; Perp.
Qed.

Lemma perp_bisect_sym_1 : forall P Q A B,
  perpendicularBisector P Q A B ->
  perpendicularBisector Q P A B.
Proof.
intros P Q A B HPB; rewrite perp_bisect_equiv_def in *.
destruct HPB as [I [HPerp HMid]].
exists I; split; [apply perp_in_left_comm|]; assumption.
Qed.

Lemma perp_bisect_sym_2 : forall P Q A B,
  perpendicularBisector P Q A B ->
  perpendicularBisector P Q B A.
Proof.
intros P Q A B HPB; rewrite perp_bisect_equiv_def in *.
destruct HPB as [I [HPerp HMid]].
exists I; split; [apply perp_in_right_comm, HPerp|Midpoint].
Qed.

Lemma perp_bisect_sym_3 : forall A B C D,
  perpendicularBisector A B C D ->
  perpendicularBisector B A D C.
Proof.
intros A B C D HPB.
apply perp_bisect_sym_1, perp_bisect_sym_2, HPB.
Qed.

Lemma perp_bisect_perp : forall P Q A B,
  perpendicularBisector P Q A B ->
  perpendicular P Q A B.
Proof.
intros P Q A B HPB; apply perp_bisect_equiv_def in HPB.
destruct HPB as [I [HPerp _]]; exists I; assumption.
Qed.

End PerpBisect_1.

#[global]
Hint Resolve perp_bisect_perp : perp.

Section PerpBisect_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma perp_bisect_cong_1 : forall P Q A B,
  perpendicularBisector P Q A B ->
  congruent A P B P.
Proof.
intros P Q A B HPB; apply perp_bisect_equiv_def in HPB.
destruct HPB as [I [HPerp HMid]].
apply cong_commutativity, (per_double_cong P I A B); [|assumption].
apply (perp_in_per_1 P Q A B I HPerp).
Qed.

Lemma perp_bisect_cong_2 : forall P Q A B,
  perpendicularBisector P Q A B ->
  congruent A Q B Q.
Proof.
intros P Q A B HPB.
apply (perp_bisect_cong_1 Q P), perp_bisect_sym_1, HPB.
Qed.

End PerpBisect_2.

#[global]
Hint Resolve perp_bisect_cong_1 perp_bisect_cong_2 : cong.

Section PerpBisect_3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma perp_bisect_cong2 : forall P Q A B,
  perpendicularBisector P Q A B ->
  congruent A P B P /\ congruent A Q B Q.
Proof.
intros P Q A B HPB.
split; [apply perp_bisect_cong_1 with Q|apply perp_bisect_cong_2 with P];
  assumption.
Qed.

Lemma perp_bisect_cong : forall A A1 B B1 C C1 O: Tpoint,
  ~ collinear A B C ->
  perpendicularBisector O A1 B C -> perpendicularBisector O B1 A C ->
  perpendicularBisector O C1 A B ->
  congruent A O B O -> congruent B O C O ->
  congruent A O C O.
Proof.
intros A A1 B B1 C C1 O HNC HPB1 HPB2 HPB3 HCong1 HCong2.
apply cong_transitivity with B O; assumption.
Qed.

Lemma cong_cop_perp_bisect : forall P Q A B,
  P <> Q -> A <> B ->
  Coplanar P Q A B ->
  congruent A P B P ->
  congruent A Q B Q ->
  perpendicularBisector P Q A B.
Proof.
intros P Q A B HPQ HAB HCop HCongP HCongQ.
apply perp_bisect_equiv_def.
destruct (midpoint_existence A B) as [I HI].
exists I; split; [|assumption].
assert (HAI : A <> I) by (intro; treat_equalities; auto).
assert (HBI : B <> I) by (intro; treat_equalities; auto).
assert (HPerP : rightAngle P I A) by (exists B; split; Cong).
assert (HPerQ : rightAngle Q I A) by (exists B; split; Cong).
destruct (eq_dec_points P I) as [|HPI].
- subst I; apply l8_13_2; Col.
  exists Q, B; repeat split; Col.
  exists A; split; [Midpoint|Cong].
- apply l8_13_2; [assumption..| |Col|exists P, A; repeat split; Col].
  apply col_permutation_2, cop_per2__col with A; [|auto|assumption..].
  destruct (col_dec B A P) as [HCol|HNCol];
    [exists I; left; split; ColR|].
  apply coplanar_perm_12, col_cop__cop with B; Col; Cop.
Qed.

Lemma cong_mid_perp_bisect : forall P Q A B,
  P <> Q -> A <> B ->
  congruent A P B P ->
  midpoint Q A B ->
  perpendicularBisector P Q A B.
Proof.
intros P Q A B HPQ HAB HCong HMid.
apply cong_cop_perp_bisect; Cong; Cop.
Qed.

Lemma perp_bisect_is_on_perp_bisect : forall A B C P,
  Is_on_perp_bisect P A B ->
  Is_on_perp_bisect P B C ->
  Is_on_perp_bisect P A C.
Proof.
intros A B C P HCong1 HCong2; unfold Is_on_perp_bisect in *.
apply cong_transitivity with B P; Cong.
Qed.

Lemma perp_mid_perp_bisect : forall A B C D,
  midpoint C A B -> perpendicular C D A B ->
  perpendicularBisector C D A B.
Proof.
intros A B C D HMid HPerp.
apply perp_bisect_equiv_def.
exists C; split; [apply l8_14_2_1b_bis; Col|assumption].
Qed.

Lemma cong_cop2_perp_bisect_col : forall A B C D E,
  Coplanar A C D E ->
  Coplanar B C D E ->
  congruent C D C E ->
  perpendicularBisector A B D E ->
  collinear A B C.
Proof.
intros A B C D E HCop1 HCop2 HCong1 HPB.
destruct (perp_bisect_cong2 A B D E HPB) as [HCong2 _].
apply perp_bisect_equiv_def in HPB.
destruct HPB as [F [HPerp [HBet HCong3]]].
assert (HDE : D <> E) by (assert_diffs; auto).
destruct (perp_in_col _ _ _ _ _ HPerp) as [HCol _].
apply l8_14_2_1a in HPerp.
destruct (eq_dec_points A C) as [|HAC]; [subst; Col|].
apply cop_perp2__col with D E; Perp; Cop.
apply perp_bisect_perp, cong_cop_perp_bisect; Cong.
Qed.

Lemma perp_bisect_cop2_existence : forall A B C,
  A <> B ->
  exists P, exists Q, perpendicularBisector P Q A B /\
                      Coplanar A B C P /\ Coplanar A B C Q.
Proof.
intros A B C HAB.
destruct (midpoint_existence A B) as [M HM].
destruct (ex_perp_cop A B M C HAB) as [Q [HPerp HCop]].
exists M, Q; repeat split; [|left; Perp|assumption|Cop|assumption].
exists M; split; [Midpoint|Col].
Qed.

Lemma perp_bisect_existence : forall A B,
  A <> B -> exists P, exists Q, perpendicularBisector P Q A B.
Proof.
intros A B HAB.
destruct (perp_bisect_cop2_existence A B A HAB) as [P [Q [HPB _]]].
exists P, Q; assumption.
Qed.

End PerpBisect_3.