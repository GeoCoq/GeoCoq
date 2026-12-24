(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Tarski_dev.Ch13_3_angles.
From Stdlib Require Import Morphisms.

Section Cosinus.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l13_6 : forall a lc ld l, Lcos lc l a -> Lcos ld l a -> EqL lc ld.
Proof.
intros a lc ld l [HQc [HQ [HA [X1 [Y1 [Z1 [HP1 [Hc [Hl1 Ha1]]]]]]]]]
       [HQd [_ [_ [X2 [Y2 [Z2 [HP2 [Hd [Hl2 Ha2]]]]]]]]].
assert (HC : congruent X1 Z1 X2 Z2) by (apply (lg_cong l); assumption).
assert (HCA : congruentAngles Y1 X1 Z1 Y2 X2 Z2)
  by (apply (anga_conga a); assumption).
destruct (conga_distinct _ _ _ _ _ _ HCA) as [_ [HY1 [HZ1 [HY2 HZ2]]]].
apply ex_eql; exists X1, Y1; split; [split; assumption|].
apply (is_len_cong_is_len X2 Y2); [split; assumption|].
destruct (eq_dec_points Z1 Y1) as [|HZY1].
- subst Z1.
  assert (HO : onRay X2 Y2 Z2) by (apply (eq_conga_out Y1 X1), HCA).
  destruct (l8_9 Z2 Y2 X2 HP2) as [|HE]; [apply out_col in HO; Col| |].
  + subst Z2; Cong.
  + exfalso; apply HY2; symmetry; exact HE.
- assert (HZY2 : Z2 <> Y2).
    {
    intro; subst Z2.
    assert (HO : onRay X1 Y1 Z1)
      by (apply (eq_conga_out Y2 X2), conga_sym, HCA).
    destruct (l8_9 Z1 Y1 X1 HP1) as [|HE]; [apply out_col in HO; Col| |].
    - contradiction.
    - apply HY1; symmetry; exact HE.
    }
  assert (HCA2 : congruentAngles X1 Y1 Z1 X2 Y2 Z2)
    by (apply l11_16; [apply l8_2, HP1|auto|exact HZY1
                      |apply l8_2, HP2|auto|exact HZY2]).
  assert (HNC : ~ collinear Z1 X1 Y1).
    {
    intro HCol; destruct (l8_9 Z1 Y1 X1 HP1) as [|HE]; [Col|contradiction|].
    apply HY1; symmetry; exact HE.
    }
  destruct (l11_50_2 Z1 X1 Y1 Z2 X2 Y2) as [_ [HC2 _]];
  [exact HNC|exact HCA2|apply conga_comm, HCA|apply cong_commutativity, HC|].
  Cong.
Qed.

Lemma null_lcos_eql : forall lp l a,
  Lcos lp l a -> Q_CongA_Null_Acute a -> EqL l lp.
Proof.
intros lp l a [HQp [HQ [_ [A [B [C [HP [Hp [Hl Ha]]]]]]]]] [_ HN].
assert (HO : onRay A B C) by (apply HN, Ha).
destruct (l8_9 C B A HP) as [|HE]; [apply out_col in HO; Col| |].
- subst C; apply (all_eql A B); split; assumption.
- subst B; exfalso; destruct HO as [HAA _]; apply HAA; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma eql_lcos_null : forall l lp a,
  Lcos l lp a -> EqL l lp -> Q_CongA_Null_Acute a.
Proof.
intros l lp a [HQ [HQp [HA [B [A [C [HP [Hl [Hp Ha]]]]]]]]] HE.
assert (Hl' : l B C) by (apply HE, Hp).
assert (HC : congruent B A B C) by (apply (lg_cong l); assumption).
destruct (anga_distinct a A B C HA Ha) as [HAB HCB].
destruct (eq_dec_points A C) as [|HAC].
- subst C; split; [exact HA|].
  intros A0 B0 C0 H0; apply (eq_conga_out A B), (anga_conga a); assumption.
- exfalso; destruct (per_lt C A B) as [_ [_ HNC]]; [auto|auto|exact HP|].
  apply HNC; Cong.
Qed.

Lemma lcos_lg_not_null : forall l lp a,
  Lcos l lp a -> ~ Q_Cong_Null l /\ ~ Q_Cong_Null lp.
Proof.
intros l lp a [HQ [HQp [HA [A [B [C [HP [Hl [Hp Ha]]]]]]]]].
destruct (anga_distinct a B A C HA Ha) as [HBA HCA].
split; intros [_ [X HX]].
- apply HBA, eq_sym, (cong_identity _ _ X), (lg_cong l); assumption.
- apply HCA, eq_sym, (cong_identity _ _ X), (lg_cong lp); assumption.
Qed.

Lemma perp_acute_out : forall A B C C',
  acute A B C -> perpendicular A B C C' -> collinear A B C' -> onRay B A C'.
Proof.
intros A B C C' HAc HP HC.
apply l6_6, (acute_col_perp__out C); [apply acute_sym, HAc|Col|Perp].
Qed.

(* Unused in GeoCoq. *)
Lemma perp_out__acute : forall A B C C',
  perpendicular A B C C' -> collinear A B C' -> (acute A B C <-> onRay B A C').
Proof.
intros A B C C' HP HC; split; intro H.
- apply (perp_acute_out _ _ C); assumption.
- apply (perp_out_acute _ _ C C'); assumption.
Qed.

Lemma obtuse_not_acute : forall A B C, obtuse A B C -> ~ acute A B C.
Proof.
intros A B C HOb HAc.
apply (acute__not_obtuse A B C HAc HOb).
Qed.

Lemma perp_obtuse_bet : forall A B C C',
  perpendicular A B C C' -> collinear A B C' -> obtuse A B C ->
  betweenNonStrict A B C'.
Proof.
intros A B C C' HP HC HOb.
destruct (or_bet_out A B C') as [HB|[HO|HNC]]; [exact HB| |].
- exfalso; apply (obtuse_not_acute A B C HOb), (perp_out_acute _ _ C C');
  assumption.
- exfalso; apply HNC; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_const0 : forall l lp a,
  Lcos lp l a -> Q_CongA_Null_Acute a ->
  exists A B C, l A B /\ lp B C /\ a A B C.
Proof.
intros l lp a [HQp [HQ [HA [A [B [C [HP [Hp [Hl Ha]]]]]]]]] _.
exists C, A, B; split; [apply lg_sym; assumption|].
split; [exact Hp|apply anga_sym; assumption].
Qed.

Lemma lcos_lg_anga : forall l lp a,
  Lcos lp l a -> Lcos lp l a /\ Q_Cong l /\ Q_Cong lp /\ Q_CongA_Acute a.
Proof.
intros l lp a HL.
split; [exact HL|]; destruct HL as [HQp [HQ [HA _]]].
split; [exact HQ|split; assumption].
Qed.

Lemma lcos_eql_lcos : forall lp1 l1 lp2 l2 a,
  EqL lp1 lp2 -> EqL l1 l2 -> Lcos lp1 l1 a -> Lcos lp2 l2 a.
Proof.
intros lp1 l1 lp2 l2 a HE1 HE2 [HQp [HQ [HA [A [B [C [HP [Hp [Hl Ha]]]]]]]]].
split; [apply (lg_eql_lg lp1); assumption|].
split; [apply (lg_eql_lg l1); assumption|split; [exact HA|]].
exists A, B, C; split; [exact HP|split; [apply HE1, Hp|split; [|exact Ha]]].
apply HE2, Hl.
Qed.

Global Instance lcos_morphism :
  Proper (EqL ==> EqL ==> eq ==> iff) Lcos.
Proof.
intros lp1 lp2 HE1 l1 l2 HE2 a b Hab; subst b; split; intro HL.
- apply (lcos_eql_lcos lp1 l1); assumption.
- apply (lcos_eql_lcos lp2 l2); [symmetry..|]; assumption.
Qed.

Lemma lcos_not_lg_null : forall lp l a, Lcos lp l a -> ~ Q_Cong_Null lp.
Proof.
intros lp l a HL.
destruct (lcos_lg_not_null lp l a HL) as [HNp _]; exact HNp.
Qed.

Lemma lcos_const_o : forall lp l a A B P,
  ~ collinear A B P -> ~ Q_CongA_Null_Acute a -> Q_Cong l -> Q_Cong lp ->
  Q_CongA_Acute a -> l A B -> Lcos lp l a ->
  exists C, sameSide A B C P /\ a A B C /\ lp B C.
Proof.
intros lp l a A B P HNC HN HQ HQp HA Hl HL.
destruct (anga_const_o a A B P HNC HN HA) as [C' [HC' HOS]].
assert (HNC' : ~ collinear A B C')
  by (destruct HOS as [D [[HNC1 _] _]]; Col).
assert (HBC' : B <> C') by (intro; subst; apply HNC'; Col).
destruct (ex_point_lg_out lp B C' HBC' HQp (lcos_not_lg_null lp l a HL))
  as [C [HC HO]].
exists C; split; [|split; [|exact HC]].
- apply (one_side_transitivity _ _ _ C'); [|exact HOS].
  apply one_side_symmetry, (out_one_side_1 _ _ _ _ B); [exact HNC'|Col|].
  apply l6_6, HO.
- apply (anga_out_anga a A B C'); [exact HA|exact HC'| |apply l6_6, HO].
  apply out_trivial; intro; subst; apply HNC; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_const1 : forall l lp a P,
  Lcos lp l a -> ~ Q_CongA_Null_Acute a ->
  exists A B C,
    ~ collinear A B P /\ sameSide A B C P /\ l A B /\ lp B C /\ a A B C.
Proof.
intros l lp a P HL HN.
assert (HL' := HL); destruct HL' as [HQp [HQ [HA _]]].
destruct (lcos_lg_not_null lp l a HL) as [HNp HNl].
lg_instance_not_col l P A B HAB HNC.
destruct (lcos_const_o lp l a A B P HNC HN HQ HQp HA HAB HL)
  as [C [HOS [Ha Hp]]].
exists A, B, C; split; [exact HNC|split; [exact HOS|split; [exact HAB|]]].
split; assumption.
Qed.

Lemma lcos_const : forall lp l a,
  Lcos lp l a -> exists A B C, lp A B /\ l B C /\ a A B C.
Proof.
intros lp l a [HQp [HQ [HA [A [B [C [HP [Hp [Hl Ha]]]]]]]]].
exists B, A, C; split; [apply lg_sym; assumption|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_lg_distincts : forall lp l a A B C,
  Lcos lp l a -> l A B -> lp B C -> a A B C -> A <> B /\ C <> B.
Proof.
intros lp l a A B C HL Hl Hp Ha.
destruct (lcos_lg_not_null lp l a HL) as [HNp HNl].
destruct HL as [HQp [HQ _]].
split; intro; subst.
- apply HNl; split; [exact HQ|eexists; eassumption].
- apply HNp; split; [exact HQp|eexists; eassumption].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_const_ab : forall lp l a B A,
  Lcos lp l a -> l A B -> exists C, lp B C /\ a A B C.
Proof.
intros lp l a B A HL Hl.
destruct (lcos_lg_not_null lp l a HL) as [HNp HNl].
destruct HL as [HQp [HQ [HA _]]].
assert (HAB : A <> B)
  by (intro; subst; apply HNl; split; [exact HQ|eexists; eassumption]).
destruct (anga_const a A B HA HAB) as [C' HC'].
destruct (anga_distinct a A B C' HA HC') as [_ HC'B].
destruct (ex_point_lg_out lp B C') as [C [HC HO]]; [auto|exact HQp|exact HNp|].
exists C; split; [exact HC|].
apply (anga_out_anga a A B C'); [exact HA|exact HC'|apply out_trivial; auto|].
apply l6_6, HO.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_const_a : forall lp l a B,
  Lcos lp l a -> exists A C, l A B /\ lp B C /\ a A B C.
Proof.
intros lp l a B HL.
assert (HQ : Q_Cong l) by (destruct HL as [_ [HQ _]]; exact HQ).
destruct (ex_point_lg l B HQ) as [A HA].
assert (Hl : l A B) by (apply lg_sym; assumption).
destruct (lcos_const_ab lp l a B A HL Hl) as [C [HC Ha]].
exists A, C; split; [exact Hl|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_const_cb : forall lp l a B C,
  Lcos lp l a -> lp B C -> exists A, l A B /\ a A B C.
Proof.
intros lp l a B C HL Hp.
destruct (lcos_lg_not_null lp l a HL) as [HNp HNl].
destruct HL as [HQp [HQ [HA _]]].
assert (HCB : C <> B)
  by (intro; subst; apply HNp; split; [exact HQp|eexists; eassumption]).
destruct (anga_const a C B HA HCB) as [A' HA'].
destruct (anga_distinct a C B A' HA HA') as [_ HA'B].
destruct (ex_point_lg_out l B A') as [A [Hl HO]]; [auto|exact HQ|exact HNl|].
exists A; split; [apply lg_sym; assumption|].
apply (anga_out_anga a A' B C); [exact HA|apply anga_sym; assumption| |].
- apply l6_6, HO.
- apply out_trivial; exact HCB.
Qed.

Lemma flat_not_acute : forall A B C,
  betweenNonStrict A B C -> ~ acute A B C.
Proof.
intros A B C HB HAc.
apply (acute_not_bet A B C HAc HB).
Qed.

Lemma acute_comp_not_acute : forall A B C D,
  betweenNonStrict A B C -> acute A B D -> ~ acute C B D.
Proof.
intros A B C D HB HAc1 HAc2.
destruct (acute_distincts C B D HAc2) as [HCB _].
apply (acute__not_obtuse C B D HAc2), (acute_bet__obtuse A); assumption.
Qed.

Lemma lcos_per : forall A B C lp l a,
  Q_CongA_Acute a -> Q_Cong l -> Q_Cong lp ->
  Lcos lp l a -> l A C -> lp A B -> a B A C -> rightAngle A B C.
Proof.
intros A B C lp l a HA HQ HQp [_ [_ [_ [A0 [B0 [C0 [HP [Hp [Hl Ha]]]]]]]]]
       Hl' Hp' Ha'.
destruct (eq_dec_points B C) as [|HBC]; [subst; apply l8_5|].
assert (HCA : congruentAngles B0 A0 C0 B A C)
  by (apply (anga_conga a); assumption).
assert (HC1 : congruent A0 C0 A C) by (apply (lg_cong l); assumption).
assert (HC2 : congruent A0 B0 A B) by (apply (lg_cong lp); assumption).
destruct (l11_49 B0 A0 C0 B A C HCA HC2 HC1) as [HC3 HCA'].
assert (HB0C0 : B0 <> C0)
  by (intro; subst; apply HBC; apply (cong_identity _ _ C0); Cong).
destruct (HCA' HB0C0) as [HCA'' _].
apply (l11_17 A0 B0 C0); [apply l8_2, HP|exact HCA''].
Qed.

Lemma is_null_anga_dec : forall a,
  Q_CongA_Acute a -> Q_CongA_Null_Acute a \/ ~ Q_CongA_Null_Acute a.
Proof.
intros a HA; assert (HA' := HA); destruct HA' as [A [B [C [HAc HE]]]].
destruct (out_dec B A C) as [HO|HNO].
- left; split; [exact HA|].
  intros A0 B0 C0 H; apply (l11_21_a A B C); [exact HO|apply HE, H].
- right; intros [_ HN]; apply HNO, HN, HE.
  destruct (acute_distincts A B C HAc); apply conga_refl; auto.
Qed.

(** 13.6 *)

Lemma l13_6_bis : forall lp l1 l2 a, Lcos lp l1 a -> Lcos lp l2 a -> EqL l1 l2.
Proof.
intros lp l1 l2 a HL1 HL2.
assert (HL1' := HL1); destruct HL1' as [HQp [HQ1 [HA HL1']]].
destruct HL1' as [A [B [C [HP [Hp [Hl Ha]]]]]].
assert (HL2' := HL2); destruct HL2' as [_ [HQ2 [_ HL2']]].
destruct HL2' as [A' [B' [C' [HP' [Hp' [Hl' Ha']]]]]].
destruct (is_null_anga_dec a HA) as [HN|HN].
- transitivity lp; [|symmetry]; apply (null_lcos_eql lp _ a); assumption.
- assert (HNC : ~ collinear B A C) by (apply (not_null_not_col a); assumption).
  destruct (anga_distinct a B A C HA Ha) as [HBA HCA].
  destruct (anga_distinct a B' A' C' HA Ha') as [HB'A' HC'A'].
  assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
  assert (HNC' : ~ collinear B' A' C')
    by (apply (not_null_not_col a); assumption).
  assert (HB'C' : B' <> C') by (intro; subst; apply HNC'; Col).
  assert (HC1 : congruent A B A' B') by (apply (lg_cong lp); assumption).
  assert (HCA1 : congruentAngles B A C B' A' C')
    by (apply (anga_conga a); assumption).
  assert (HCA2 : congruentAngles C B A C' B' A') by (apply l11_16; auto).
  destruct (l11_50_1 A B C A' B' C') as [HC2 _];
  [Col|exact HCA1|apply conga_comm, HCA2|exact HC1|].
  apply (all_eql A' C'); [split; [exact HQ1|]|split; assumption].
  apply (lg_cong_lg l1 A C); assumption.
Qed.

Lemma lcos_lg : forall a lp l A B C,
  Lcos lp l a -> rightAngle A B C -> a B A C -> l A C -> lp A B.
Proof.
intros a lp l A B C HL HP Ha Hl.
assert (HL' := HL); destruct HL' as [HQp [HQ [HA [A' [B' [C' HL']]]]]].
destruct HL' as [HP' [Hp' [Hl' Ha']]].
destruct (anga_distinct a B A C HA Ha) as [HBA HCA0].
destruct (eq_dec_points B C) as [|HBC].
  {
  subst C; apply (null_lcos_eql lp l a HL); [|exact Hl].
  apply (out_null_anga a B A B); [exact HA|exact Ha|apply out_trivial; auto].
  }
assert (HC : congruent A C A' C') by (apply (lg_cong l); assumption).
assert (HCA : congruentAngles B A C B' A' C')
  by (apply (anga_conga a); assumption).
assert (HNC : ~ collinear A B C) by (apply per_not_col; auto).
destruct (is_null_anga_dec a HA) as [[_ HN]|HN].
- exfalso; apply HNC; assert (HO := HN B A C Ha); apply out_col in HO; Col.
- destruct (conga_distinct _ _ _ _ _ _ HCA) as [_ [_ [_ [HB'A' HC'A']]]].
  assert (HB'C' : B' <> C').
    {
    intro; subst C'; apply HN; split; [exact HA|].
    intros A0 B0 C0 H0; apply (l11_21_a B' A' B'); [apply out_trivial; auto|].
    apply (anga_conga a); assumption.
    }
  assert (HCA2 : congruentAngles A B C A' B' C')
    by (apply l11_16; [Perp|auto|auto|Perp|auto|auto]).
  destruct (l11_50_2 C A B C' A' B') as [_ [HC2 _]];
  [Col|exact HCA2|apply conga_comm, HCA|Cong|].
  apply (lg_cong_lg lp A' B'); [exact HQp|exact Hp'|Cong].
Qed.

(** 13.7 *)

Lemma l13_7 : forall a b l la lb lab lba,
  Lcos la l a -> Lcos lb l b -> Lcos lab la b -> Lcos lba lb a ->
  EqL lab lba.
Proof.
intros a b l la lb lab lba HLa HLb HLab HLba.
assert (HLa' := HLa); destruct HLa' as [HQa [HQ [HA _]]].
assert (HLb' := HLb); destruct HLb' as [HQb [_ [HB _]]].
destruct (is_null_anga_dec a HA) as [HNa|HNa].
  {
  assert (HE1 : EqL lb lba) by (apply (null_lcos_eql lba lb a); assumption).
  assert (HE2 : EqL l la) by (apply (null_lcos_eql la l a); assumption).
  assert (HL : Lcos lab l b) by (rewrite HE2; exact HLab).
  rewrite <- (l13_6 b lb lab l HLb HL); exact HE1.
  }
destruct (is_null_anga_dec b HB) as [HNb|HNb].
  {
  assert (HE1 : EqL la lab) by (apply (null_lcos_eql lab la b); assumption).
  assert (HE2 : EqL l lb) by (apply (null_lcos_eql lb l b); assumption).
  assert (HL : Lcos lba l a) by (rewrite HE2; exact HLba).
  rewrite <- HE1; apply (l13_6 a la lba l HLa HL).
  }
destruct (lcos_const la l a HLa) as [C [A [B [Hla [Hl Ha]]]]].
destruct (anga_distinct a C A B HA Ha) as [HCA HBA].
assert (HNC : ~ collinear A B C).
  {
  intro HCol; apply HNa.
  destruct (anga_col_null a C A B HA Ha) as [_ HN]; [Col|exact HN].
  }
destruct (l10_2_existence B A C) as [P HP].
assert (HNC' : ~ collinear B A P)
  by (apply (osym_not_col _ _ C); [apply l10_4, HP|Col]).
assert (HlBA : l B A) by (apply lg_sym; assumption).
destruct (lcos_const_o lb l b B A P HNC' HNb HQ HQb HB HlBA HLb)
  as [D [HOS [Hb Hlb]]].
destruct (anga_distinct b B A D HB Hb) as [_ HDA].
assert (HTS : oppositeSides B A P C).
  {
  apply l10_14; [|auto|exact HP].
  intro; subst P; apply HNC; assert (HC := l10_8 B A C HP); Col.
  }
assert (HTS' : oppositeSides B A D C)
  by (apply (l9_8_2 _ _ P); [exact HTS|apply one_side_symmetry, HOS]).
assert (HP1 : rightAngle A C B)
  by (apply (lcos_per A C B la l a); [assumption..|apply lg_sym|];
      assumption).
assert (HP2 : rightAngle A D B)
  by (apply (lcos_per A D B lb l b);
      [assumption..|apply anga_sym; assumption]).
assert (HNC2 : ~ collinear C D A).
  {
  intro HCol.
  assert (HP3 : rightAngle B C D)
    by (apply (per_col B C A D); [auto|apply l8_2, HP1|Col]).
  assert (HP4 : rightAngle B D C)
    by (apply (per_col B D A C); [auto|apply l8_2, HP2|Col]).
  assert (HCD : C = D) by (apply (l8_7 B); assumption).
  subst D; destruct HTS' as [HNC3 [_ [T [HT HBT]]]].
  apply between_identity in HBT; subst T; apply HNC3; Col.
  }
destruct (l8_18_existence C D A HNC2) as [E [HE1 HE2]].
destruct (l13_2 A B C D E) as [HCong1 [HCong2 HBE]];
[apply l9_2, invert_two_sides, HTS'|apply l8_2, HP1|apply l8_2, HP2
|exact HE1|apply perp_sym, HE2|].
assert (HaDAE : a D A E)
  by (apply (anga_conga_anga a B A C);
      [exact HA|apply anga_sym; assumption|exact HCong1]).
assert (HbCAE : b C A E) by (apply (anga_conga_anga b B A D); assumption).
assert (HPer : forall X, collinear C D X -> rightAngle A E X).
  {
  intros X HX; destruct (eq_dec_points X E) as [|HXE]; [subst; apply l8_5|].
  apply l8_2, perp_per_1, (perp_col2 C D); Col.
  }
assert (Hlab : lab A E)
  by (apply (lcos_lg b lab la A E C HLab);
      [apply HPer; Col|apply anga_sym; assumption|apply lg_sym; assumption]).
assert (Hlba : lba A E)
  by (apply (lcos_lg a lba lb A E D HLba);
      [apply HPer; Col|apply anga_sym; assumption|exact Hlb]).
apply ex_eql; exists A, E; split; split;
[destruct HLab as [HQab _]; exact HQab|exact Hlab
|destruct HLba as [HQba _]; exact HQba|exact Hlba].
Qed.

Lemma perp_acute : forall A B C P,
  collinear A C P -> perpendicularAt P B P A C -> acute A B P.
Proof.
intros A B C P HC HP.
assert (HBP : B <> P) by (destruct HP as [HBP _]; exact HBP).
destruct (eq_dec_points A P) as [|HAP];
[subst; apply out__acute, out_trivial; auto|].
destruct HP as [_ [_ [_ [_ HR]]]].
destruct (l11_43 P A B) as [_ HAc]; [auto|auto|left; apply l8_2, HR; Col|].
apply acute_sym, HAc.
Qed.

Lemma null_lcos : forall l a,
  Q_Cong l -> ~ Q_Cong_Null l -> Q_CongA_Null_Acute a -> Lcos l l a.
Proof.
intros l a HQ HN [HA HNull].
destruct (ex_points_anga a HA) as [A [B [C HABC]]].
assert (HO : onRay B A C) by (apply HNull, HABC).
assert (HBA : B <> A) by (destruct HO as [HAB _]; auto).
destruct (ex_point_lg_out l B A HBA HQ HN) as [P [HP HO']].
split; [exact HQ|split; [exact HQ|split; [exact HA|]]].
exists B, P, P; split; [Perp|split; [exact HP|split; [exact HP|]]].
apply (anga_out_anga a A B C); [exact HA|exact HABC|apply l6_6, HO'|].
apply (l6_7 _ _ A); [apply l6_6, HO|apply l6_6, HO'].
Qed.

Lemma lcos_exists : forall l a,
  Q_CongA_Acute a -> Q_Cong l -> ~ Q_Cong_Null l -> exists lp, Lcos lp l a.
Proof.
intros l a HA HQ HN.
lg_instance l A B HAB.
destruct (is_null_anga_dec a HA) as [HNull|HNull];
[exists l; apply null_lcos; assumption|].
assert (HAB' : A <> B)
  by (intro; subst B; apply HN; split; [exact HQ|exists A; exact HAB]).
destruct (anga_const a A B HA HAB') as [C HC].
assert (HNC : ~ collinear B C A).
  {
  intro HCol; destruct (anga_col_null a A B C HA HC) as [_ HNull'];
  [Col|contradiction].
  }
destruct (l8_18_existence B C A HNC) as [P [HP1 HP2]].
destruct (lg_exists B P) as [lp [HQp HBP]].
assert (HAc : acute A B C).
  {
  destruct HA as [A' [B' [C' [HAc' HE]]]].
  apply (acute_lea_acute _ _ _ A' B' C'); [exact HAc'|].
  apply conga__lea, conga_sym, HE, HC.
  }
assert (HBP' : B <> P).
  {
  intro; subst P; apply (acute_not_per A B C HAc).
  apply perp_in_per, perp_in_comm, perp_perp_in, perp_sym; Perp.
  }
exists lp; split; [exact HQp|split; [exact HQ|split; [exact HA|]]].
exists B, P, A; split; [|split; [exact HBP|]].
- apply perp_in_per, perp_in_comm, perp_perp_in, perp_sym, (perp_col _ C);
  [auto|Perp|Col].
- split; [apply (lg_sym l); assumption|].
  apply (anga_sym a); [exact HA|].
  apply (anga_out_anga a A B C); [exact HA|exact HC|apply out_trivial; auto|].
  apply (perp_acute_out _ _ A); [apply acute_sym, HAc|Perp|Col].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_eqa_lcos : forall lp l a b, Lcos lp l a -> EqA a b -> Lcos lp l b.
Proof.
intros lp l a b [HQp [HQ [HA [A [B [C [HP [Hp [Hl Ha]]]]]]]]] HE.
split; [exact HQp|split; [exact HQ|split]].
- apply (eqA_preserves_anga a b); [exact HA| |exact HE].
  apply (eqA_preserves_ang a); [apply anga_is_ang, HA|exact HE].
- exists A, B, C; split; [exact HP|split; [exact Hp|split; [exact Hl|]]].
  apply HE, Ha.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_eq_refl : forall la a,
  Q_Cong la -> ~ Q_Cong_Null la -> Q_CongA_Acute a -> Eq_Lcos la a la a.
Proof.
intros la a HQ HN HA.
destruct (lcos_exists la a HA HQ HN) as [lp HL].
exists lp; split; assumption.
Qed.

Lemma lcos_eq_sym : forall la a lb b, Eq_Lcos la a lb b -> Eq_Lcos lb b la a.
Proof.
intros la a lb b [lp [H1 H2]].
exists lp; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_eq_trans : forall la a lb b lc c,
  Eq_Lcos la a lb b -> Eq_Lcos lb b lc c -> Eq_Lcos la a lc c.
Proof.
intros la a lb b lc c [lab [H1 H2]] [lbc [H3 H4]].
exists lbc; split; [|exact H4].
rewrite <- (l13_6 b lab lbc lb H2 H3); exact H1.
Qed.

Lemma lcos2_comm : forall lp l a b, Lcos2 lp l a b -> Lcos2 lp l b a.
Proof.
intros lp l a b [la [HLa HLab]].
destruct (lcos_lg_not_null la l a HLa) as [_ HN].
assert (HLa' := HLa); destruct HLa' as [_ [HQ [HA _]]].
assert (HLab' := HLab); destruct HLab' as [_ [_ [HB _]]].
destruct (lcos_exists l b HB HQ HN) as [lb HLb].
assert (HLb' := HLb); destruct HLb' as [HQb _].
destruct (lcos_exists lb a HA HQb (lcos_not_lg_null lb l b HLb)) as [lp' HLp'].
exists lb; split; [exact HLb|].
rewrite (l13_7 a b l la lb lp lp' HLa HLb HLab HLp'); exact HLp'.
Qed.

Lemma lcos2_exists' : forall l a b,
  Q_Cong l -> ~ Q_Cong_Null l -> Q_CongA_Acute a -> Q_CongA_Acute b ->
  exists la lab, Lcos la l a /\ Lcos lab la b.
Proof.
intros l a b HQ HN HA HB.
destruct (lcos_exists l a HA HQ HN) as [la HLa].
assert (HQa : Q_Cong la) by (destruct HLa as [HQa _]; exact HQa).
destruct (lcos_exists la b HB HQa (lcos_not_lg_null la l a HLa))
  as [lab HLab].
exists la, lab; split; assumption.
Qed.

Lemma lcos2_exists : forall l a b,
  Q_Cong l -> ~ Q_Cong_Null l -> Q_CongA_Acute a -> Q_CongA_Acute b ->
  exists lp, Lcos2 lp l a b.
Proof.
intros l a b HQ HN HA HB.
destruct (lcos2_exists' l a b HQ HN HA HB) as [la [lab [H1 H2]]].
exists lab, la; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos2_eq_refl : forall l a b,
  Q_Cong l -> ~ Q_Cong_Null l -> Q_CongA_Acute a -> Q_CongA_Acute b ->
  Eq_Lcos2 l a b l a b.
Proof.
intros l a b HQ HN HA HB.
destruct (lcos2_exists l a b HQ HN HA HB) as [lab H].
exists lab; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos2_eq_sym : forall l1 a b l2 c d,
  Eq_Lcos2 l1 a b l2 c d -> Eq_Lcos2 l2 c d l1 a b.
Proof.
intros l1 a b l2 c d [lp [H1 H2]].
exists lp; split; assumption.
Qed.

Lemma lcos2_uniqueness : forall l l1 l2 a b,
  Lcos2 l1 l a b -> Lcos2 l2 l a b -> EqL l1 l2.
Proof.
intros l l1 l2 a b [la [H1 H2]] [lb [H3 H4]].
assert (HE : EqL la lb) by (apply (l13_6 a _ _ l); assumption).
rewrite <- HE in H4; apply (l13_6 b _ _ la); assumption.
Qed.

Lemma lcos2_eql_lcos2 : forall lla llb la lb a b,
  Lcos2 la lla a b -> EqL lla llb -> EqL la lb -> Lcos2 lb llb a b.
Proof.
intros lla llb la lb a b [l [H1 H2]] HE1 HE2.
exists l; split; [rewrite <- HE1; exact H1|rewrite <- HE2; exact H2].
Qed.

Lemma lcos2_lg_anga : forall lp l a b,
  Lcos2 lp l a b ->
  Lcos2 lp l a b /\ Q_Cong lp /\ Q_Cong l /\
  Q_CongA_Acute a /\ Q_CongA_Acute b.
Proof.
intros lp l a b HL.
split; [exact HL|].
destruct HL as [la [[_ [HQ [HA _]]] [HQp [_ [HB _]]]]].
split; [exact HQp|split; [exact HQ|split; assumption]].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos2_eq_trans : forall l1 a b l2 c d l3 e f,
  Eq_Lcos2 l1 a b l2 c d -> Eq_Lcos2 l2 c d l3 e f -> Eq_Lcos2 l1 a b l3 e f.
Proof.
intros l1 a b l2 c d l3 e f [lp [H1 H2]] [lq [H3 H4]].
exists lp; split; [exact H1|].
apply (lcos2_eql_lcos2 l3 l3 lq lp e f); [exact H4|reflexivity|].
symmetry; apply (lcos2_uniqueness l2 _ _ c d); assumption.
Qed.

Lemma lcos_eq_lcos2_eq : forall la lb a b c,
  Q_CongA_Acute c -> Eq_Lcos la a lb b -> Eq_Lcos2 la a c lb b c.
Proof.
intros la lb a b c HC [lp [H1 H2]].
assert (HQp : Q_Cong lp) by (destruct H1 as [HQp _]; exact HQp).
destruct (lcos_exists lp c HC HQp (lcos_not_lg_null lp la a H1)) as [lq HLq].
exists lq; split; exists lp; split; assumption.
Qed.

Lemma lcos2_lg_not_null : forall lp l a b,
  Lcos2 lp l a b -> ~ Q_Cong_Null l /\ ~ Q_Cong_Null lp.
Proof.
intros lp l a b [la [H1 H2]].
destruct (lcos_lg_not_null _ _ _ H1) as [_ HN].
destruct (lcos_lg_not_null _ _ _ H2) as [HNp _].
split; assumption.
Qed.

Lemma lcos3_lcos_1_2 : forall lp l a b c,
  Lcos3 lp l a b c <-> exists la, Lcos la l a /\ Lcos2 lp la b c.
Proof.
intros lp l a b c; split.
- intros [la [lab [H1 [H2 H3]]]].
  exists la; split; [exact H1|exists lab; split; assumption].
- intros [la [H1 [lab [H2 H3]]]].
  exists la, lab; split; [exact H1|split; assumption].
Qed.

Lemma lcos3_lcos_2_1 : forall lp l a b c,
  Lcos3 lp l a b c <-> exists lab, Lcos2 lab l a b /\ Lcos lp lab c.
Proof.
intros lp l a b c; split.
- intros [la [lab [H1 [H2 H3]]]].
  exists lab; split; [exists la; split; assumption|exact H3].
- intros [lab [[la [H1 H2]] H3]].
  exists la, lab; split; [exact H1|split; assumption].
Qed.

Lemma lcos3_permut3 : forall lp l a b c, Lcos3 lp l a b c -> Lcos3 lp l b a c.
Proof.
intros lp l a b c HL.
apply lcos3_lcos_2_1 in HL; destruct HL as [lab [H1 H2]].
apply lcos3_lcos_2_1; exists lab; split; [apply lcos2_comm, H1|exact H2].
Qed.

Lemma lcos3_permut1 : forall lp l a b c, Lcos3 lp l a b c -> Lcos3 lp l a c b.
Proof.
intros lp l a b c HL.
apply lcos3_lcos_1_2 in HL; destruct HL as [la [H1 H2]].
apply lcos3_lcos_1_2; exists la; split; [exact H1|apply lcos2_comm, H2].
Qed.

Lemma lcos3_permut2 : forall lp l a b c, Lcos3 lp l a b c -> Lcos3 lp l c b a.
Proof.
intros lp l a b c HL.
apply lcos3_permut3, lcos3_permut1, lcos3_permut3, HL.
Qed.

Lemma lcos3_exists : forall l a b c,
  Q_Cong l -> ~ Q_Cong_Null l ->
  Q_CongA_Acute a -> Q_CongA_Acute b -> Q_CongA_Acute c ->
  exists lp, Lcos3 lp l a b c.
Proof.
intros l a b c HQ HN HA HB HC.
destruct (lcos2_exists' l a b HQ HN HA HB) as [la [lab [H1 H2]]].
assert (HQab : Q_Cong lab) by (destruct H2 as [HQab _]; exact HQab).
destruct (lcos_exists lab c HC HQab (lcos_not_lg_null lab la b H2))
  as [lp H3].
exists lp, la, lab; split; [exact H1|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos3_eq_refl : forall l a b c,
  Q_Cong l -> ~ Q_Cong_Null l ->
  Q_CongA_Acute a -> Q_CongA_Acute b -> Q_CongA_Acute c ->
  Eq_Lcos3 l a b c l a b c.
Proof.
intros l a b c HQ HN HA HB HC.
destruct (lcos3_exists l a b c HQ HN HA HB HC) as [lp H].
exists lp; split; assumption.
Qed.

Lemma lcos3_eq_sym : forall l1 a b c l2 d e f,
  Eq_Lcos3 l1 a b c l2 d e f -> Eq_Lcos3 l2 d e f l1 a b c.
Proof.
intros l1 a b c l2 d e f [lp [H1 H2]].
exists lp; split; assumption.
Qed.

Lemma lcos3_uniqueness : forall l l1 l2 a b c,
  Lcos3 l1 l a b c -> Lcos3 l2 l a b c -> EqL l1 l2.
Proof.
intros l l1 l2 a b c [la [lab [H1 [H2 H3]]]] [la' [lab' [H4 [H5 H6]]]].
assert (HE1 : EqL la la') by (apply (l13_6 a _ _ l); assumption).
rewrite <- HE1 in H5.
assert (HE2 : EqL lab lab') by (apply (l13_6 b _ _ la); assumption).
rewrite <- HE2 in H6.
apply (l13_6 c _ _ lab); assumption.
Qed.

Lemma lcos3_eql_lcos3 : forall lla llb la lb a b c,
  Lcos3 la lla a b c -> EqL lla llb -> EqL la lb -> Lcos3 lb llb a b c.
Proof.
intros lla llb la lb a b c [lpa [lpab [H1 [H2 H3]]]] HE1 HE2.
exists lpa, lpab; split; [rewrite <- HE1; exact H1|].
split; [exact H2|rewrite <- HE2; exact H3].
Qed.

Lemma lcos3_lg_anga : forall lp l a b c,
  Lcos3 lp l a b c ->
  Lcos3 lp l a b c /\ Q_Cong lp /\ Q_Cong l /\
  Q_CongA_Acute a /\ Q_CongA_Acute b /\ Q_CongA_Acute c.
Proof.
intros lp l a b c HL.
split; [exact HL|].
destruct HL as [la [lab [[_ [HQ [HA _]]] [[_ [_ [HB _]]] [HQp [_ [HC _]]]]]]].
split; [exact HQp|split; [exact HQ|split; [exact HA|split; assumption]]].
Qed.

(* Unused in GeoCoq. *)
Lemma lcos3_lg_not_null : forall lp l a b c,
  Lcos3 lp l a b c -> ~ Q_Cong_Null l /\ ~ Q_Cong_Null lp.
Proof.
intros lp l a b c [la [lab [H1 [_ H3]]]].
destruct (lcos_lg_not_null _ _ _ H1) as [_ HN].
destruct (lcos_lg_not_null _ _ _ H3) as [HNp _].
split; assumption.
Qed.

Lemma lcos3_eq_trans : forall l1 a b c l2 d e f l3 g h i,
  Eq_Lcos3 l1 a b c l2 d e f -> Eq_Lcos3 l2 d e f l3 g h i ->
  Eq_Lcos3 l1 a b c l3 g h i.
Proof.
intros l1 a b c l2 d e f l3 g h i [lp [H1 H2]] [lq [H3 H4]].
exists lp; split; [exact H1|].
apply (lcos3_eql_lcos3 l3 l3 lq lp g h i); [exact H4|reflexivity|].
symmetry; apply (lcos3_uniqueness l2 _ _ d e f); assumption.
Qed.

Lemma lcos_eq_lcos3_eq : forall la lb a b c d,
  Q_CongA_Acute c -> Q_CongA_Acute d -> Eq_Lcos la a lb b ->
  Eq_Lcos3 la a c d lb b c d.
Proof.
intros la lb a b c d HC HD [lp [H1 H2]].
assert (HQp : Q_Cong lp) by (destruct H1 as [HQp _]; exact HQp).
destruct (lcos2_exists lp c d HQp (lcos_not_lg_null lp la a H1) HC HD)
  as [lm [lq [H3 H4]]].
exists lm; split; exists lp, lq; split; [exact H1|split; assumption
                                       |exact H2|split; assumption].
Qed.

Lemma lcos2_eq_lcos3_eq : forall la lb a b c d e,
  Q_CongA_Acute e -> Eq_Lcos2 la a b lb c d -> Eq_Lcos3 la a b e lb c d e.
Proof.
intros la lb a b c d e HE [lp [H1 H2]].
destruct (lcos2_lg_not_null lp la a b H1) as [_ HNp].
destruct (lcos2_lg_anga lp la a b H1) as [_ [HQp _]].
destruct (lcos_exists lp e HE HQp HNp) as [lq H3].
exists lq; split; apply lcos3_lcos_2_1; exists lp; split; assumption.
Qed.

End Cosinus.