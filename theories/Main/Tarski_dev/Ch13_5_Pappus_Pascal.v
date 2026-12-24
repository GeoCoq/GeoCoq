(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Tarski_dev.Ch13_4_cos.
Require Export GeoCoq.Main.Annexes.project.

Section Pappus_Pascal.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma l13_10_aux1 : forall O X Y P Q lx ly lp lq,
  collinear O X Y -> collinear O P Q -> X <> O -> Y <> O -> P <> O -> Q <> O ->
  rightAngle O P X -> rightAngle O Q Y ->
  Q_Cong lx -> Q_Cong ly -> Q_Cong lp -> Q_Cong lq ->
  lx O X -> ly O Y -> lp O P -> lq O Q ->
  exists a, Q_CongA_Acute a /\ a X O P /\ Lcos lp lx a /\ Lcos lq ly a.
Proof.
intros O X Y P Q lx ly lp lq HC1 HC2 HXO HYO HPO HQO HP1 HP2
       HQx HQy HQp HQq Hx Hy Hp Hq.
destruct (anga_exists X O P) as [a [HA Ha]]; [auto|auto| |].
  {
  destruct (eq_dec_points X P) as [|HXP]; [subst; apply acute_trivial; auto|].
  apply acute_sym, (l11_43 P O X); auto.
  }
assert (HCA : congruentAngles X O P Y O Q).
  {
  destruct (or_bet_out X O Y) as [HB|[HOut|HNC]]; [| |exfalso; apply HNC; Col].
  - apply (l11_14 X O P Y Q); [assumption|auto|auto| |auto|auto].
    apply (per13_preserves_bet X O Y P Q); Col.
  - apply out2__conga; [apply l6_6, HOut|].
    apply l6_6, (l13_8 O X Y P Q); Perp.
  }
exists a; split; [exact HA|split; [exact Ha|split]].
- split; [exact HQp|split; [exact HQx|split; [exact HA|]]].
  exists O, P, X; split; [Perp|split; [exact Hp|split; [exact Hx|]]].
  apply anga_sym; assumption.
- split; [exact HQq|split; [exact HQy|split; [exact HA|]]].
  exists O, Q, Y; split; [Perp|split; [exact Hq|split; [exact Hy|]]].
  apply anga_sym; [exact HA|]; apply (anga_conga_anga a X O P); assumption.
Qed.

Lemma lcos3_lcos2 : forall l1 l2 a b c d n,
  Eq_Lcos3 l1 a b n l2 c d n -> Eq_Lcos2 l1 a b l2 c d.
Proof.
intros l1 l2 a b c d n [lp [H1 H2]].
apply lcos3_lcos_2_1 in H1; destruct H1 as [ll1 [H1 H3]].
apply lcos3_lcos_2_1 in H2; destruct H2 as [ll2 [H2 H4]].
exists ll1; split; [exact H1|].
apply (lcos2_eql_lcos2 l2 l2 ll2 ll1 c d); [exact H2|reflexivity|].
symmetry; apply (l13_6_bis lp _ _ n); assumption.
Qed.

Lemma lcos2_lcos : forall l1 l2 a b c,
  Eq_Lcos2 l1 a c l2 b c -> Eq_Lcos l1 a l2 b.
Proof.
intros l1 l2 a b c [lp [[lx [H1 H2]] [ly [H3 H4]]]].
exists lx; split; [exact H1|].
rewrite (l13_6_bis lp lx ly c H2 H4); exact H3.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_per_anga : forall O A P la lp a,
  Lcos lp la a -> la O A -> lp O P -> rightAngle A P O -> a A O P.
Proof.
intros O A P la lp a HL Ha Hp HP.
assert (HL' := HL); destruct HL' as [HQp [HQa [HA HL']]].
destruct HL' as [O' [P' [A' [HP' [Hp' [Ha' Hang]]]]]].
assert (HC1 : congruent O A O' A') by (apply (lg_cong la); assumption).
assert (HC2 : congruent O P O' P') by (apply (lg_cong lp); assumption).
destruct (lcos_lg_not_null lp la a HL) as [HNp _].
assert (HOP : O <> P)
  by (intro; subst; apply HNp; split; [exact HQp|eexists; eassumption]).
assert (HO'P' : O' <> P')
  by (intro; subst; apply HNp; split; [exact HQp|eexists; eassumption]).
destruct (eq_dec_points A P) as [|HAP].
- subst P.
  assert (HA'P' : A' = P').
    {
    destruct (eq_dec_points A' P') as [|HA'P']; [assumption|exfalso].
    destruct (per_lt A' P' O') as [_ [_ HNC]]; [auto|auto|exact HP'|].
    apply HNC, (cong_transitivity _ _ O A); Cong.
    }
  subst A'; apply (is_null_all a A O); [auto|].
  apply (out_null_anga a P' O' P');
  [exact HA|exact Hang|apply out_trivial; auto].
- assert (HA'P' : A' <> P').
    {
    intro; subst A'.
    destruct (per_lt A P O) as [_ [_ HNC]]; [auto|auto|exact HP|].
    apply HNC, (cong_transitivity _ _ O' P'); Cong.
    }
  destruct (cong2_per2__cong_conga2 A P O A' P' O') as [_ [_ HCA]];
  [auto|auto|exact HP|exact HP'|Cong|Cong|].
  apply (anga_conga_anga a A' O' P'); [exact HA|apply anga_sym; assumption|].
  apply conga_sym, conga_comm, HCA.
Qed.

(* Unused in GeoCoq. *)
Lemma lcos_lcos_cop__col : forall la lb lp a b O A B P,
  Lcos lp la a -> Lcos lp lb b -> la O A -> lb O B -> lp O P ->
  a A O P -> b B O P -> Coplanar O A B P -> collinear A B P.
Proof.
intros la lb lp a b O A B P HLa HLb Ha Hb Hp HaA HbB HCop.
assert (HLa' := HLa); destruct HLa' as [HQp [HQa [HA _]]].
assert (HLb' := HLb); destruct HLb' as [_ [HQb [HB _]]].
assert (HPer1 : rightAngle O P A)
  by (apply (lcos_per O P A lp la a);
      [assumption..|apply anga_sym; assumption]).
assert (HPer2 : rightAngle O P B)
  by (apply (lcos_per O P B lp lb b);
      [assumption..|apply anga_sym; assumption]).
destruct (lcos_lg_not_null lp la a HLa) as [HNp _].
assert (HOP : O <> P)
  by (intro; subst; apply HNp; split; [exact HQp|eexists; eassumption]).
apply (cop_per2__col O); [Cop|exact HOP|Perp|Perp].
Qed.

Lemma col3_out_iff : forall O A B C,
  A <> O -> B <> O -> C <> O -> collinear O A B -> collinear O A C ->
  (onRay O A B <-> (onRay O C A <-> onRay O C B)).
Proof.
intros O A B C HAO HBO HCO HC1 HC2.
destruct (or_bet_out C O A) as [HB|[HOut|HNC]]; [| |exfalso; apply HNC; Col].
- rewrite <- (l6_2 A B C O); auto; [|Between].
  assert (HNOut : ~ onRay O C A) by (intro HOut; apply (l6_4_1 C A O HOut), HB).
  split; intro HB'.
  + split; intro HOut; [contradiction|exfalso].
    apply (l6_4_1 C B O HOut); Between.
  + apply not_out_bet; [ColR|].
    intro HOut; apply HNOut, HB', l6_6, HOut.
- split; intro HOut'.
  + split; intro; [apply (l6_7 _ _ A)|]; assumption.
  + apply (l6_7 _ _ C); [apply l6_6|apply HOut']; assumption.
Qed.

Lemma col2_out_iff__conga : forall O A B C D,
  A <> O -> B <> O -> C <> O -> D <> O -> collinear O A B -> collinear O C D ->
  (onRay O A B <-> onRay O C D) -> congruentAngles A O C B O D.
Proof.
intros O A B C D HAO HBO HCO HDO HC1 HC2 HE.
destruct (or_bet_out A O B) as [HB|[HOut|HNC]]; [| |exfalso; apply HNC; Col].
- apply (l11_14 A O C B D); [assumption|auto|auto| |auto|auto].
  apply not_out_bet; [Col|intro HOut].
  apply (l6_4_1 A B O); [apply HE, HOut|exact HB].
- apply out2__conga; apply l6_6; [|apply HE]; assumption.
Qed.

Lemma l13_10_aux3 : forall A B C A' B' C' O,
  ~ collinear O A A' -> B <> O -> C <> O ->
  collinear O A B -> collinear O B C -> B' <> O -> C' <> O ->
  collinear O A' B' -> collinear O B' C' ->
  perpendicular2 B C' C B' O -> perpendicular2 C A' A C' O ->
  (onRay O A B <-> onRay O A' B').
Proof.
intros A B C A' B' C' O HNC HBO HCO HC1 HC2 HB'O HC'O HC3 HC4 HP1 HP2.
assert (HAO : A <> O) by (intro; subst; apply HNC; Col).
assert (HA'O : A' <> O) by (intro; subst; apply HNC; Col).
assert (HE1 : onRay O C A <-> onRay O C' A').
  {
  rewrite (perp2_out_iff O C A A' C');
  [split; apply l6_6|ColR|ColR|..|exact HP2];
  intro; apply HNC; ColR.
  }
assert (HE2 : onRay O C B <-> onRay O C' B').
  {
  rewrite <- (perp2_out_iff O B C C' B');
  [split; apply l6_6|Col|Col|..|exact HP1];
  intro; apply HNC; ColR.
  }
rewrite (col3_out_iff O A B C), (col3_out_iff O A' B' C'), HE1, HE2;
[tauto|first [assumption|ColR]..].
Qed.

Lemma cop_per2__perp : forall A B X Y,
  A <> B -> X <> Y -> (B <> X \/ B <> Y) -> Coplanar A B X Y ->
  rightAngle A B X -> rightAngle A B Y -> perpendicular A B X Y.
Proof.
intros A B X Y HAB HXY [HBX|HBY] HCop HP1 HP2.
- assert (HC : collinear X Y B)
    by (apply (cop_per2__col A); [Cop|exact HAB|Perp|Perp]).
  apply perp_sym, (perp_col _ B); [exact HXY| |Col].
  apply perp_left_comm, perp_sym, per_perp; auto.
- assert (HC : collinear X Y B)
    by (apply (cop_per2__col A); [Cop|exact HAB|Perp|Perp]).
  apply perp_sym, perp_left_comm, (perp_col _ B); [auto| |Col].
  apply perp_left_comm, perp_sym, per_perp; auto.
Qed.

Lemma l13_10 : forall A B C A' B' C' O,
  ~ collinear O A A' -> B <> O -> C <> O ->
  collinear O A B -> collinear O B C ->
  B' <> O -> C' <> O ->
  collinear O A' B' -> collinear O B' C' ->
  perpendicular2 B C' C B' O -> perpendicular2 C A' A C' O ->
  perpendicular2 A B' B A' O.
Proof.
intros A B C A' B' C' O HNC HBO HCO HCol1 HCol2 HB'O HC'O HCol3 HCol4 HP1 HP2.
assert (HAO : A <> O) by (intro; subst; apply HNC; Col).
assert (HA'O : A' <> O) by (intro; subst; apply HNC; Col).
assert (HCol5 : collinear O A C) by ColR.
assert (HCol6 : collinear O A' C') by ColR.
destruct (perp2_perp_in B C' C B' O HP1)
  as [L [L' [HL1 [HL2 [HL3 [HL4 HL5]]]]]];
  [split; intro; apply HNC; ColR|].
destruct (perp2_perp_in C A' A C' O HP2)
  as [M [M' [HM1 [HM2 [HM3 [HM4 HM5]]]]]];
  [split; intro; apply HNC; ColR|].
destruct (l8_18_existence A B' O) as [N [HN1 HN2]]; [intro; apply HNC; ColR|].
assert (HON : O <> N) by (apply perp_distinct in HN2; tauto).
exists O, N; repeat split; [Col|Perp|].
destruct (lg_exists O A) as [la [HQa Ha]].
destruct (lg_exists O B) as [lb [HQb Hb]].
destruct (lg_exists O C) as [lc [HQc Hc]].
destruct (lg_exists O A') as [la' [HQa' Ha']].
destruct (lg_exists O B') as [lb' [HQb' Hb']].
destruct (lg_exists O C') as [lc' [HQc' Hc']].
destruct (lg_exists O L) as [ll [HQl Hl]].
destruct (lg_exists O L') as [ll' [HQl' Hl']].
destruct (lg_exists O M) as [lm [HQm Hm]].
destruct (lg_exists O M') as [lm' [HQm' Hm']].
destruct (lg_exists O N) as [ln [HQn Hn]].
assert (HPerN : forall X, collinear A B' X -> rightAngle O N X).
  {
  intros X HX; destruct (eq_dec_points X N) as [|HXN]; [subst; apply l8_5|].
  apply l8_2, perp_per_1, (perp_col2 A B'); Col.
  }
destruct (perp_in_distinct L O L B C' HL4) as [HOL _].
destruct (perp_in_distinct L' O L' C B' HL5) as [HOL' _].
destruct (perp_in_distinct M O M C A' HM4) as [HOM _].
destruct (perp_in_distinct M' O M' A C' HM5) as [HOM' _].
destruct (l13_10_aux1 O B C L L' lb lc ll ll') as [l' [HAl' [_ [Hl'1 Hl'2]]]];
  try solve [auto|Col|eauto using perp_in_per_1].
destruct (l13_10_aux1 O C' B' L L' lc' lb' ll ll') as [l [HAl [_ [Hl1 Hl2]]]];
  try solve [auto|Col|eauto using perp_in_per_2].
destruct (l13_10_aux1 O C A M M' lc la lm lm') as [m' [HAm' [_ [Hm'1 Hm'2]]]];
  try solve [auto|Col|eauto using perp_in_per_1].
destruct (l13_10_aux1 O A' C' M M' la' lc' lm lm') as [m [HAm [_ [Hm1 Hm2]]]];
  try solve [auto|Col|eauto using perp_in_per_2].
destruct (l13_10_aux1 O A A N N la la ln ln) as [n' [HAn' [Hn'2 [Hn'1 _]]]];
  try solve [auto|Col].
destruct (l13_10_aux1 O B' B' N N lb' lb' ln ln) as [n [HAn [Hn2 [Hn1 _]]]];
  try solve [auto|Col].
assert (HE1 : Eq_Lcos lc l' lb' l) by (exists ll'; split; assumption).
assert (HE2 : Eq_Lcos lb l' lc' l) by (exists ll; split; assumption).
assert (HE3 : Eq_Lcos lc m' la' m) by (exists lm; split; assumption).
assert (HE4 : Eq_Lcos la m' lc' m) by (exists lm'; split; assumption).
assert (HE5 : Eq_Lcos la n' lb' n) by (exists ln; split; assumption).
assert (Hp : forall l1 a b c l2 d e f,
               Eq_Lcos3 l1 a b c l2 d e f -> Eq_Lcos3 l1 a b c l2 f d e)
  by (intros ? ? ? ? ? ? ? ? [lp [? ?]]; exists lp;
      split; [|apply lcos3_permut1, lcos3_permut2]; assumption).
assert (HE6 : Eq_Lcos3 lb l' n' m lc' m l n')
  by (apply Hp, lcos2_eq_lcos3_eq, lcos_eq_lcos2_eq; assumption).
assert (HE7 : Eq_Lcos3 lb l' n' m la n' m' l).
  {
  apply Hp, (lcos3_eq_trans _ _ _ _ lc' m l n'); [assumption|].
  apply lcos3_eq_sym, lcos_eq_lcos3_eq; assumption.
  }
assert (HE8 : Eq_Lcos3 lb l' n' m lb' l n m')
  by (apply Hp, (lcos3_eq_trans _ _ _ _ la n' m' l);
      [|apply lcos_eq_lcos3_eq]; assumption).
assert (HE9 : Eq_Lcos3 lb l' n' m lc m' l' n).
  {
  apply Hp, (lcos3_eq_trans _ _ _ _ lb' l n m'); [assumption|].
  apply lcos_eq_lcos3_eq, lcos_eq_sym; assumption.
  }
assert (HE10 : Eq_Lcos3 lb l' n' m la' n l' m).
  {
  destruct (lcos3_eq_trans lb l' n' m lc m' l' n la' m l' n)
    as [lp [Hlp1 Hlp2]];
    [assumption|apply lcos3_eq_sym, lcos_eq_lcos3_eq, lcos_eq_sym; assumption|].
  exists lp; split; [|apply lcos3_permut2]; assumption.
  }
apply (lcos3_lcos2 _ _ _ _ _ _ m) in HE10.
destruct HE10 as [lp [Hlp1 Hlp2]].
destruct (lcos2_lcos lb la' n' n l') as [ln' [Hln'1 Hln'2]];
  [exists lp; split; [apply lcos2_comm|]; assumption|].
apply lcos_lg_anga in Hln'1; destruct Hln'1 as [Hln'1 [_ [HQln' _]]].
assert (HNull : ~ Q_Cong_Null ln')
  by (apply (lcos_lg_not_null ln' lb n'); assumption).
assert (HN' : exists N', ln' O N' /\ O <> N' /\ collinear O N N' /\
                (onRay O A B <-> onRay O N N')).
  {
  destruct (or_bet_out A O B) as [HB|[HOut|HNC']];
  [| |exfalso; apply HNC'; Col].
  - destruct (ex_point_lg_bet ln' N O HQln') as [N' [HN' HB']].
    exists N'; split; [assumption|split; [|split; [Col|]]].
    + intro; subst N'; apply HNull; split; [assumption|exists O; assumption].
    + split; intro HOut; exfalso;
      [apply (l6_4_1 A B O HOut)|apply (l6_4_1 N N' O HOut)]; Between.
  - destruct (ex_point_lg_out ln' O N HON HQln' HNull) as [N' [HN' HOut']].
    exists N'; split; [assumption|split; [|split; [Col|]]].
    + destruct HOut' as [HN'O _]; auto.
    + split; intro; [apply l6_6|]; assumption.
  }
destruct HN' as [N' [HN' [HON' [HColN' HE]]]].
assert (HBA' : B <> A') by (intro; subst; apply HNC; ColR).
apply (perp_col2 O N'); [|auto|Col|Col].
apply cop_per2__perp; auto.
- destruct (eq_dec_points N' B); [right; subst; auto|left; auto].
- assert (HCopN : Coplanar O A A' N)
    by (apply col_cop2__cop with A B';
        [intro; subst; apply HNC; Col|Cop|Cop|Col]).
  apply coplanar_pseudo_trans with O A A';
  [assumption|Cop|apply col_cop2__cop with O N; Cop|Cop|Cop].
- apply (lcos_per O N' B ln' lb n'); [assumption..|].
  apply (anga_conga_anga n' A O N); [assumption..|].
  apply conga_right_comm, col2_out_iff__conga; Col.
- apply (lcos_per O N' A' ln' la' n); [assumption..|].
  apply (anga_conga_anga n B' O N); [assumption..|].
  apply conga_right_comm, col2_out_iff__conga; [auto..|ColR|Col|].
  rewrite <- HE, (l13_10_aux3 A B C A' B' C' O); [|assumption..].
  split; apply l6_6.
Qed.

Lemma cop_par__perp2 : forall A B C D P,
  Coplanar A B C P -> parallel A B C D -> perpendicular2 A B C D P.
Proof.
intros A B C D P HCop HPar.
destruct (par_distincts A B C D HPar) as [_ [HAB HCD]].
destruct (ex_perp_cop A B P C HAB) as [Q [HP HCop']].
exists P, Q; split; [Col|split; [Perp|]].
apply perp_sym, (cop_par_perp__perp A B); [exact HPar|Perp|].
apply par_symmetry in HPar; destruct HPar as [HPs|[_ [_ [HC1 HC2]]]].
- apply (coplanar_pseudo_trans _ _ _ _ A B C); Cop.
  apply par_strict_not_col_3 with D; exact HPs.
- apply coplanar_perm_16, col2_cop__cop with A B; Col; Cop.
Qed.

(** 13.11 *)

Lemma l13_11 : forall A B C A' B' C' O,
  ~ collinear O A A' -> B <> O -> C <> O ->
  collinear O A B -> collinear O B C ->
  B' <> O -> C' <> O ->
  collinear O A' B' -> collinear O B' C' ->
  parallel B C' C B' -> parallel C A' A C' -> parallel A B' B A'.
Proof.
intros A B C A' B' C' O HNC HBO HCO HC1 HC2 HB'O HC'O HC3 HC4 HPar1 HPar2.
assert (HCop1 : Coplanar B C' C O) by Cop.
assert (HCop2 : Coplanar C A' A O)
  by (apply coplanar_perm_1, (col_cop__cop _ _ _ B); Col; Cop).
destruct (l13_10 A B C A' B' C' O) as [X [Y [HXY [HP1 HP2]]]];
[assumption..|apply cop_par__perp2; assumption
|apply cop_par__perp2; assumption|].
assert_diffs.
assert (HCopX : Coplanar O A A' X)
  by (apply coplanar_perm_13, (col_cop__cop _ _ _ B'); Col;
      apply coplanar_perm_3, (col_cop__cop _ _ _ Y); Col; Cop).
assert (HCopY : Coplanar O A A' Y)
  by (apply coplanar_perm_13, (col_cop__cop _ _ _ B'); Col;
      apply coplanar_perm_3, (col_cop__cop _ _ _ X); Col; Cop).
apply (l12_9 _ _ _ _ X Y); Perp;
apply (coplanar_pseudo_trans _ _ _ _ O A A'); Cop.
Qed.

Lemma par_col_ncol__eq : forall O A B B',
  parallel A B A B' -> collinear O B B' -> ~ collinear O A B -> B = B'.
Proof.
intros O A B B' HPar HC HNC.
assert (HC' : collinear A B B') by (apply par_id, HPar).
apply (l6_21 O B A B); Col.
intro; subst; apply HNC; Col.
Qed.

(** 13.14 *)

Lemma l13_14 : forall O A B C O' A' B' C',
  parallelNonReflexive O A O' A' ->
  collinear O A B -> collinear O B C -> collinear O A C ->
  collinear O' A' B' -> collinear O' B' C' -> collinear O' A' C' ->
  parallel A C' A' C -> parallel B C' B' C -> parallel A B' A' B.
Proof.
intros O A B C O' A' B' C' HPs HC1 HC2 HC3 HC4 HC5 HC6 HPar1 HPar2.
assert (HPs' := HPs); destruct HPs' as [HCop HNI].
destruct (par_strict_distinct O A O' A' HPs)
  as [HOA [_ [_ [_ [_ HO'A']]]]].
assert (HNC : ~ collinear O A A') by (intro; apply HNI; exists A'; split; Col).
destruct (eq_dec_points A C) as [|HAC].
  {
  subst C.
  assert (HA'C' : A' = C')
    by (apply (par_col_ncol__eq O' A A' C');
        [Par|Col|intro; apply HNI; exists A; split; Col]).
  subst C'; Par.
  }
assert (HA'C' : A' <> C').
  {
  intro; subst C'; destruct HPar1 as [HPs1|[_ [HCA' [HC7 HC8]]]].
  - destruct HPs1 as [_ HNI1]; apply HNI1; exists A'; split; Col.
  - apply HNC; ColR.
  }
assert (HPs1 : parallelNonReflexive A C A' C').
  {
  split; [Cop|].
  intros [X [HX1 HX2]]; apply HNI; exists X; split; ColR.
  }
assert (HPlg1 : parallelogram A C A' C')
  by (apply pars_par_plg; [exact HPs1|Par]).
destruct (eq_dec_points B C) as [|HBC].
  {
  subst C.
  assert (HB'C' : B' = C').
    {
    apply (l6_21 B C' A' C'); [|auto|ColR|Col|ColR|Col].
    intro HC7; apply HNI; exists B; split; [Col|ColR].
    }
  subst C'; Par.
  }
assert (HB'C' : B' <> C').
  {
  intro; subst C'; destruct HPar2 as [HPs2|[_ [HCB' [HC7 HC8]]]].
  - destruct HPs2 as [_ HNI2]; apply HNI2; exists B'; split; Col.
  - apply HNI; exists B'; split; [ColR|Col].
  }
assert (HPs2 : parallelNonReflexive B C B' C').
  {
  split; [Cop|].
  intros [X [HX1 HX2]]; apply HNI; exists X; split; ColR.
  }
assert (HPlg2 : parallelogram B C B' C')
  by (apply pars_par_plg; [exact HPs2|Par]).
destruct (plg_mid A C A' C' HPlg1) as [M [HM1 HM2]].
destruct (plg_mid B C B' C' HPlg2) as [N [HN1 HN2]].
assert (HMN : M = N) by (apply (l7_17 C C'); assumption).
subst N.
assert (HPlg3 : parallelogram A B A' B')
  by (apply (mid_plg A B A' B' M); [assert_diffs; auto|assumption|assumption]).
apply par_right_comm.
destruct (eq_dec_points A B) as [|HAB].
- subst B.
  assert (HB'A' : B' = A')
    by (apply (symmetric_point_uniqueness A M); assumption).
  subst B'; assert_diffs; finish.
- apply plg_par; [auto| |exact HPlg3].
  intro; subst A'; apply HNI; exists B; split; Col.
Qed.

End Pappus_Pascal.