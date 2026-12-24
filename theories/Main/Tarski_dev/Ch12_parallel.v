Require Export GeoCoq.Main.Annexes.angles.

Section T12.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Reflexivity. 12.4 *)

Lemma par_reflexivity : forall A B,
  A <> B -> parallel A B A B.
Proof. intros A B HAB; right; repeat split; Col. Qed.

Lemma par_strict_irreflexivity : forall A B,
  ~ parallelNonReflexive A B A B.
Proof. intros A B [_ HNI]; apply HNI; exists A; split; Col. Qed.

Lemma par_strict_not_col_1 : forall A B C D,
  parallelNonReflexive A B C D -> ~ collinear A B C.
Proof. intros A B C D [_ HNI] HC; apply HNI; exists C; split; Col. Qed.

Lemma par_strict_not_col_2 : forall A B C D,
  parallelNonReflexive A B C D -> ~ collinear B C D.
Proof. intros A B C D [_ HNI] HC; apply HNI; exists B; split; Col. Qed.

Lemma par_strict_not_col_3 : forall A B C D,
  parallelNonReflexive A B C D -> ~ collinear C D A.
Proof. intros A B C D [_ HNI] HC; apply HNI; exists A; split; Col. Qed.

Lemma par_strict_not_col_4 : forall A B C D,
  parallelNonReflexive A B C D -> ~ collinear A B D.
Proof. intros A B C D [_ HNI] HC; apply HNI; exists D; split; Col. Qed.

Lemma par_strict_not_cols : forall A B C D,
  parallelNonReflexive A B C D ->
  ~ collinear A B C /\ ~ collinear B C D /\
  ~ collinear C D A /\ ~ collinear A B D.
Proof.
intros A B C D HP; split; [|split; [|split]];
[apply (par_strict_not_col_1 A B C D)|apply (par_strict_not_col_2 A B C D)
|apply (par_strict_not_col_3 A B C D)|apply (par_strict_not_col_4 A B C D)];
exact HP.
Qed.

(** Symmetry. 12.5 *)

Lemma par_strict_symmetry : forall A B C D,
  parallelNonReflexive A B C D -> parallelNonReflexive C D A B.
Proof.
intros A B C D [HCop HNI]; split; [apply coplanar_perm_16, HCop|].
intros [X [HX1 HX2]]; apply HNI; exists X; split; assumption.
Qed.

Lemma par_symmetry : forall A B C D,
  parallel A B C D -> parallel C D A B.
Proof.
intros A B C D [HP|[HAB [HCD [HC1 HC2]]]];
[left; apply par_strict_symmetry, HP|right].
repeat split; [assumption|assumption|..].
- apply (col_transitivity_1 C D); Col.
- apply (col_transitivity_2 C D); Col.
Qed.

Lemma par_strict_left_comm : forall A B C D,
  parallelNonReflexive A B C D -> parallelNonReflexive B A C D.
Proof.
intros A B C D [HCop HNI]; split; [apply coplanar_perm_6, HCop|].
intros [X [HX1 HX2]]; apply HNI; exists X; split; Col.
Qed.

Lemma par_strict_right_comm : forall A B C D,
  parallelNonReflexive A B C D -> parallelNonReflexive A B D C.
Proof.
intros A B C D [HCop HNI]; split; [apply coplanar_perm_1, HCop|].
intros [X [HX1 HX2]]; apply HNI; exists X; split; Col.
Qed.

Lemma par_strict_comm : forall A B C D,
  parallelNonReflexive A B C D -> parallelNonReflexive B A D C.
Proof.
intros A B C D HP; apply par_strict_right_comm, par_strict_left_comm, HP.
Qed.

Lemma par_left_comm : forall A B C D,
  parallel A B C D -> parallel B A C D.
Proof.
intros A B C D [HP|[HAB [HCD [HC1 HC2]]]];
[left; apply par_strict_left_comm, HP|right].
repeat split; [apply swap_diff, HAB|assumption..].
Qed.

Lemma par_right_comm : forall A B C D,
  parallel A B C D -> parallel A B D C.
Proof.
intros A B C D HP; apply par_symmetry, par_left_comm, par_symmetry, HP.
Qed.

Lemma par_comm : forall A B C D,
  parallel A B C D -> parallel B A D C.
Proof. intros A B C D HP; apply par_left_comm, par_right_comm, HP. Qed.

Lemma par_strict_distinct : forall A B C D,
  parallelNonReflexive A B C D ->
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D.
Proof.
intros A B C D [_ HNI].
repeat split; intro; apply HNI; [exists C|exists A|exists A|exists B..];
subst; split; Col.
Qed.

Lemma par_neq1 : forall A B C D,
  parallel A B C D -> A <> B.
Proof.
intros A B C D [HP|[HAB _]]; [|exact HAB].
destruct (par_strict_distinct A B C D HP) as [HAB _]; exact HAB.
Qed.

Lemma par_neq2 : forall A B C D,
  parallel A B C D -> C <> D.
Proof. intros A B C D HP; apply (par_neq1 C D A B), par_symmetry, HP. Qed.

(** All the points of a strict parallel lie on the same side. 12.6 *)

Lemma l12_6 : forall A B C D,
  parallelNonReflexive A B C D -> sameSide A B C D.
Proof.
intros A B C D [HCop HNI]; apply cop_nts__os; [exact HCop|..].
- intro HC; apply HNI; exists C; split; Col.
- intro HC; apply HNI; exists D; split; Col.
- intros [_ [_ [T [HT HB]]]]; apply HNI; exists T; split; [Col|].
  apply bet_col in HB; Col.
Qed.

Lemma pars__os3412 : forall A B C D,
  parallelNonReflexive A B C D -> sameSide C D A B.
Proof. intros A B C D HP; apply l12_6, par_strict_symmetry, HP. Qed.

Lemma col_cop2_perp2__col : forall X1 X2 Y1 Y2 A B,
  perpendicular X1 X2 A B -> perpendicular Y1 Y2 A B -> collinear X1 Y1 Y2 ->
  Coplanar A B X2 Y1 -> Coplanar A B X2 Y2 -> collinear X2 Y1 Y2.
Proof.
intros X1 X2 Y1 Y2 A B HP1 HP2 HC HCop1 HCop2.
destruct (eq_dec_points X1 Y2) as [|HX1Y2].
- subst Y2.
  assert (HC' : collinear X1 X2 Y1)
    by (apply (cop_perp2__col X1 X2 Y1 A B HCop1 HP1), perp_left_comm, HP2).
  Col.
- assert (HP3 : perpendicular X1 Y2 A B).
    {
    apply perp_left_comm, (perp_col Y2 Y1 A B X1);
    [auto|apply perp_left_comm, HP2|Col].
    }
  destruct (eq_dec_points X1 Y1) as [|HX1Y1].
  + subst Y1.
    assert (HC' : collinear X1 X2 Y2)
      by (apply (cop_perp2__col X1 X2 Y2 A B HCop2 HP1 HP3)).
    Col.
  + assert (HP4 : perpendicular X1 Y1 A B)
      by (apply (perp_col X1 Y2 A B Y1 HX1Y1 HP3); Col).
    assert (HC' : collinear X1 X2 Y1)
      by (apply (cop_perp2__col X1 X2 Y1 A B HCop1 HP1 HP4)).
    ColR.
Qed.

(** Two coplanar lines with a common perpendicular are parallel. 12.9 *)

Lemma l12_9 : forall A1 A2 B1 B2 C1 C2,
  Coplanar C1 C2 A1 B1 -> Coplanar C1 C2 A1 B2 ->
  Coplanar C1 C2 A2 B1 -> Coplanar C1 C2 A2 B2 ->
  perpendicular A1 A2 C1 C2 -> perpendicular B1 B2 C1 C2 ->
  parallel A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 C1 C2 HCop1 HCop2 HCop3 HCop4 HP1 HP2.
destruct (perp_distinct A1 A2 C1 C2 HP1) as [HA1A2 HC1C2].
destruct (perp_distinct B1 B2 C1 C2 HP2) as [HB1B2 _].
destruct (col_dec A1 B1 B2) as [HC|HNC].
- right; repeat split; [assumption|assumption|assumption|].
  apply (col_cop2_perp2__col A1 A2 B1 B2 C1 C2); assumption.
- left; split.
  + destruct (perp_not_col2 C1 C2 A1 A2) as [HNC'|HNC'];
    [apply perp_sym, HP1|apply (coplanar_pseudo_trans _ _ _ _ C1 C2 A1)
    |apply (coplanar_pseudo_trans _ _ _ _ C1 C2 A2)]; Cop.
  + intros [X [HX1 HX2]]; apply HNC.
    destruct (eq_dec_points X A1) as [|HXA1]; [subst X; Col|].
    apply (col_cop2_perp2__col X A1 B1 B2 C1 C2); [|exact HP2|Col|assumption..].
    apply perp_left_comm, (perp_col A1 A2 C1 C2 X); [auto|exact HP1|Col].
Qed.

(** Existence of a parallel through a point. 12.10 *)

Lemma parallel_existence : forall A B P,
  A <> B -> exists C D, C <> D /\ parallel A B C D /\ collinear P C D.
Proof.
intros A B P HAB.
destruct (col_dec A B P) as [HC|HNC].
- exists A, B; split; [exact HAB|split; [apply par_reflexivity, HAB|Col]].
- destruct (l8_18_existence A B P HNC) as [P' [HC' HP]].
  destruct (perp_distinct A B P P' HP) as [_ HPP'].
  assert (HR : exists R, collinear A B R /\ R <> P').
    {
    destruct (eq_dec_points A P') as [|HAP'];
    [exists B; split; [Col|intro; subst; auto]|exists A; split; Col].
    }
  destruct HR as [R [HR HRP']].
  assert (HNC' : ~ collinear P' P R) by (intro; apply HNC; ColR).
  destruct (ex_per_cong P' P P R A B) as [Q [HPer [HCong HOS]]];
  [auto|exact HAB|Col|exact HNC'|].
  assert (HPQ : P <> Q)
    by (intro; subst Q; apply HAB, (cong_reverse_identity P), HCong).
  exists P, Q; split; [exact HPQ|split; [|Col]].
  apply (l12_9 _ _ _ _ P P'); [CopR..|exact HP|].
  apply perp_left_comm, per_perp; [auto|exact HPP'|exact HPer].
Qed.

Lemma par_col_par : forall A B C D D',
  C <> D' -> parallel A B C D -> collinear C D D' -> parallel A B C D'.
Proof.
intros A B C D D' HCD' [HP|[HAB [HCD [HC1 HC2]]]] HC.
- destruct (par_strict_distinct A B C D HP) as [_ [_ [_ [_ [_ HCD]]]]].
  destruct HP as [HCop HNI]; left; split.
  + apply (col_cop__cop _ _ _ D); assumption.
  + intros [X [HX1 HX2]]; apply HNI; exists X; split; [assumption|ColR].
- right; repeat split; [assumption|assumption|ColR|ColR].
Qed.

(** The lines through the ends of two segments with the same midpoint are
    parallel. 12.17 *)

Lemma l12_17 : forall A B C D P,
  A <> B -> midpoint P A C -> midpoint P B D -> parallel A B C D.
Proof.
intros A B C D P HAB HM1 HM2.
assert (HCD : C <> D)
  by (intro; subst D; apply HAB, (l7_9 _ _ P C); Midpoint).
assert (HC1 : collinear A P C) by (destruct HM1 as [HB _]; apply bet_col, HB).
assert (HC2 : collinear B P D) by (destruct HM2 as [HB _]; apply bet_col, HB).
destruct (col_dec A B P) as [HC|HNC].
- assert (HC3 : collinear A B C)
    by (destruct (eq_dec_points A P); [treat_equalities; Col|ColR]).
  assert (HC4 : collinear A B D)
    by (destruct (eq_dec_points B P); [treat_equalities; Col|ColR]).
  right; repeat split; [exact HAB|exact HCD|ColR|ColR].
- destruct (l8_18_existence A B P HNC) as [E [HE1 HE2]].
  destruct (symmetric_point_construction E P) as [F HF].
  assert (HPE : P <> E) by (intro; subst E; apply HNC; Col).
  assert (HC5 : collinear C D F)
    by (apply (mid_preserves_col A B E P); assumption).
  assert (HQ : exists Q Q', collinear A B Q /\ Q <> E /\
                            midpoint P Q Q' /\ collinear C D Q').
    {
    destruct (eq_dec_points A E) as [|HAE];
    [exists B, D|exists A, C]; (split; [Col|split; [|split; [easy|Col]]]);
    [intro; subst; auto|auto].
    }
  destruct HQ as [Q [Q' [HQ1 [HQ2 [HQ3 HQ4]]]]].
  assert (HPer : rightAngle Q' F P).
    {
    apply (midpoint_preserves_per Q E P Q' F P P); [|exact HQ3|exact HF|].
    - apply perp_per_1, perp_left_comm, (perp_col2 A B);
      [exact HE2|auto|Col|Col].
    - apply l7_3_2.
    }
  assert (HQ'F : Q' <> F)
    by (intro; subst Q'; apply HQ2, (l7_9 _ _ P F); Midpoint).
  assert (HPF : P <> F) by (intro; treat_equalities; auto).
  apply (l12_9 _ _ _ _ P E); [CopR..|exact HE2|].
  apply (perp_col4 Q' F F P); [auto|auto|ColR|ColR|Col|ColR|].
  apply per_perp; auto.
Qed.

(** Every quadrilateral that is centrally symmetric is a parallelogram.
    12.18 *)

Lemma l12_18_a : forall A B C D P,
  congruent A B C D -> congruent B C D A -> ~ collinear A B C ->
  B <> D -> collinear A P C -> collinear B P D ->
  parallel A B C D.
Proof.
intros A B C D P HC1 HC2 HNC HBD HCol1 HCol2.
destruct (l7_21 A B C D P HNC HBD HC1 HC2 HCol1 HCol2) as [HM1 HM2].
apply (l12_17 A B C D P); [|exact HM1|exact HM2].
intro; subst B; apply HNC; Col.
Qed.

Lemma l12_18_b : forall A B C D P,
  congruent A B C D -> congruent B C D A -> ~ collinear A B C ->
  B <> D -> collinear A P C -> collinear B P D ->
  parallel B C D A.
Proof.
intros A B C D P HC1 HC2 HNC HBD HCol1 HCol2.
destruct (l7_21 A B C D P HNC HBD HC1 HC2 HCol1 HCol2) as [HM1 HM2].
assert (HAC : A <> C) by (intro; subst C; apply HNC; Col).
assert (HPC : P <> C) by (intro; treat_equalities; auto).
apply (l12_18_a B C D A P); [Cong|Cong|intro; apply HNC; ColR|Col..].
Qed.

Lemma l12_18_c : forall A B C D P,
  congruent A B C D -> congruent B C D A -> ~ collinear A B C ->
  B <> D -> collinear A P C -> collinear B P D ->
  oppositeSides B D A C.
Proof.
intros A B C D P HC1 HC2 HNC HBD HCol1 HCol2.
destruct (l7_21 A B C D P HNC HBD HC1 HC2 HCol1 HCol2) as [HM1 HM2].
assert (HAC : A <> C) by (intro; subst C; apply HNC; Col).
assert (HPA : P <> A) by (intro; treat_equalities; auto).
assert (HPC : P <> C) by (intro; treat_equalities; auto).
split; [intro; apply HNC; ColR|split; [intro; apply HNC; ColR|]].
exists P; split; [Col|destruct HM1 as [HB _]; exact HB].
Qed.

Lemma l12_18_d : forall A B C D P,
  congruent A B C D -> congruent B C D A -> ~ collinear A B C ->
  B <> D -> collinear A P C -> collinear B P D ->
  oppositeSides A C B D.
Proof.
intros A B C D P HC1 HC2 HNC HBD HCol1 HCol2.
destruct (l7_21 A B C D P HNC HBD HC1 HC2 HCol1 HCol2) as [HM1 HM2].
assert (HAC : A <> C) by (intro; subst C; apply HNC; Col).
assert (HPB : P <> B) by (intro; treat_equalities; auto).
assert (HPD : P <> D) by (intro; treat_equalities; auto).
apply (l12_18_c B A D C P); [Cong|Cong|intro; apply HNC; ColR|Col..].
Qed.

Lemma l12_18 : forall A B C D P,
  congruent A B C D -> congruent B C D A -> ~ collinear A B C ->
  B <> D -> collinear A P C -> collinear B P D ->
  parallel A B C D /\ parallel B C D A /\
  oppositeSides B D A C /\ oppositeSides A C B D.
Proof.
intros A B C D P HC1 HC2 HNC HBD HCol1 HCol2.
split; [apply (l12_18_a A B C D P); assumption|].
split; [apply (l12_18_b A B C D P); assumption|].
split; [apply (l12_18_c A B C D P); assumption|].
apply (l12_18_d A B C D P); assumption.
Qed.

(** Lines with congruent alternate angles are parallel. 12.21 *)

Lemma l12_21_b : forall A B C D,
  oppositeSides A C B D ->
  congruentAngles B A C D C A -> parallel A B C D.
Proof.
intros A B C D HTS HCA.
destruct (conga_distinct B A C D C A HCA) as [_ [HBA [_ [HDC _]]]].
assert (HNC : ~ collinear A B C) by (destruct HTS as [HNC _]; Col).
assert (HAC : A <> C) by (intro; subst C; apply HNC; Col).
destruct (segment_construction_3 C D A B) as [D' [HO HC]];
[auto|auto|].
assert (HCA' : congruentAngles B A C D' C A).
  {
  apply (l11_10 B A C D C A); [exact HCA|apply out_trivial; auto
                              |apply out_trivial; auto|apply l6_6, HO
                              |apply out_trivial; auto].
  }
assert (HC' : congruent D' A B C)
  by (apply (cong2_conga_cong D' C A B A C); [apply conga_sym, HCA'|Cong|Cong]).
assert (HTS' : oppositeSides A C D' B)
  by (apply (l9_5 A C D B C D'); [apply l9_2, HTS|Col|exact HO]).
destruct HTS' as [_ [_ [M [HM HB]]]].
assert (HBD' : B <> D')
  by (intro; subst D'; treat_equalities; apply HNC; Col).
destruct (l7_21 A B C D' M) as [HM1 HM2];
[exact HNC|exact HBD'|Cong|Cong|Col|Col|].
apply (par_col_par A B C D' D); [auto|apply (l12_17 A B C D' M); auto|].
apply out_col in HO; Col.
Qed.

(** Lines with congruent corresponding angles are parallel. 12.22 *)

Lemma l12_22_aux : forall A B C D P,
  P <> A -> A <> C -> betweenNonStrict P A C -> sameSide P A B D ->
  congruentAngles B A P D C P ->
  parallel A B C D.
Proof.
intros A B C D P HPA HAC HB HOS HCA.
assert (HPC : P <> C) by (intro; treat_equalities; auto).
assert (HNC : ~ collinear P A B) by (apply (one_side_not_col123 P A B D HOS)).
assert (HAB : A <> B) by (intro; subst B; apply HNC; Col).
destruct (segment_construction B A B A) as [B' [HB' HC']].
assert (HAB' : A <> B') by (intro; treat_equalities; auto).
assert (HCA1 : congruentAngles P A B C A B')
  by (apply l11_14; [exact HB|auto|auto|exact HB'|auto|exact HAB']).
assert (HCA2 : congruentAngles D C A D C P).
  {
  destruct (conga_distinct B A P D C P HCA) as [_ [_ [_ [HDC _]]]].
  apply out2__conga; [apply out_trivial; auto|].
  apply l6_6, bet_out; [auto|Between].
  }
assert (HTS : oppositeSides A C B' D).
  {
  apply l9_2, (l9_8_2 A C B D B').
  - apply (col_two_sides A P C B B'); [Col|exact HAC|].
    split; [intro; apply HNC; Col|split; [|exists A; split; [Col|exact HB']]].
    intro; apply HNC; ColR.
  - apply (col_one_side A P C B D); [Col|exact HAC|].
    apply invert_one_side, HOS.
  }
apply par_symmetry, (par_col_par C D A B' B); [auto| |Col].
apply par_symmetry, (l12_21_b A B' C D HTS).
apply (conga_trans _ _ _ B A P); [apply conga_sym, conga_comm, HCA1|].
apply (conga_trans _ _ _ D C P); [exact HCA|apply conga_sym, HCA2].
Qed.

Lemma l12_22_b : forall A B C D P,
  onRay P A C -> sameSide P A B D -> congruentAngles B A P D C P ->
  parallel A B C D.
Proof.
intros A B C D P HO HOS HCA.
destruct (conga_distinct B A P D C P HCA) as [_ [HBA [HPA [HDC _]]]].
destruct (eq_dec_points A C) as [|HAC].
- subst C; right; repeat split; [auto|auto|Col|].
  assert (HO' : onRay A B D)
    by (apply (conga_os__out P A B D); [apply conga_comm, HCA|exact HOS]).
  apply out_col in HO'; Col.
- destruct HO as [_ [HCP [HB|HB]]].
  + apply (l12_22_aux A B C D P); auto.
  + apply par_symmetry, (l12_22_aux C D A B P); [auto|auto|exact HB| |].
    * apply one_side_symmetry, (col_one_side P A C B D); [Col|auto|exact HOS].
    * apply conga_sym, HCA.
Qed.

Lemma par_strict_par : forall A B C D,
  parallelNonReflexive A B C D -> parallel A B C D.
Proof. intros A B C D HP; left; exact HP. Qed.

Lemma col_par : forall A B C,
  A <> B -> B <> C -> collinear A B C -> parallel A B B C.
Proof. intros A B C HAB HBC HC; right; repeat split; Col. Qed.

End T12.

#[global]
Hint Resolve par_reflexivity par_strict_irreflexivity par_strict_symmetry
             par_strict_comm par_strict_right_comm par_strict_left_comm
             par_symmetry par_comm par_right_comm par_left_comm col_par
             par_strict_par : par.
#[global]
Hint Resolve par_strict_not_col_1 par_strict_not_col_2
             par_strict_not_col_3 par_strict_not_col_4 : col.
#[global]
Hint Resolve l12_6 pars__os3412 : side.

Ltac Par := auto 4 with par.

Ltac assert_diffs_new_ch12 :=
  match goal with
  | H : parallel ?A ?B ?C ?D             |- _ =>
      let T := fresh in
      not_exist_hyp_comm A B; assert (T := par_neq1 A B C D H)
  | H : parallel ?A ?B ?C ?D             |- _ =>
      let T := fresh in
      not_exist_hyp_comm C D; assert (T := par_neq2 A B C D H)
  | H : parallelNonReflexive ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp6 A B A C A D B C B D C D;
      assert (T := par_strict_distinct A B C D H);
      decompose [and] T; clear T
  end.

Ltac assert_diffs_step_ch12 :=
  first [assert_diffs_step_ch11|assert_diffs_new_ch12].

Ltac assert_diffs :=
  try (assert_diffs_step_ch12; clean_reap_hyps;
       repeat (assert_diffs_step_ch12; clean_new_diffs)).

Ltac ColR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
   treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.

Ltac assert_ncols :=
repeat
  match goal with
  | H : sameSide ?A ?B ?X ?Y             |- _ =>
      not_exist_hyp_perm_ncol A B X;
      assert (~ collinear A B X) by (apply (one_side_not_col123 A B X Y H))
  | H : sameSide ?A ?B ?X ?Y             |- _ =>
      not_exist_hyp_perm_ncol A B Y;
      assert (~ collinear A B Y) by (apply (one_side_not_col124 A B X Y H))
  | H : oppositeSides ?A ?B ?X ?Y        |- _ =>
      not_exist_hyp_perm_ncol A B X;
      assert (~ collinear A B X) by (apply (two_sides_not_col A B X Y H))
  | H : oppositeSides ?A ?B ?X ?Y        |- _ =>
      not_exist_hyp_perm_ncol A B Y;
      assert (~ collinear A B Y) by (apply (two_sides_not_col A B Y X); Side)
  | H : ~ Coplanar ?A ?B ?C ?D           |- _ =>
      let h := fresh in
      not_exist_hyp_perm_ncol4 A B C D;
      assert (h := ncop__ncols A B C D H);
      decompose [and] h; clear h; clean_reap_hyps
  | H : parallelNonReflexive ?A ?B ?C ?D |- _ =>
      let h := fresh in
      not_exist_hyp_perm_ncol4 A B C D;
      assert (h := par_strict_not_cols A B C D H);
      decompose [and] h; clear h; clean_reap_hyps
  end.

Ltac CopR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
 let cop := constr:(Coplanar) in
   treat_equalities; assert_cols; clean; assert_ncols; assert_cops;
   auto 2 with cop_perm;
   solve [apply col__coplanar; Col|apply coplanar_perm_1, col__coplanar; Col
         |apply coplanar_perm_4, col__coplanar; Col
         |apply coplanar_perm_18, col__coplanar; Col
         |copr_aux; Cop_refl tpoint col cop] || fail "Can not be deduced".