Require Export GeoCoq.Main.Annexes.parallel_inter_dec.
Require Export GeoCoq.Main.Annexes.Tagged_predicates.

Ltac symmetric A B A' :=
 let T := fresh in assert(T:= symmetric_point_construction A B);
 ex_and T A'.

Tactic Notation
  "Name" ident(X) "the" "symmetric" "of" ident(A) "wrt" ident(C) :=
  symmetric A C X.

Ltac sfinish :=
spliter;
repeat
  match goal with
  | |- betweenNonStrict ?A ?B ?C        =>
    Between; eBetween
  | |- collinear ?A ?B ?C               =>
    ColR
  | |- ~ collinear ?A ?B ?C             =>
    Col
  | |- ~ collinear ?A ?B ?C             =>
    intro; search_contradiction
  | |- parallel ?A ?B ?C ?D             =>
    Par
  | |- parallelNonReflexive ?A ?B ?C ?D =>
    Par
  | |- perpendicular ?A ?B ?C ?D        =>
    Perp
  | |- perpendicularAt ?A ?B ?C ?D ?E   =>
    Perp
  | |- rightAngle ?A ?B ?C              =>
    Perp
  | |- congruent ?A ?B ?C ?D            =>
    CongR
  | |- midpoint ?A ?B ?C                =>
    Midpoint
  | |- ?A <> ?B                         =>
    assumption
  | |- ?A <> ?B                         =>
    apply swap_diff; assumption
  | |- ?A <> ?B                         =>
    intro; treat_equalities; solve [search_contradiction]
  | |- ?G1 /\ ?G2                       =>
    split
  | |- _                                =>
    try assumption
end.

Ltac clean_reap_hyps_new_quad :=
  match goal with
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?B ?C ?D ?A                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?C ?D ?A ?B                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?D ?A ?B ?C                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?D ?C ?B ?A                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?C ?B ?A ?D                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?B ?A ?D ?C                       |- _ => clear H2
  | H1 : parallelogram ?A ?B ?C ?D,
    H2 : parallelogram ?A ?D ?C ?B                       |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?A ?B ?D ?C  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?C ?D ?A ?B  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?C ?D ?B ?A  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?D ?C ?B ?A  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?D ?C ?A ?B  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?B ?A ?C ?D  |- _ => clear H2
  | H : parallel ?A ?B ?C ?D, H2 : parallel ?B ?A ?D ?C  |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?A ?B ?D ?C                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?C ?D ?A ?B                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?C ?D ?B ?A                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?D ?C ?B ?A                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?D ?C ?A ?B                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?B ?A ?C ?D                |- _ => clear H2
  | H1 : parallelNonReflexive ?A ?B ?C ?D,
    H2 : parallelNonReflexive ?B ?A ?D ?C                |- _ => clear H2
  | H1 : ~ collinear ?A ?B ?C, H2 : ~ collinear ?B ?A ?C |- _ => clear H2
  | H1 : ~ collinear ?A ?B ?C, H2 : ~ collinear ?B ?C ?A |- _ => clear H2
  | H1 : ~ collinear ?A ?B ?C, H2 : ~ collinear ?C ?B ?A |- _ => clear H2
  | H1 : ~ collinear ?A ?B ?C, H2 : ~ collinear ?C ?A ?B |- _ => clear H2
  | H1 : ~ collinear ?A ?B ?C, H2 : ~ collinear ?A ?C ?B |- _ => clear H2
  end.

Ltac clean_reap_hyps_step_quad :=
  first [clean_reap_hyps_step_orth|clean_reap_hyps_new_quad].

Ltac clean_reap_hyps ::=
  clean_duplicated_hyps; repeat clean_reap_hyps_step_quad.

Ltac tag_hyps :=
repeat
  match goal with
    | H : ?A <> ?B                         |- _ =>
        apply Diff_Diff_tagged in H
    | H : congruent ?A ?B ?C ?D            |- _ =>
        apply Cong_Cong_tagged in H
    | H : betweenNonStrict ?A ?B ?C        |- _ =>
        apply Bet_Bet_tagged in H
    | H : collinear ?A ?B ?C               |- _ =>
        apply Col_Col_tagged in H
    | H : ~ collinear ?A ?B ?C             |- _ =>
        apply NCol_NCol_tagged in H
    | H : midpoint ?A ?B ?C                |- _ =>
        apply Mid_Mid_tagged in H
    | H : rightAngle ?A ?B ?C              |- _ =>
        apply Per_Per_tagged in H
    | H : perpendicularAt ?X ?A ?B ?C ?D   |- _ =>
        apply Perp_in_Perp_in_tagged in H
    | H : perpendicular ?A ?B ?C ?D        |- _ =>
        apply Perp_Perp_tagged in H
    | H : parallelNonReflexive ?A ?B ?C ?D |- _ =>
        apply Par_strict_Par_strict_tagged in H
    | H : parallel ?A ?B ?C ?D             |- _ =>
        apply Par_Par_tagged in H
    | H : parallelogram ?A ?B ?C ?D        |- _ =>
        apply Plg_Plg_tagged in H
  end.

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
  | H : parallelogramNdg ?A ?B ?C ?D     |- _ =>
      let h := fresh in
      not_exist_hyp_perm_ncol4 A B C D;
      assert (h := plgs_not_col A B C D H);
      decompose [and] h; clear h; clean_reap_hyps
  end.

Ltac treat_equalities_par :=
  match goal with
  | H : parallel ?X1 ?X2 ?X1 ?X3 |- _ =>
     not_exist_hyp_perm_col X1 X2 X3; let N := fresh in
     assert (N := par_id X1 X2 X3 H)
  | H : parallel ?X1 ?X2 ?X3 ?X1 |- _ =>
     not_exist_hyp_perm_col X1 X2 X3;let N := fresh in
     assert (N := par_id X1 X2 X3 (par_right_comm X1 X2 X3 X1 H))
  | H : parallel ?X2 ?X1 ?X1 ?X3 |- _ =>
     not_exist_hyp_perm_col X1 X2 X3;let N := fresh in
     assert (N := par_id X1 X2 X3 (par_left_comm X2 X1 X1 X3 H))
  | H : parallel ?X2 ?X1 ?X3 ?X1 |- _ =>
     not_exist_hyp_perm_col X1 X2 X3;let N := fresh in
     assert (N := par_id X1 X2 X3 (par_comm X2 X1 X3 X1 H))
  end.

Ltac treat_equalities :=
  repeat (first [treat_equalities_eq|treat_equalities_step_mid]; clean);
  repeat treat_equalities_par.

Ltac CopR :=
  let tpoint := constr:(Tpoint) in
  let col := constr:(collinear) in
  let cop := constr:(Coplanar) in
  treat_equalities; assert_cols; clean; assert_ncols; assert_cops;
  auto 2 with cop_perm;
  solve [apply col__coplanar; Col
        |apply coplanar_perm_1, col__coplanar; Col
        |apply coplanar_perm_4, col__coplanar; Col
        |apply coplanar_perm_18, col__coplanar; Col
        |copr_aux; Cop_refl tpoint col cop] || fail "Can not be deduced".

Section Quadrilateral_inter_dec_1.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma par_cong_mid_ts : forall A B A' B',
  parallelNonReflexive A B A' B' -> congruent A B A' B' ->
  oppositeSides A A' B B' ->
  exists M, midpoint M A A' /\ midpoint M B B'.
Proof.
intros A B A' B' HPars HCong HTS.
assert (Hdup := HTS); destruct Hdup as [HNCol1 [HNCol2 _]].
assert (HAA' : A <> A') by (intro; subst; apply HNCol1; Col).
destruct (midpoint_existence A A') as [X HX].
destruct (symmetric_point_construction B X) as [B'' HB''].
exists X; split; [assumption|].
assert (HPars' : parallelNonReflexive B A B'' A')
  by (apply (midpoint_par_strict B A B'' A' X); assumption).
destruct (parallel_uniqueness B A B' A' B'' A' A') as [HCol _];
[Par|Col|Par|Col|].
assert (HCong' : congruent A' B' A' B'')
  by (apply cong_transitivity with A B; [Cong|apply (l7_13 X); Midpoint]).
destruct (l7_20 A' B' B'') as [|HMid]; [Col|assumption|subst; assumption|].
exfalso; apply (l9_9 A A' B B' HTS).
apply l9_8_1 with B'';
[apply col_mid__ts with X|apply col_mid__ts with A']; Col.
Qed.

Lemma par_cong_mid_os : forall A B A' B',
  parallelNonReflexive A B A' B' -> congruent A B A' B' ->
  sameSide A A' B B' ->
  exists M, midpoint M A B' /\ midpoint M B A'.
Proof.
intros A B A' B' HPars HCong HOS.
assert (HNCol : ~ collinear A B A')
  by (intro; apply HPars; exists A'; split; Col).
assert (HNCol1 : ~ collinear A A' B)
  by (apply one_side_not_col123 with B', HOS).
assert (HNCol2 : ~ collinear A A' B')
  by (apply one_side_not_col124 with B, HOS).
assert (HAA' : A <> A') by (intro; subst; apply HNCol1; Col).
destruct (midpoint_existence A' B) as [X HX].
destruct (symmetric_point_construction A X) as [B'' HB''].
exists X; split; [|Midpoint].
assert (HPars' : parallelNonReflexive A B B'' A')
  by (apply (midpoint_par_strict A B B'' A' X); [assumption..|Midpoint]).
destruct (parallel_uniqueness B A B' A' B'' A' A') as [HCol _];
[Par|Col|Par|Col|].
assert (HCong' : congruent A' B' A' B'')
  by (apply cong_transitivity with A B; [Cong|];
      apply cong_right_commutativity, (l7_13 X); Midpoint).
destruct (l7_20 A' B' B'') as [|HMid]; [Col|assumption|subst; assumption|].
exfalso.
assert (HOS1 : sameSide A A' B X).
  {
  apply out_one_side_1 with A'; [assumption|Col|].
  assert_diffs; repeat split; auto; right; Between.
  }
assert (HOS2 : sameSide A A' X B'').
  {
  assert (HNCol' := one_side_not_col124 A A' B X HOS1).
  apply out_one_side_1 with A; [assumption|Col|].
  assert_diffs; repeat split; auto; left; Between.
  }
apply (l9_9 A A' B' B''); [apply col_mid__ts with A'; Col|].
apply one_side_transitivity with B; [Side|].
apply one_side_transitivity with X; assumption.
Qed.

Lemma par_strict_cong_mid1 : forall A B A' B',
  parallelNonReflexive A B A' B' -> congruent A B A' B' ->
  (oppositeSides A A' B B' /\ exists M, midpoint M A A' /\ midpoint M B B') \/
  (sameSide A A' B B' /\ exists M, midpoint M A B' /\ midpoint M B A').
Proof.
intros A B A' B' HPars HCong.
destruct (cop__one_or_two_sides A A' B B') as [HTS|HOS];
[Cop|intro; apply HPars; exists A'; split; Col
|intro; apply HPars; exists A; split; Col| |].
- left; split; [assumption|apply par_cong_mid_ts; assumption].
- right; split; [assumption|apply par_cong_mid_os; assumption].
Qed.

Lemma par_strict_cong_mid : forall A B A' B',
  parallelNonReflexive A B A' B' -> congruent A B A' B' ->
  exists M, midpoint M A A' /\ midpoint M B B' \/
            midpoint M A B' /\ midpoint M B A'.
Proof.
intros A B A' B' HPars HCong.
destruct (par_strict_cong_mid1 A B A' B' HPars HCong)
  as [[_ [M HM]]|[_ [M HM]]]; exists M; [left|right]; assumption.
Qed.

Lemma par_cong_mid : forall A B A' B',
  parallel A B A' B' -> congruent A B A' B' ->
  exists M, midpoint M A A' /\ midpoint M B B' \/
            midpoint M A B' /\ midpoint M B A'.
Proof.
intros A B A' B' HPar HCong.
destruct HPar as [HPars|HPar]; [apply par_strict_cong_mid; assumption|].
apply col_cong_mid; [right; assumption| |assumption].
intros [_ HNInter]; apply HNInter; exists A; split; [Col|].
destruct HPar as [_ [_ [HCol _]]]; Col.
Qed.

Lemma plgs_char : forall A B C D,
  parallelogramNdg A B C D <->
  oppositeSides A C B D /\ parallel A B C D /\ congruent A B C D.
Proof.
intros A B C D; split; [apply plgs__ts_par_cong|].
intros [HTS [HPar HCong]].
assert (Hdup := HTS); destruct Hdup as [HNCol1 [HNCol2 _]].
destruct (par_cong_mid A B C D HPar HCong) as [M [[HM1 HM2]|[HM1 HM2]]];
[apply mid_plgs with M; Col|exfalso].
apply (l9_9 A C B D HTS), one_side_symmetry, l12_6.
apply par_not_col_strict with B; [|Col|Col].
apply (l12_17 A C D B M); [intro; subst; apply HNCol1; Col|assumption|Midpoint].
Qed.

Lemma plg_char_sides : forall A B C D,
  parallelogram A B C D <->
  (oppositeSides A C B D /\ parallel A B C D /\ congruent A B C D) \/
  (collinear A B C /\ collinear A B D /\ congruent A B C D /\
   congruent A D C B /\ (A <> C \/ B <> D)).
Proof.
intros A B C D; rewrite plg_char, plgs_char, plgf_char; tauto.
Qed.

Lemma ts_cong_par_cong_par : forall A B A' B',
  oppositeSides A A' B B' -> congruent A B A' B' -> parallel A B A' B' ->
  congruent A B' A' B /\ parallel A B' A' B.
Proof.
intros A B A' B' HTS HCong HPar.
assert (Hdup := HTS); destruct Hdup as [HNCol1 [HNCol2 _]].
destruct (par_cong_mid A B A' B' HPar HCong) as [M [[HM1 HM2]|[HM1 HM2]]].
- apply (mid_par_cong2 A B A' B' M);
  [intro; subst; apply HNCol2; Col|assumption..].
- exfalso; apply (l9_9 A A' B B' HTS), one_side_symmetry, l12_6.
  apply par_not_col_strict with B; [|Col|Col].
  apply (l12_17 A A' B' B M);
  [intro; subst; apply HNCol1; Col|assumption|Midpoint].
Qed.

Lemma plgs_cong : forall A B C D,
  parallelogramNdg A B C D -> congruent A B C D /\ congruent A D B C.
Proof.
intros A B C D HPlgs.
apply plgs_char in HPlgs; [destruct HPlgs as [HTS [HPar HCong]]|..].
destruct (ts_cong_par_cong_par A B C D HTS HCong HPar) as [HCong' _].
split; Cong.
Qed.

Lemma plg_cong : forall A B C D,
  parallelogram A B C D -> congruent A B C D /\ congruent A D B C.
Proof.
intros A B C D HPlg.
destruct (plg_cases A B C D HPlg);
[apply plgs_cong|apply plgf_cong]; assumption.
Qed.

Lemma rmb_cong : forall A B C D,
  rhombus A B C D ->
  congruent A B B C /\ congruent A B C D /\ congruent A B D A.
Proof.
intros A B C D [HPlg HCong].
destruct (plg_cong A B C D HPlg) as [HCong1 HCong2].
repeat split; [assumption..|apply cong_transitivity with B C; Cong].
Qed.

Lemma rmb_per : forall A B C D M,
  midpoint M A C -> rhombus A B C D -> rightAngle A M D.
Proof.
intros A B C D M HM HRmb.
assert (Hdup := HRmb); destruct Hdup as [[_ [M' [HM1 HM2]]] _].
assert (HMM' : M = M') by (apply (l7_17 A C); assumption).
subst M'; destruct (rmb_cong A B C D HRmb) as [_ [_ HCong]].
exists B; split; [Midpoint|Cong].
Qed.

Lemma per_rmb : forall A B C D M,
  parallelogram A B C D -> midpoint M A C -> rightAngle A M B ->
  rhombus A B C D.
Proof.
intros A B C D M HPlg HM [D' [HD' HCong]].
assert (Hdup := HPlg); destruct Hdup as [_ [M' [HM1 HM2]]].
assert (HMM' : M = M') by (apply (l7_17 A C); assumption).
subst M'.
assert (HDD' : D = D')
  by (apply (symmetric_point_uniqueness B M); assumption).
subst D'; split; [assumption|].
destruct (plg_cong A B C D HPlg) as [_ HCong'].
apply cong_transitivity with A D; assumption.
Qed.

Lemma perp_rmb : forall A B C D,
  parallelogram A B C D -> perpendicular A C B D -> rhombus A B C D.
Proof.
intros A B C D HPlg HPerp.
assert (Hdup := HPlg); destruct Hdup as [_ [M [HM1 HM2]]].
apply (per_rmb A B C D M); [assumption..|].
assert_diffs; apply perp_per_2, (perp_col4 A C B D); Col.
Qed.

(* Unused in GeoCoq. *)
Lemma plg_conga1 : forall A B C D,
  A <> B -> A <> C -> parallelogram A B C D -> congruentAngles B A C D C A.
Proof.
intros A B C D HAB HAC HPlg.
destruct (plg_cong A B C D HPlg) as [HCong1 HCong2].
apply cong3_conga; [auto..|repeat split; Cong].
Qed.

Lemma os_cong_par_cong_par : forall A B A' B',
  sameSide A A' B B' -> congruent A B A' B' -> parallel A B A' B' ->
  congruent A A' B B' /\ parallel A A' B B'.
Proof.
intros A B A' B' HOS HCong [HPars|[_ [_ [HCol _]]]].
- assert (HNCol : ~ collinear A A' B)
    by (apply one_side_not_col123 with B', HOS).
  assert (HNCol' := par_strict_not_col_1 A B A' B' HPars).
  destruct (par_strict_cong_mid1 A B A' B' HPars HCong)
    as [[HTS _]|[_ [M [HM1 HM2]]]];
  [exfalso; apply (l9_9 A A' B B'); assumption|].
  destruct (mid_par_cong A B B' A' M) as [_ [HCong' [_ HPar]]];
  [intro; subst; Col|intro; subst; Col|assumption..|].
  split; [Cong|Par].
- exfalso; apply (one_side_not_col124 A A' B B' HOS); Col.
Qed.

Lemma plgs_permut : forall A B C D,
  parallelogramNdg A B C D -> parallelogramNdg B C D A.
Proof.
intros A B C D HPlgs.
assert (HNCol := parallelogram_strict_not_col_2 A B C D HPlgs).
destruct HPlgs as [[_ [M [HM1 HM2]]] _].
apply mid_plgs with M; Midpoint.
Qed.

Lemma plg_permut : forall A B C D,
  parallelogram A B C D -> parallelogram B C D A.
Proof.
intros A B C D [HNEq [M [HM1 HM2]]].
apply mid_plg with M; [destruct HNEq; [right|left]; auto|Midpoint..].
Qed.

Lemma plgs_mid : forall A B C D,
  parallelogramNdg A B C D -> exists M, midpoint M A C /\ midpoint M B D.
Proof.
intros A B C D [[_ HM] _]; exact HM.
Qed.

Lemma plg_mid : forall A B C D,
  parallelogram A B C D -> exists M, midpoint M A C /\ midpoint M B D.
Proof.
intros A B C D [_ HM]; exact HM.
Qed.

Lemma plg_mid_2 : forall A B C D I,
  parallelogram A B C D -> midpoint I A C -> midpoint I B D.
Proof.
intros A B C D I HPlg HI.
destruct (plg_mid A B C D HPlg) as [I' [HI1 HI2]].
assert (HII' : I = I') by (apply (l7_17 A C); assumption).
subst; assumption.
Qed.

Lemma plgs_not_comm : forall A B C D,
  parallelogramNdg A B C D ->
  ~ parallelogramNdg A B D C /\ ~ parallelogramNdg B A C D.
Proof.
intros A B C D HPlgs.
destruct (plgs_one_side B C D A (plgs_permut A B C D HPlgs)) as [HOS1 HOS2].
split; intro HPlgs'; apply plgs_char in HPlgs'; destruct HPlgs' as [HTS _];
apply (l9_9 _ _ _ _ HTS); Side.
Qed.

Lemma plg_not_comm : forall A B C D,
  A <> B -> parallelogram A B C D ->
  ~ parallelogram A B D C /\ ~ parallelogram B A C D.
Proof.
intros A B C D HAB HPlg.
destruct (plg_cases A B C D HPlg) as [HPlgs|HPlgf].
- destruct (plgs_not_comm A B C D HPlgs) as [HN1 HN2].
  split; intro HPlg'; destruct (plg_cases _ _ _ _ HPlg') as [|[_ HCol]];
  [contradiction| |contradiction|].
  + apply (parallelogram_strict_not_col_4 A B C D HPlgs), HCol.
  + apply (parallelogram_strict_not_col A B C D HPlgs); Col.
- destruct (plgf_not_comm A B C D HAB HPlgf) as [HN1 HN2].
  apply plgf_char in HPlgf; [destruct HPlgf as [HCol1 [HCol2 _]]|..].
  split; intro HPlg'; destruct (plg_cases _ _ _ _ HPlg') as [[_ HNCol]|];
  [|contradiction| |contradiction].
  + apply HNCol, HCol2.
  + apply HNCol; Col.
Qed.

Lemma plg_conga : forall A B C D,
  A <> B /\ A <> C /\ B <> C -> parallelogram A B C D ->
  congruentAngles A B C C D A /\ congruentAngles B C D D A B.
Proof.
intros A B C D [HAB [HAC HBC]] HPlg.
destruct (plg_cong A B C D HPlg) as [HCong1 HCong2].
assert (HCD : C <> D) by (intro; treat_equalities; auto).
split; apply cong3_conga; auto; repeat split; Cong.
Qed.

Lemma half_plgs : forall A B C D P Q M,
  parallelogramNdg A B C D ->
  midpoint P A B -> midpoint Q C D -> midpoint M A C ->
  parallel P Q A D /\ midpoint M P Q /\ congruent A D P Q.
Proof.
intros A B C D P Q M HPlgs HP HQ HM.
destruct (plgs_mid A B C D HPlgs) as [M' [HM1 HM2]].
assert (HMM' : M = M') by (apply (l7_17 A C); assumption).
subst M'.
assert (HMid : midpoint M P Q).
  {
  destruct (symmetric_point_construction P M) as [Q' HQ'].
  assert (HQQ' : Q' = Q)
    by (apply (l7_17 C D); [|assumption];
        apply (symmetry_preserves_midpoint A P B C Q' D M); assumption).
  subst; assumption.
  }
destruct (plgs_not_col A B C D HPlgs) as [HNCol1 [HNCol2 [HNCol3 HNCol4]]].
destruct (plgs__ts_par_cong A B C D HPlgs) as [_ [HPar HCong]].
assert (HCong' : congruent A P D Q)
  by (apply (cong_cong_half_1 A P B D Q C); [assumption|Midpoint|Cong]).
assert (HPar' : parallel A P D Q)
  by (assert_diffs; apply (par_col4__par A B C D); Col;
      apply midpoint_col in HP; apply midpoint_col in HQ; Col).
assert (HOS : sameSide A D P Q).
  {
  destruct (plgs_one_side B C D A (plgs_permut A B C D HPlgs)) as [_ HOS].
  apply one_side_transitivity with B; [|apply one_side_transitivity with C].
  - apply out_one_side; [right; Col|].
    assert_diffs; repeat split; auto; left; Between.
  - Side.
  - apply invert_one_side, out_one_side; [left; Col|].
    assert_diffs; repeat split; auto; right; Between.
  }
destruct (os_cong_par_cong_par A P D Q HOS HCong' HPar') as [HCong'' HPar''].
split; [Par|split; [assumption|Cong]].
Qed.

Lemma plgs_two_sides : forall A B C D,
  parallelogramNdg A B C D ->
  oppositeSides A C B D /\ oppositeSides B D A C.
Proof.
intros A B C D HPlgs.
destruct (plgs__ts_par_cong A B C D HPlgs) as [HTS1 _].
destruct (plgs__ts_par_cong B C D A (plgs_permut A B C D HPlgs)) as [HTS2 _].
split; Side.
Qed.

Lemma plgs_par_strict : forall A B C D,
  parallelogramNdg A B C D ->
  parallelNonReflexive A B C D /\ parallelNonReflexive A D B C.
Proof.
intros A B C D HPlgs.
assert (HPars := plgs__pars B C D A (plgs_permut A B C D HPlgs)).
split; [apply plgs__pars, HPlgs|Par].
Qed.

Lemma plgs_half_plgs_aux : forall A B C D P Q,
  parallelogramNdg A B C D -> midpoint P A B -> midpoint Q C D ->
  parallelogramNdg A P Q D.
Proof.
intros A B C D P Q HPlgs HP HQ.
destruct (plgs_mid A B C D HPlgs) as [M [HM1 HM2]].
destruct (half_plgs A B C D P Q M HPlgs HP HQ HM1) as [HPar [_ HCong]].
destruct (plgs_par_strict A B C D HPlgs) as [HPars _].
destruct (par_strict_distinct A B C D HPars) as [HAB [_ [_ [_ [_ HCD]]]]].
assert (HCol1 : collinear A B P) by (apply midpoint_col in HP; Col).
assert (HCol2 : collinear C D Q) by (apply midpoint_col in HQ; Col).
assert (HAP : A <> P) by (intro; treat_equalities; auto).
assert (HDQ : D <> Q) by (intro; treat_equalities; auto).
destruct (par_cong_mid P Q A D HPar) as [N [[HN1 HN2]|[HN1 HN2]]]; [Cong| |].
- exfalso; apply HPars; exists N.
  apply midpoint_col in HN1; apply midpoint_col in HN2; split; ColR.
- apply mid_plgs with N; [|Midpoint|Midpoint].
  intro HCol; apply HPars; exists Q; split; ColR.
Qed.

Lemma plgs_comm2 : forall A B C D,
  parallelogramNdg A B C D -> parallelogramNdg B A D C.
Proof.
intros A B C D HPlgs.
assert (HNCol := parallelogram_strict_not_col_4 A B C D HPlgs).
destruct HPlgs as [[_ [M [HM1 HM2]]] _].
apply mid_plgs with M; [Col|assumption..].
Qed.

Lemma plgf_comm2 : forall A B C D,
  parallelogramFlat A B C D -> parallelogramFlat B A D C.
Proof.
intros A B C D HPlgf.
assert (Hdup := HPlgf); destruct Hdup as [[HNEq [M [HM1 HM2]]] _].
apply plgf_char in HPlgf; [destruct HPlgf as [_ [HCol _]]|..].
apply mid_plgf with M; [destruct HNEq; [right|left]; auto|Col|assumption..].
Qed.

Lemma plg_comm2 : forall A B C D,
  parallelogram A B C D -> parallelogram B A D C.
Proof.
intros A B C D HPlg.
destruct (plg_cases A B C D HPlg);
[apply plgs__plg, plgs_comm2|apply plgf__plg, plgf_comm2]; assumption.
Qed.

Lemma par_preserves_conga_os : forall A B C D P,
  parallel A B C D -> betweenNonStrict A D P -> D <> P ->
  sameSide A D B C ->
  congruentAngles B A P C D P.
Proof.
intros A B C D P HPar HBet HDP HOS.
assert (HNCol := one_side_not_col123 A D B C HOS).
assert (HAP : A <> P) by (intro; treat_equalities; apply HNCol; Col).
apply (l12_22_a A B D C P); [|apply invert_one_side|Par].
- assert_diffs; repeat split; auto; right; Between.
- apply col_one_side with D; Col.
Qed.

Lemma cong3_par2_par : forall A B C A' B' C',
  A <> C -> congruentTriangles B A C B' A' C' ->
  parallel B A B' A' -> parallel B C B' C' ->
  parallel A C A' C' \/ ~ parallelNonReflexive B B' A A' \/
  ~ parallelNonReflexive B B' C C'.
Proof.
intros A B C A' B' C' HAC [HCong1 [HCong2 HCong3]] HPar1 HPar2.
destruct (par_distinct B A B' A' HPar1) as [HBA HB'A'].
destruct (par_distinct B C B' C' HPar2) as [HBC HB'C'].
destruct (midpoint_existence B B') as [M HM].
destruct (symmetric_point_construction A M) as [A'' HA''].
destruct (symmetric_point_construction C M) as [C'' HC''].
assert (HCol1 : collinear B' A' A'')
  by (apply par2__col with B A; [Par|];
      apply par_symmetry, (l12_17 B A B' A'' M); assumption).
assert (HCol2 : collinear B' C' C'')
  by (apply par2__col with B C; [Par|];
      apply par_symmetry, (l12_17 B C B' C'' M); assumption).
destruct (l7_20 B' A' A'') as [HA'|HMA];
[Col|apply cong_transitivity with B A; [Cong|apply (l7_13 M); Midpoint]| |];
destruct (l7_20 B' C' C'') as [HC'|HMC];
[Col|apply cong_transitivity with B C; [Cong|apply (l7_13 M); Midpoint]| |
 |Col|apply cong_transitivity with B C; [Cong|apply (l7_13 M); Midpoint]| |].
- subst A'' C''; left; apply (l12_17 A C A' C' M); assumption.
- subst A''; right; left; intros [_ HNInter]; apply HNInter; exists M.
  split; [apply midpoint_col in HM|apply midpoint_col in HA'']; Col.
- subst C''; right; right; intros [_ HNInter]; apply HNInter; exists M.
  split; [apply midpoint_col in HM|apply midpoint_col in HC'']; Col.
- left; apply par_trans with A'' C'';
  [apply (l12_17 A C A'' C'' M); assumption|].
  apply par_symmetry, (l12_17 A' C' A'' C'' B'); [|assumption..].
  intro; subst A'.
  assert (HA''C'' : A'' = C'')
    by (apply (symmetric_point_uniqueness C' B'); assumption).
  subst C''; apply HAC, (symmetric_point_uniqueness A'' M); Midpoint.
Qed.

(* Unused in GeoCoq. *)
Lemma square_perp_rectangle : forall A B C D,
  rectangle A B C D -> perpendicular A C B D -> square A B C D.
Proof.
intros A B C D HRect HPerp.
apply Rhombus_Rectangle_Square; [|assumption].
apply perp_rmb; [apply Rectangle_Parallelogram, HRect|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma plgs_half_plgs : forall A B C D P Q,
  parallelogramNdg A B C D -> midpoint P A B -> midpoint Q C D ->
  parallelogramNdg A P Q D /\ parallelogramNdg B P Q C.
Proof.
intros A B C D P Q HPlgs HP HQ.
split; [apply plgs_half_plgs_aux with B C; assumption|].
apply (plgs_half_plgs_aux B A D C P Q); [apply plgs_comm2, HPlgs|Midpoint..].
Qed.

Lemma parallel_2_plg : forall A B C D,
  ~ collinear A B C -> parallel A B C D -> parallel A D B C ->
  parallelogramNdg A B C D.
Proof.
intros A B C D HNCol HPar1 HPar2.
destruct (l12_19 A B C D) as [HCong [_ [_ HTS]]]; [assumption|Par|Par|].
apply plgs_char; split; [assumption|split; assumption].
Qed.

Lemma par_2_plg : forall A B C D,
  ~ collinear A B C -> parallel A B C D -> parallel A D B C ->
  parallelogram A B C D.
Proof.
intros A B C D HNCol HPar1 HPar2.
apply plgs__plg, parallel_2_plg; assumption.
Qed.

Lemma plg_cong_1 : forall A B C D,
  parallelogram A B C D -> congruent A B C D.
Proof.
intros A B C D HPlg; destruct (plg_cong A B C D HPlg) as [HCong _]; exact HCong.
Qed.

Lemma plg_cong_2 : forall A B C D,
  parallelogram A B C D -> congruent A D B C.
Proof.
intros A B C D HPlg; destruct (plg_cong A B C D HPlg) as [_ HCong]; exact HCong.
Qed.

Lemma plgs_cong_1 : forall A B C D,
  parallelogramNdg A B C D -> congruent A B C D.
Proof.
intros A B C D HPlgs; destruct (plgs_cong A B C D HPlgs) as [HCong _].
exact HCong.
Qed.

Lemma plgs_cong_2 : forall A B C D,
  parallelogramNdg A B C D -> congruent A D B C.
Proof.
intros A B C D HPlgs; destruct (plgs_cong A B C D HPlgs) as [_ HCong].
exact HCong.
Qed.

Lemma Plg_perm : forall A B C D,
  parallelogram A B C D ->
  parallelogram A B C D /\ parallelogram B C D A /\
  parallelogram C D A B /\ parallelogram D A B C /\
  parallelogram A D C B /\ parallelogram D C B A /\
  parallelogram C B A D /\ parallelogram B A D C.
Proof.
intros A B C D HPlg.
assert (HPlg1 := plg_permut A B C D HPlg).
assert (HPlg2 := plg_permut B C D A HPlg1).
assert (HPlg3 := plg_permut C D A B HPlg2).
do 7 (split; [first [assumption|apply plg_comm2; assumption]|]).
apply plg_comm2; assumption.
Qed.

Lemma plg_not_comm_1 : forall A B C D,
  A <> B -> parallelogram A B C D -> ~ parallelogram A B D C.
Proof.
intros A B C D HAB HPlg.
destruct (plg_not_comm A B C D HAB HPlg) as [HN _]; exact HN.
Qed.

Lemma plg_not_comm_2 : forall A B C D,
  A <> B -> parallelogram A B C D -> ~ parallelogram B A C D.
Proof.
intros A B C D HAB HPlg.
destruct (plg_not_comm A B C D HAB HPlg) as [_ HN]; exact HN.
Qed.

End Quadrilateral_inter_dec_1.

Ltac permutation_intro_in_hyps_aux :=
repeat
  match goal with
  | H : Plg_tagged ?A ?B ?C ?D        |- _ =>
      apply Plg_tagged_Plg in H; apply Plg_perm in H; spliter
  | H : Par_tagged ?A ?B ?C ?D        |- _ =>
      apply Par_tagged_Par in H; apply Par_perm in H; spliter
  | H : Par_strict_tagged ?A ?B ?C ?D |- _ =>
      apply Par_strict_tagged_Par_strict in H;
      apply Par_strict_perm in H; spliter
  | H : Perp_tagged ?A ?B ?C ?D       |- _ =>
      apply Perp_tagged_Perp in H; apply Perp_perm in H; spliter
  | H : Perp_in_tagged ?X ?A ?B ?C ?D |- _ =>
      apply Perp_in_tagged_Perp_in in H; apply Perp_in_perm in H; spliter
  | H : Per_tagged ?A ?B ?C           |- _ =>
      apply Per_tagged_Per in H; apply Per_perm in H; spliter
  | H : Mid_tagged ?A ?B ?C           |- _ =>
      apply Mid_tagged_Mid in H; apply Mid_perm in H; spliter
  | H : NCol_tagged ?A ?B ?C          |- _ =>
      apply NCol_tagged_NCol in H; apply NCol_perm in H; spliter
  | H : Col_tagged ?A ?B ?C           |- _ =>
      apply Col_tagged_Col in H; apply Col_perm in H; spliter
  | H : Bet_tagged ?A ?B ?C           |- _ =>
      apply Bet_tagged_Bet in H; apply Bet_perm in H; spliter
  | H : Cong_tagged ?A ?B ?C ?D       |- _ =>
      apply Cong_tagged_Cong in H; apply Cong_perm in H; spliter
  | H : Diff_tagged ?A ?B             |- _ =>
      apply Diff_tagged_Diff in H; apply Diff_perm in H; spliter
  end.

Ltac permutation_intro_in_hyps :=
  clean_reap_hyps; clean_trivial_hyps; tag_hyps; permutation_intro_in_hyps_aux.

Ltac exist_hyp_perm_col4 A B C D :=
  first [exist_hyp_perm_col A B C|exist_hyp_perm_col A B D
        |exist_hyp_perm_col A C D|exist_hyp_perm_col B C D].

Ltac not_exist_hyp_perm_col4 A B C D :=
  first [not_exist_hyp_perm_col A B C|not_exist_hyp_perm_col A B D
        |not_exist_hyp_perm_col A C D|not_exist_hyp_perm_col B C D].

Ltac assert_cols_aux :=
repeat
  match goal with
  | H : parallel ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_col4 X1 X2 X3 X4; exist_hyp_perm_col4 X1 X2 X3 X4;
      assert (collinear X1 X2 X3 /\ collinear X1 X2 X4 /\
              collinear X1 X3 X4 /\ collinear X2 X3 X4)
        by (solve [apply col2_par__col4 with X1; Col
                  |apply col2_par__col4 with X2; Col
                  |apply col2_par__col4 with X1; Col
                  |apply col2_par__col4 with X1; Col]); spliter
  end.

Ltac assert_cols_perm := assert_cols; assert_cols_aux; clean_reap_hyps.

Ltac not_exist_hyp_perm_cong A B C D :=
  not_exist_hyp (congruent A B C D); not_exist_hyp (congruent A B D C);
  not_exist_hyp (congruent B A C D); not_exist_hyp (congruent B A D C);
  not_exist_hyp (congruent C D A B); not_exist_hyp (congruent C D B A);
  not_exist_hyp (congruent D C A B); not_exist_hyp (congruent D C B A).

Ltac assert_congs_1 :=
repeat
  match goal with
  | H : midpoint ?X1 ?X2 ?X3             |- _ =>
      let h := fresh in
      not_exist_hyp_perm_cong X1 X2 X1 X3;
      assert (h := midpoint_cong X2 X1 X3 H)
  | H : parallelogram ?X1 ?X2 ?X3 ?X4    |- _ =>
      let h := fresh in
      not_exist_hyp_perm_cong X1 X2 X3 X4;
      assert (h := plg_cong_1 X1 X2 X3 X4 H)
  | H : parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_cong X1 X2 X3 X4;
      assert (h := plgs_cong_1 X1 X2 X3 X4 H)
  | H : parallelogram ?X1 ?X2 ?X3 ?X4    |- _ =>
      let h := fresh in
      not_exist_hyp_perm_cong X1 X4 X2 X3;
      assert (h := plg_cong_2 X1 X2 X3 X4 H)
  | H : parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_cong X1 X4 X2 X3;
      assert (h := plgs_cong_2 X1 X2 X3 X4 H)
  end.

Ltac assert_congs_2 :=
repeat
  match goal with
  | H1 : midpoint ?M1 ?A1 ?B1,
    H2 : midpoint ?M2 ?A2 ?B2,
    H3 : congruent ?A1 ?B1 ?A2 ?B2 |- _ =>
      first [not_exist_hyp_perm_cong A1 M1 A2 M2
            |not_exist_hyp_perm_cong B1 M1 B2 M2];
      let h1 := fresh in
      assert (h1 := cong_cong_half_1 A1 M1 B1 A2 M2 B2 H1 H2 H3);
      let h2 := fresh in
      assert (h2 := cong_cong_half_2 A1 M1 B1 A2 M2 B2 H1 H2 H3)
  end.

Ltac assert_congs_perm :=
  assert_congs_1; permutation_intro_in_hyps; assert_congs_2; clean_reap_hyps.

Ltac not_exist_hyp_perm_para A B C D :=
  not_exist_hyp (parallelogram A B C D); not_exist_hyp (parallelogram B C D A);
  not_exist_hyp (parallelogram C D A B); not_exist_hyp (parallelogram D A B C);
  not_exist_hyp (parallelogram A D C B); not_exist_hyp (parallelogram D C B A);
  not_exist_hyp (parallelogram C B A D); not_exist_hyp (parallelogram B A D C).

Ltac not_exist_hyp_perm_para_s A B C D :=
  not_exist_hyp (parallelogramNdg A B C D);
  not_exist_hyp (parallelogramNdg B C D A);
  not_exist_hyp (parallelogramNdg C D A B);
  not_exist_hyp (parallelogramNdg D A B C);
  not_exist_hyp (parallelogramNdg A D C B);
  not_exist_hyp (parallelogramNdg D C B A);
  not_exist_hyp (parallelogramNdg C B A D);
  not_exist_hyp (parallelogramNdg B A D C).

Ltac assert_paras_aux :=
repeat
 match goal with
      | H : parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
          let h := fresh in
          not_exist_hyp_perm_para X1 X2 X3 X4;
          assert (h := plgs__plg X1 X2 X3 X4 H)
      | H1 : ~ collinear ?X1 ?X2 ?X3, H2 : parallel ?X1 ?X2 ?X3 ?X4,
        H3 : parallel ?X1 ?X4 ?X2 ?X3        |- _ =>
           let h := fresh in
           not_exist_hyp_perm_para_s X1 X2 X3 X4;
           assert (h := parallel_2_plg X1 X2 X3 X4 H1 H2 H3)
  end.

Ltac assert_paras_perm :=
  permutation_intro_in_hyps; assert_paras_aux; clean_reap_hyps.

Ltac not_exist_hyp_perm_npara A B C D :=
  not_exist_hyp (~ parallelogram A B C D);
  not_exist_hyp (~ parallelogram B C D A);
  not_exist_hyp (~ parallelogram C D A B);
  not_exist_hyp (~ parallelogram D A B C);
  not_exist_hyp (~ parallelogram A D C B);
  not_exist_hyp (~ parallelogram D C B A);
  not_exist_hyp (~ parallelogram C B A D);
  not_exist_hyp (~ parallelogram B A D C).

Ltac assert_nparas :=
 repeat
 match goal with
      | H : (?X1 <> ?X2), H2 : parallelogram ?X1 ?X2 ?X3 ?X4 |- _ =>
      first [not_exist_hyp_perm_npara X1 X2 X4 X3
            |not_exist_hyp_perm_npara X2 X1 X3 X4];
      let h1 := fresh in assert (h1 := plg_not_comm_1 X1 X2 X3 X4 H H2);
      let h2 := fresh in assert (h2 := plg_not_comm_2 X1 X2 X3 X4 H H2)
  end.

Ltac assert_nparas_perm :=
  permutation_intro_in_hyps; assert_nparas; clean_reap_hyps.

Ltac diag_plg_intersection M A B C D H :=
  let T := fresh in assert(T:= plg_mid A B C D H);
  ex_and T M.

Ltac assert_diffs_new_quad :=
  match goal with
  | H : Inter ?A ?B ?C ?D ?X         |- _ =>
      let T := fresh in
      not_exist_hyp2 A B C D;
      assert (T := inter_distincts A B C D X H);
      decompose [and] T; clear T
  | H : parallelogramNdg ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp6 A B B C C D D A A C B D;
      assert (T := plgs_diff A B C D H);
      decompose [and] T; clear T
  | H : rectangle ?A ?B ?C ?D        |- _ =>
      let T := fresh in
      not_exist_hyp6 A B A C A D B C B D C D;
      assert (T := rectangle_diffs A B C D H);
      decompose [and] T; clear T
  | H : square ?A ?B ?C ?D           |- _ =>
      let T := fresh in
      not_exist_hyp6 A B A C A D B C B D C D;
      assert (T := rectangle_diffs A B C D (proj1 H));
      decompose [and] T; clear T
  | H : rhombus ?A ?B ?C ?D          |- _ =>
      let T := fresh in
      not_exist_hyp2 A B B C;
      assert (T := rhombus_neq A B C D H);
      decompose [and] T; clear T
  end.

Ltac assert_diffs_step_quad :=
  first [assert_diffs_step_ch12|assert_diffs_new_quad].

Ltac assert_diffs :=
  try (assert_diffs_step_quad; clean_reap_hyps;
       repeat (assert_diffs_step_quad; clean_new_diffs)).

Ltac ColR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
   treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.

Ltac CongR :=
 let tpoint := constr:(Tpoint) in
 let cong := constr:(congruent) in
   treat_equalities; assert_congs_1; Cong; Cong_refl tpoint cong.

Ltac show_distinct X Y := assert (X <> Y);[intro;treat_equalities|idtac].

Ltac show_distinct'' X Y :=
  assert (X <> Y); [intro;treat_equalities; solve [finish]|idtac].

Ltac assert_all_diffs_by_contradiction :=
assert_diffs;repeat match goal with
 | A: Tpoint, B: Tpoint |- _ => not_exist_hyp_comm A B;show_distinct'' A B
end.

#[global]
Hint Resolve parallelogram_strict_not_col
             parallelogram_strict_not_col_2
             parallelogram_strict_not_col_3
             parallelogram_strict_not_col_4 : col.

#[global]
Hint Resolve plg_cong_1 plg_cong_2 plgs_cong_1 plgs_cong_2 : cong.

Section Quadrilateral_inter_dec_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma parallelogram_strict_midpoint : forall A B C D I,
  parallelogramNdg A B C D -> collinear I A C -> collinear I B D ->
  midpoint I A C /\ midpoint I B D.
Proof.
intros A B C D I HPlgs HCol1 HCol2.
destruct (plgs_mid A B C D HPlgs) as [I' [HI1 HI2]].
assert (HNCol := parallelogram_strict_not_col_3 A B C D HPlgs).
destruct (plgs_diff A B C D HPlgs) as [_ [_ [_ [_ [_ [_ HBD]]]]]].
assert (HCol3 : collinear A C I') by (apply midpoint_col in HI1; Col).
assert (HCol4 : collinear D B I') by (apply midpoint_col in HI2; Col).
assert (HII' : I = I') by (apply (l6_21 A C D B); Col).
subst; split; assumption.
Qed.

Lemma rmb_perp : forall A B C D,
  A <> C -> B <> D -> rhombus A B C D -> perpendicular A C B D.
Proof.
intros A B C D HAC HBD HRmb.
assert (Hdup := HRmb); destruct Hdup as [[_ [M [HM1 HM2]]] _].
assert (HPer := rmb_per A B C D M HM1 HRmb).
assert (HAM : A <> M) by (intro; treat_equalities; auto).
assert (HDM : D <> M) by (intro; treat_equalities; auto).
apply (perp_col4 A M M D); [auto|auto|Col| | |Col|apply per_perp; auto];
[apply midpoint_col in HM1|apply midpoint_col in HM2]; Col.
Qed.

Lemma rect_permut : forall A B C D, rectangle A B C D -> rectangle B C D A.
Proof.
intros A B C D HRect.
destruct (rectangle_diffs A B C D HRect) as [HAB [HAC [HAD [HBC [HBD HCD]]]]].
destruct HRect as [HPlg [HCong _]].
split; [apply plg_permut; assumption|split; [Cong|split; assumption]].
Qed.

Lemma rect_comm2 : forall A B C D, rectangle A B C D -> rectangle B A D C.
Proof.
intros A B C D HRect.
destruct (rectangle_diffs A B C D HRect) as [HAB [HAC [HAD [HBC [HBD HCD]]]]].
destruct HRect as [HPlg [HCong _]].
split; [apply plg_comm2; assumption|split; [Cong|split; auto]].
Qed.

Lemma rect_per1 : forall A B C D, rectangle A B C D -> rightAngle B A D.
Proof.
intros A B C D HRect.
apply rectangle_plg_cong in HRect; [destruct HRect as [HPlg HCong]|..].
assert (Hdup := HPlg); destruct Hdup as [_ [M [HM1 HM2]]].
destruct (plg_cases A B C D HPlg) as [HPlgs|HPlgf].
- destruct (midpoint_existence A B) as [P HP].
  destruct (midpoint_existence C D) as [Q HQ].
  destruct (half_plgs A B C D P Q M HPlgs HP HQ HM1) as [HPar [HMid _]].
  destruct (plgs_not_col A B C D HPlgs) as [HNCol1 [_ [_ HNCol4]]].
  assert (HCong' : congruent M A M B)
    by (apply cong_commutativity, (cong_cong_half_1 A M C B M D); assumption).
  assert (HPM : P <> M).
    {
    intro; subst P.
    assert (HBC : B = C)
      by (apply (symmetric_point_uniqueness A M); assumption).
    subst; apply HNCol1; Col.
    }
  assert (HAP : A <> P) by (intro; treat_equalities; Col).
  assert (HPerp : perpendicular P Q A B).
    {
    apply (perp_col4 P M A P);
    [intro; treat_equalities; auto|intro; subst; Col|Col| |Col|Col|].
    - apply midpoint_col in HMid; Col.
    - apply perp_comm, per_perp; [auto|auto|exists B; split; assumption].
    }
  apply perp_per_2, perp_sym, (cop_par_perp__perp P Q A D A B);
  [Par|assumption|Cop].
- apply plgf_char in HPlgf; [destruct HPlgf as [HCol1 [HCol2 _]]|..].
  destruct (midpoint_cong_uniqueness A C B D M) as [[HAB _]|[HAD _]];
  [Col|split; assumption|assumption|subst B|subst D]; Perp.
Qed.

Lemma rect_per2 : forall A B C D, rectangle A B C D -> rightAngle A B C.
Proof.
intros A B C D HRect; apply (rect_per1 B A D C), rect_comm2, HRect.
Qed.

Lemma rect_per3 : forall A B C D, rectangle A B C D -> rightAngle B C D.
Proof.
intros A B C D HRect; apply (rect_per1 C B A D), rect_comm2, rect_permut, HRect.
Qed.

Lemma rect_per4 : forall A B C D, rectangle A B C D -> rightAngle A D C.
Proof.
intros A B C D HRect.
apply (rect_per1 D A B C), rect_permut, rect_permut, rect_permut, HRect.
Qed.

Lemma rect_distincts : forall A B C D,
  rectangle A B C D ->
  A <> B /\ B <> C /\ C <> D /\ D <> A /\ A <> C /\ B <> D.
Proof.
intros A B C D HR.
destruct (rectangle_diffs A B C D HR) as [HAB [HAC [HAD [HBC [HBD HCD]]]]].
repeat split; auto.
Qed.

Lemma rect_perm : forall A B C D,
  rectangle A B C D ->
  rectangle A B C D /\ rectangle B C D A /\
  rectangle C D A B /\ rectangle D A B C /\
  rectangle A D C B /\ rectangle D C B A /\
  rectangle C B A D /\ rectangle B A D C.
Proof.
intros A B C D HR.
split; [assumption|].
split; [apply rect_permut; assumption|].
split; [apply rect_permut, rect_permut; assumption|].
split; [apply rect_permut, rect_permut, rect_permut; assumption|].
split; [apply rect_comm2, rect_permut, rect_permut, rect_permut; assumption|].
split; [apply rect_comm2, rect_permut, rect_permut; assumption|].
split; [apply rect_comm2, rect_permut; assumption|].
apply rect_comm2; assumption.
Qed.

Lemma plg_per_rect1_aux : forall A B C D,
  parallelogram A B C D -> rightAngle D A B ->
  parallelogram A B C D /\ congruent A C B D.
Proof.
intros A B C D HPlg HPer.
split; [assumption|].
assert (Hdup := HPlg); destruct Hdup as [_ [M [HM1 HM2]]].
destruct (plg_cases A B C D HPlg) as [HPlgs|HPlgf].
- destruct (midpoint_existence A B) as [P HP].
  destruct (midpoint_existence C D) as [Q HQ].
  destruct (half_plgs A B C D P Q M HPlgs HP HQ HM1) as [HPar [HMid _]].
  destruct (plgs_not_col A B C D HPlgs) as [HNCol1 [_ [HNCol3 HNCol4]]].
  assert (HPM : P <> M).
    {
    intro; subst P.
    assert (HBC : B = C)
      by (apply (symmetric_point_uniqueness A M); assumption).
    subst; apply HNCol1; Col.
    }
  assert (HAP : A <> P) by (intro; treat_equalities; Col).
  assert (HPerp : perpendicular P Q A B)
    by (assert_diffs; apply (cop_par_perp__perp A D P Q A B); [Par|Perp|Cop]).
  assert (HPer' : rightAngle M P A).
    {
    apply perp_per_2, (perp_col4 P Q A B);
    [auto|auto|Col| |Col|Col|assumption].
    apply midpoint_col in HMid; Col.
    }
  destruct HPer' as [B' [HB' HCong]].
  assert (HBB' : B = B')
    by (apply (symmetric_point_uniqueness A P); assumption).
  subst B'.
  apply (l2_11 A M C B M D); [apply HM1|apply HM2|Cong|].
  apply cong_transitivity with M A; [Cong|].
  apply cong_transitivity with M B; Cong.
- apply plgf_char in HPlgf;
  [destruct HPlgf as [HCol1 [HCol2 [HCong1 [HCong2 _]]]]|..].
  destruct (l8_9 D A B) as [|]; [assumption|Col|..]; treat_equalities; Cong.
Qed.

Lemma plg_per_rect1 : forall A B C D,
  parallelogramNdg A B C D -> rightAngle D A B -> rectangle A B C D.
Proof.
intros A B C D HPlgs HPer.
destruct (plgs_diff A B C D HPlgs) as [_ [HAB [HBC _]]].
destruct (plg_per_rect1_aux A B C D) as [HPlg HCong];
[apply plgs__plg; assumption|assumption|].
apply plg_cong_rectangle; assumption.
Qed.

Lemma plg_per_rect2 : forall A B C D,
  parallelogramNdg A B C D -> rightAngle C B A -> rectangle A B C D.
Proof.
intros A B C D HPlgs HPer.
apply rect_comm2, plg_per_rect1; [apply plgs_comm2|]; assumption.
Qed.

Lemma plg_per_rect3 : forall A B C D,
  parallelogramNdg A B C D -> rightAngle A D C -> rectangle A B C D.
Proof.
intros A B C D HPlgs HPer.
apply rect_permut, plg_per_rect1;
[apply plgs_permut, plgs_sym; assumption|apply l8_2; assumption].
Qed.

Lemma plg_per_rect4 : forall A B C D,
  parallelogramNdg A B C D -> rightAngle B C D -> rectangle A B C D.
Proof.
intros A B C D HPlgs HPer.
apply rect_comm2, plg_per_rect3; [apply plgs_comm2|]; assumption.
Qed.

Lemma plg_per_rect : forall A B C D,
  parallelogramNdg A B C D ->
  (rightAngle D A B \/ rightAngle C B A \/
   rightAngle A D C \/ rightAngle B C D) ->
  rectangle A B C D.
Proof.
intros A B C D HPlgs [HPer|[HPer|[HPer|HPer]]];
[apply plg_per_rect1|apply plg_per_rect2|apply plg_per_rect3
|apply plg_per_rect4]; assumption.
Qed.

Lemma rect_per : forall A B C D,
  rectangle A B C D ->
  rightAngle B A D /\ rightAngle A B C /\
  rightAngle B C D /\ rightAngle A D C.
Proof.
intros A B C D HRect; repeat split;
[apply (rect_per1 A B C D)|apply (rect_per2 A B C D)
|apply (rect_per3 A B C D)|apply (rect_per4 A B C D)]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma plgf_rect_id : forall A B C D,
  parallelogramFlat A B C D -> rectangle A B C D ->
  A = D /\ B = C \/ A = B /\ D = C.
Proof.
intros A B C D HPlgf HRect.
apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong1 [HCong2 _]]]]|..].
destruct (l8_9 A B C) as [|]; [apply (rect_per2 A B C D HRect)|Col|..];
treat_equalities; auto.
Qed.

Lemma cop_perp3__perp : forall A B C D,
  Coplanar A B C D -> perpendicular A B B C -> perpendicular B C C D ->
  perpendicular C D D A ->
  perpendicular D A A B.
Proof.
intros A B C D HCop HPerp1 HPerp2 HPerp3.
assert (HPar : parallel A B C D) by (apply (l12_9 A B C D B C); Perp; Cop).
apply perp_sym, (cop_par_perp__perp C D A B D A); [Par|Perp|Cop].
Qed.

Lemma cop_perp3__rect : forall A B C D,
  Coplanar A B C D -> perpendicular A B B C -> perpendicular B C C D ->
  perpendicular C D D A ->
  rectangle A B C D.
Proof.
intros A B C D HCop HPerp1 HPerp2 HPerp3.
assert (HNCol : ~ collinear A B C) by (assert_diffs; apply per_not_col; Perp).
assert (HPar1 : parallel A B C D) by (apply (l12_9 A B C D B C); Perp; Cop).
assert (HPerp4 : perpendicular D A A B)
  by (apply cop_perp3__perp with C; assumption).
assert (HPar2 : parallel A D B C) by (apply (l12_9 A D B C A B); Perp; Cop).
apply plg_per_rect1; [apply parallel_2_plg; assumption|Perp].
Qed.

(* Unused in GeoCoq. *)
Lemma conga_to_par_os : forall A B C D P,
  betweenNonStrict A D P -> sameSide A D B C -> congruentAngles B A P C D P ->
  parallel A B C D.
Proof.
intros A B C D P HBet HOS HCongA.
apply par_right_comm, l12_22_b with P;
[assert_diffs; apply l6_6, bet_out; Between| |assumption].
apply invert_one_side, col_one_side with D;
[Col|assert_diffs; auto|assumption].
Qed.

Lemma plg_par : forall A B C D,
  A <> B -> B <> C -> parallelogram A B C D ->
  parallel A B C D /\ parallel A D B C.
Proof.
intros A B C D HAB HBC [_ [M [HM1 HM2]]].
split; [apply (l12_17 A B C D M); assumption|].
assert (HPar := l12_17 B C D A M HBC HM2 (l7_2 M A C HM1)); Par.
Qed.

Lemma plg_par_1 : forall A B C D,
  A <> B -> B <> C -> parallelogram A B C D -> parallel A B C D.
Proof.
intros A B C D HAB HBC HPlg.
destruct (plg_par A B C D HAB HBC HPlg) as [HPar _]; exact HPar.
Qed.

Lemma plg_par_2 : forall A B C D,
  A <> B -> B <> C -> parallelogram A B C D -> parallel A D B C.
Proof.
intros A B C D HAB HBC HPlg.
destruct (plg_par A B C D HAB HBC HPlg) as [_ HPar]; exact HPar.
Qed.

Lemma plgs_pars_2 : forall A B C D,
  parallelogramNdg A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HPlgs.
destruct (plgs_par_strict A B C D HPlgs) as [_ HPars]; exact HPars.
Qed.

End Quadrilateral_inter_dec_2.

Ltac not_exist_hyp_perm_par A B C D :=
  not_exist_hyp (parallel A B C D);
  not_exist_hyp (parallel A B D C);
  not_exist_hyp (parallel B A C D);
  not_exist_hyp (parallel B A D C);
  not_exist_hyp (parallel C D A B);
  not_exist_hyp (parallel C D B A);
  not_exist_hyp (parallel D C A B);
  not_exist_hyp (parallel D C B A).

Ltac not_exist_hyp_perm_pars A B C D :=
  not_exist_hyp (parallelNonReflexive A B C D);
  not_exist_hyp (parallelNonReflexive A B D C);
  not_exist_hyp (parallelNonReflexive B A C D);
  not_exist_hyp (parallelNonReflexive B A D C);
  not_exist_hyp (parallelNonReflexive C D A B);
  not_exist_hyp (parallelNonReflexive C D B A);
  not_exist_hyp (parallelNonReflexive D C A B);
  not_exist_hyp (parallelNonReflexive D C B A).

Ltac assert_pars_1 :=
 repeat
 match goal with
      | H:parallelNonReflexive ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_par X1 X2 X3 X4;
      assert (h := par_strict_par X1 X2 X3 X4 H)

      | H : parallel ?X1 ?X2 ?X3 ?X4, H2 : collinear ?X1 ?X2 ?X5,
        H3 : ~ collinear ?X3 ?X4 ?X5 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_pars X1 X2 X3 X4;
      assert (h := par_not_col_strict X1 X2 X3 X4 X5 H H2 H3)

      | H: ?X1 <> ?X2, H2:?X2 <> ?X3, H3:parallelogram ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_par X1 X2 X3 X4;
      assert (h := plg_par_1 X1 X2 X3 X4 H H2 H3)

      | H:parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_pars X1 X2 X3 X4;
      assert (h := plgs__pars X1 X2 X3 X4 H)

      | H: ?X1 <> ?X2, H2:?X2 <> ?X3, H3:parallelogram ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_par X1 X4 X2 X3;
      assert (h := plg_par_2 X1 X2 X3 X4 H H2 H3)

      | H:parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
      let h := fresh in
      not_exist_hyp_perm_pars X1 X4 X2 X3;
      assert (h := plgs_pars_2 X1 X2 X3 X4 H)
  end.

Ltac assert_pars_perm :=
  permutation_intro_in_hyps; assert_pars_1; clean_reap_hyps.

#[global]
Hint Resolve plg_par_1 plg_par_2 plgs__pars plgs_pars_2 : par.

Section Quadrilateral_inter_dec_3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma par_cong_cong : forall A B C D,
  parallel A B C D -> congruent A B C D ->
  congruent A C B D \/ congruent A D B C.
Proof.
intros A B C D HPar HCong.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Cong|].
destruct (eq_dec_points A D) as [|HAD]; [left|].
- treat_equalities.
  assert (HCases : B = C \/ midpoint A B C) by (apply l7_20; Cong; Col).
  destruct HPar as [HPars|[_ [HCA _]]]; [exfalso; apply HPars; exists B; Col|].
  destruct HCases as [|[_ HCong']]; [treat_equalities|]; Cong.
- destruct (par_cong_mid A B C D HPar HCong) as [M [[HM1 HM2]|[HM1 HM2]]];
  [right|].
  + destruct (mid_par_cong A B C D M HAB HAD HM1 HM2) as [_ [HCong' _]]; Cong.
  + destruct (eq_dec_points A C) as [|HAC]; [treat_equalities; Cong|].
    destruct (mid_par_cong A B D C M HAB HAC HM1 HM2) as [_ [HCong' _]]; Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma col_cong_cong : forall A B C D,
  collinear A B C -> collinear A B D -> congruent A B C D ->
  congruent A C B D \/ congruent A D B C.
Proof.
intros A B C D HCol1 HCol2 HCong.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; left; Cong|].
destruct (eq_dec_points C D) as [|HCD];
[subst; exfalso; apply HAB, (cong_identity A B D HCong)|].
apply par_cong_cong; [right; repeat split; ColR|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma par_cong_cop : forall A B C D,
  parallel A B C D -> congruent A B C D -> Coplanar A B C D.
Proof.
intros A B C D HPar HCong.
destruct (par_cong_mid A B C D HPar HCong) as [M [[HM1 HM2]|[HM1 HM2]]];
exists M; right; [left|right]; split; Col.
Qed.

Lemma par_cong_plg : forall A B C D,
  parallel A B C D -> congruent A B C D ->
  parallelogram A B C D \/ parallelogram A B D C.
Proof.
intros A B C D HPar HCong.
destruct (par_distinct A B C D HPar) as [HAB HCD].
destruct (par_cong_mid A B C D HPar HCong) as [M [[HM1 HM2]|[HM1 HM2]]].
- left; apply mid_plg with M; [|assumption..].
  destruct (eq_dec_points A C) as [|HAC]; [right|left; assumption].
  intro; treat_equalities; auto.
- right; apply mid_plg with M; [|assumption..].
  destruct (eq_dec_points A D) as [|HAD]; [right|left; assumption].
  intro; treat_equalities; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma par_cong3_rect : forall A B C D,
  parallelNonReflexive A B C D -> congruent A B C D -> congruent A D B C ->
  congruent A C B D ->
  rectangle A B C D \/ rectangle A B D C.
Proof.
intros A B C D HPars HCong1 HCong2 HCong3.
destruct (par_strict_distinct A B C D HPars)
  as [HAB [HAC [HAD [HBC [HBD HCD]]]]].
destruct (par_strict_cong_mid1 A B C D HPars HCong1)
  as [[_ [M [HM1 HM2]]]|[_ [M [HM1 HM2]]]];
[left|right]; apply plg_cong_rectangle; auto; apply mid_plg with M; auto.
Qed.

Lemma pars_par_pars : forall A B C D,
  parallelNonReflexive A B C D -> parallel A D B C ->
  parallelNonReflexive A D B C.
Proof.
intros A B C D HPars [HPars'|[_ [_ [HCol _]]]]; [assumption|exfalso].
apply HPars; exists C; split; Col.
Qed.

Lemma pars_par_plg : forall A B C D,
  parallelNonReflexive A B C D -> parallel A D B C -> parallelogram A B C D.
Proof.
intros A B C D HPars HPar.
apply par_2_plg; [apply par_strict_not_col_1 with D|left|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_par_pars_not_cong : forall O A B A' B',
  onRay O A B -> onRay O A' B' -> parallelNonReflexive A A' B B' ->
  ~ congruent A A' B B'.
Proof.
intros O A B A' B' HOut1 HOut2 HPars HCong.
assert (HCol1 := out_col O A B HOut1).
assert (HCol2 := out_col O A' B' HOut2).
assert (HNCol : ~ collinear O A A').
  {
  intro HCol; apply HPars; exists O; split; [Col|].
  assert_diffs; ColR.
  }
assert (HOS : sameSide A B A' B').
  {
  apply (out_one_side_1 A B A' B' O); [|Col|assumption].
  intro; assert_diffs; apply HNCol; ColR.
  }
destruct (os_cong_par_cong_par A A' B B' HOS HCong)
  as [_ [HPars'|[_ [_ [HCol _]]]]];
[left; assumption|apply HPars'; exists O; split; Col|].
apply HNCol; assert_diffs; ColR.
Qed.

Lemma plg_uniqueness : forall A B C D D',
  parallelogram A B C D -> parallelogram A B C D' -> D = D'.
Proof.
intros A B C D D' [_ [M [HM1 HM2]]] [_ [M' [HM1' HM2']]].
assert (HMM' : M = M') by (apply (l7_17 A C); assumption).
subst M'; apply (symmetric_point_uniqueness B M); assumption.
Qed.

Lemma plgs_trans_trivial : forall A B C D B',
  parallelogramNdg A B C D -> parallelogramNdg C D A B' ->
  parallelogram A B B' A.
Proof.
intros A B C D B' HPlgs1 HPlgs2.
assert (HBB' : B = B')
  by (apply (plg_uniqueness C D A); apply plgs__plg;
      [apply plgs_permut, plgs_permut|]; assumption).
subst B'; apply plg_trivial.
destruct (plgs_diff A B C D HPlgs1) as [_ [HAB _]]; assumption.
Qed.

Lemma par_strict_trans : forall A B C D E F,
  parallelNonReflexive A B C D -> parallelNonReflexive C D E F ->
  parallel A B E F.
Proof.
intros A B C D E F HPars1 HPars2.
apply par_trans with C D; left; assumption.
Qed.

Lemma plgs_pseudo_trans : forall A B C D E F,
  parallelogramNdg A B C D -> parallelogramNdg C D E F ->
  parallelogram A B F E.
Proof.
intros A B C D E F HPlgs1 HPlgs2.
destruct (eq_dec_points A E) as [|HAE];
[subst E; apply (plgs_trans_trivial A B C D); assumption|].
destruct (plgs_par_strict A B C D HPlgs1) as [HPars1 HPars1'].
destruct (plgs_par_strict C D E F HPlgs2) as [HPars2 HPars2'].
destruct (plgs_cong A B C D HPlgs1) as [HCong1 HCong1'].
destruct (plgs_cong C D E F HPlgs2) as [HCong2 HCong2'].
assert (HNCol1 : ~ collinear A C D)
  by (intro; apply HPars1; exists A; split; Col).
assert (HNCol2 : ~ collinear E C D)
  by (intro; apply HPars2; exists E; split; Col).
assert (HPar : parallel A B E F)
  by (apply par_trans with C D; left; assumption).
destruct (cop_dec C D A E) as [HCop|HNCop].
- destruct (segment_construction D C D C) as [D' [HBet HCong3]].
  assert (HCD' : C <> D') by (intro; treat_equalities; apply HNCol1; Col).
  assert (HCongA1 : congruentAngles A D D' B C D')
    by (apply par_preserves_conga_os; [Par|assumption..|apply l12_6; Par]).
  assert (HCongA2 : congruentAngles E D D' F C D')
    by (apply par_preserves_conga_os; [Par|assumption..|apply l12_6; Par]).
  assert (HCongA : congruentAngles A D E B C F).
    {
    destruct (cop__one_or_two_sides C D A E HCop HNCol1 HNCol2)
      as [HTS|HOS].
    - assert (HTS' : oppositeSides C D B F)
        by (apply l9_8_2 with A; [|apply l12_6; Par];
            apply l9_2, l9_8_2 with E; [Side|apply l12_6; Par]).
      apply (l11_22a A D E D' B C F D').
      split; [apply col_two_sides with C; [Col|intro; treat_equalities; Col
                                          |Side]|].
      split; [apply col_two_sides with D; Col|split; [assumption|CongA]].
    - apply (l11_22b A D E D' B C F D').
      split; [apply col_one_side with C; [Col|intro; treat_equalities; Col
                                         |Side]|].
      split; [|split; [assumption|CongA]].
      apply col_one_side with D; [Col|auto|].
      apply one_side_transitivity with A;
      [apply one_side_symmetry, l12_6; Par|].
      apply one_side_transitivity with E; [assumption|apply l12_6; assumption].
    }
  assert (HCong : congruent A E B F)
    by (apply (cong2_conga_cong A D E B C F); Cong).
  destruct (col_dec A B F) as [HCol|HNCol].
  + destruct HPar as [HPars|[_ [HEF [HCol3 HCol4]]]];
    [exfalso; apply HPars; exists F; split; Col|].
    apply plgf__plg, plgf_char; repeat split;
    [Col|ColR|apply cong_transitivity with C D; Cong|Cong|].
    destruct (eq_dec_points A F) as [|HAF]; [right|left; assumption].
    intro; subst F E.
    destruct (plgs_not_comm A B C D HPlgs1) as [_ HN].
    apply HN, plgs_permut, plgs_permut, HPlgs2.
  + destruct (cong3_par2_par A D E B C F) as [HPar'|[HN|HN]];
    [assumption|repeat split; Cong|Par|Par| |exfalso; apply HN; Par..].
    apply par_2_plg; [Col|Par|Par].
- destruct (par_cong_plg A B E F HPar) as [HPlg|];
  [apply cong_transitivity with C D; Cong| |assumption].
  exfalso.
  assert (HOS : sameSide A E B F).
    {
    apply (cop3_osp__os A D E); Cop.
    assert (HNCol3 : ~ collinear D A B)
      by (intro; apply HPars1; exists D; split; Col).
    apply osp_transitivity with C.
    - apply cop2_os__osp with A D; [|Cop..|apply l12_6; Par].
      intro; apply HNCop, coplanar_perm_12, coplanar_trans_1 with B; Col; Cop.
    - apply cop2_os__osp with D E; [|Cop..|apply l12_6; Par].
      intro; apply HNCop, coplanar_perm_12, coplanar_trans_1 with C; Col; Cop.
    }
  apply (l9_9 A E B F); [|assumption].
  destruct HPlg as [_ [M [HM1 HM2]]].
  repeat split; [apply one_side_not_col123 in HOS; Col
                |apply one_side_not_col124 in HOS; Col|].
  exists M; split; [Col|Between].
Qed.

Lemma plgf_plgs_trans : forall A B C D E F,
  A <> B -> parallelogramFlat A B C D -> parallelogramNdg C D E F ->
  parallelogramNdg A B F E.
Proof.
intros A B C D E F HAB HPlgf HPlgs.
destruct (plgs_par_strict C D E F HPlgs) as [HPars _].
destruct (plgs_cong C D E F HPlgs) as [HCong _].
pose proof HPlgf as HPlgf'.
apply plgf_char in HPlgf'; [destruct HPlgf' as [HCol1 [HCol2 [HCong' _]]]|..].
assert (HCD : C <> D) by (apply par_strict_distinct in HPars; tauto).
assert (HPars' : parallelNonReflexive A B E F).
  {
  apply par_strict_symmetry.
  apply (par_strict_col2_par_strict E F C D); Par; ColR.
  }
assert (HCong'' : congruent A B E F)
  by (apply cong_transitivity with C D; assumption).
assert (HNCol1 := par_strict_not_col_1 A B E F HPars').
assert (HNCol2 := par_strict_not_col_3 A B E F HPars').
assert (HNCol3 := par_strict_not_col_4 A B E F HPars').
destruct (cop__one_or_two_sides A E B F) as [HTS|HOS];
[apply pars__coplanar in HPars'; Cop|Col|Col| |].
- exfalso.
  destruct (par_cong_mid_ts A B E F HPars' HCong'' HTS) as [M [HM1 HM2]].
  destruct (plg_cases A B D C) as [HPlgs'|HPlgf'];
  [apply (plgs_pseudo_trans A B E F C D);
   [apply mid_plgs with M|apply plgs_sym]; assumption| |].
  + apply (col_not_plgs A B D C); Col.
  + apply (proj1 (plgf_not_comm A B C D HAB HPlgf)); assumption.
- destruct (par_cong_mid_os A B E F HPars' HCong'' HOS) as [M [HM1 HM2]].
  apply mid_plgs with M; assumption.
Qed.

Lemma plgf_plgf_plgf : forall A B C D E F,
  A <> B -> parallelogramFlat A B C D -> parallelogramFlat C D E F ->
  parallelogramFlat A B F E.
Proof.
intros A B C D E F HAB HPlgf1 HPlgf2.
pose proof HPlgf1 as HPlgf1'.
apply plgf_char in HPlgf1'; [destruct HPlgf1' as [HCol1 [HCol2 [HCong1 _]]]|..].
pose proof HPlgf2 as HPlgf2'.
apply plgf_char in HPlgf2'; [destruct HPlgf2' as [HCol3 [HCol4 [HCong2 _]]]|..].
assert (HCD : C <> D)
  by (intro; subst; apply HAB, (cong_identity A B D HCong1)).
assert (HEF : E <> F) by (intro; treat_equalities; easy).
destruct (plgs_existence C D HCD) as [D' [C' HPlgs]].
assert (HPlgs1 : parallelogramNdg A B C' D')
  by (apply (plgf_plgs_trans A B C D); assumption).
assert (HPlgs2 : parallelogramNdg E F C' D')
  by (apply (plgf_plgs_trans E F C D); [auto|apply plgf_sym|]; assumption).
destruct (plg_cases A B F E) as [[_ HNCol]|]; [|exfalso|assumption].
- apply (plgs_pseudo_trans A B C' D'); [|apply plgs_sym]; assumption.
- apply HNCol; ColR.
Qed.

Lemma plg_pseudo_trans : forall A B C D E F,
  parallelogram A B C D -> parallelogram C D E F ->
  parallelogram A B F E \/ (A = B /\ C = D /\ E = F /\ A = E).
Proof.
intros A B C D E F HPlg1 HPlg2.
destruct (eq_dec_points A B) as [|HAB].
- subst B.
  destruct (plg_cases A A C D HPlg1) as [[_ HNCol]|HPlgf1];
  [exfalso; apply HNCol; Col|].
  destruct (plgf_trivial_neq A C D HPlgf1) as [HCD HAC]; subst D.
  destruct (plg_cases C C E F HPlg2) as [[_ HNCol]|HPlgf2];
  [exfalso; apply HNCol; Col|].
  destruct (plgf_trivial_neq C E F HPlgf2) as [HEF HCE]; subst F.
  destruct (eq_dec_points A E) as [|HAE];
  [right; repeat split; auto|left; apply plg_trivial1, HAE].
- assert (HCD : C <> D)
    by (intro; subst; apply HAB, (cong_identity A B D);
        apply (plg_cong_1 A B D D HPlg1)).
  assert (HEF : E <> F)
    by (intro; subst; apply HCD, (cong_identity C D F);
        apply (plg_cong_1 C D F F HPlg2)).
  left.
  destruct (plg_cases A B C D HPlg1) as [HPlgs1|HPlgf1];
  destruct (plg_cases C D E F HPlg2) as [HPlgs2|HPlgf2].
  + apply (plgs_pseudo_trans A B C D); assumption.
  + apply plgs__plg, plgs_sym, (plgf_plgs_trans F E D C B A); [auto| |].
    * apply plgf_comm2, plgf_sym, HPlgf2.
    * apply plgs_comm2, plgs_sym, HPlgs1.
  + apply plgs__plg, (plgf_plgs_trans A B C D E F); assumption.
  + apply plgf__plg, (plgf_plgf_plgf A B C D E F); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma Square_Rhombus : forall A B C D, square A B C D -> rhombus A B C D.
Proof.
intros A B C D HSq.
split; [apply Square_Parallelogram, HSq|destruct HSq as [_ HCong]; exact HCong].
Qed.

(* Unused in GeoCoq. *)
Lemma plgs_in_angle : forall A B C D,
  parallelogramNdg A B C D -> insideAngle D A B C.
Proof.
intros A B C D HPlgs.
destruct (plgs_diff A B C D HPlgs) as [_ [HAB [HBC [_ [_ [_ HBD]]]]]].
assert (Hdup := HPlgs); destruct Hdup as [[_ [M [HM1 HM2]]] _].
assert (HBM : B <> M) by (intro; treat_equalities; auto).
repeat split; auto; exists M; split; [Between|right].
repeat split; auto; left; Between.
Qed.

Lemma par_par_cong_cong_parallelogram : forall A B C D,
  B <> D -> congruent A B C D -> congruent B C D A ->
  parallel B C A D -> parallel A B C D ->
  parallelogram A B C D.
Proof.
intros A B C D HBD HCong1 HCong2 HPar1 HPar2.
destruct (par_cong_plg A B C D HPar2 HCong1) as [|HPlg1]; [assumption|].
destruct (par_cong_plg B C A D HPar1) as [HPlg2|HPlg2]; [Cong| |].
- exfalso; destruct (plg_not_comm D B C A) as [HN _];
  [auto|do 3 apply plg_permut; assumption|].
  apply HN, plg_comm2, plg_permut, HPlg1.
- do 3 apply plg_permut; assumption.
Qed.

Lemma degenerated_rect_eq : forall A B C, rectangle A B B C -> A = C.
Proof.
intros A B C [_ [_ [_ HBB]]]; exfalso; apply HBB; reflexivity.
Qed.

Lemma rect_2_rect : forall A B C1 C2 D1 D2,
  C1 <> C2 -> rectangle A B C1 D1 -> rectangle A B C2 D2 ->
  rectangle C1 D1 D2 C2.
Proof.
intros A B C1 C2 D1 D2 HC1C2 HRect1 HRect2.
destruct (rectangle_diffs A B C1 D1 HRect1) as [HAB [_ [_ [HBC1 [_ HC1D1]]]]].
destruct (rectangle_diffs A B C2 D2 HRect2) as [_ [_ [_ [HBC2 [_ HC2D2]]]]].
assert (HPlg1 := Rectangle_Parallelogram A B C1 D1 HRect1).
assert (HPlg2 := Rectangle_Parallelogram A B C2 D2 HRect2).
assert (HPer1 := rect_per2 A B C1 D1 HRect1).
assert (HPer2 := rect_per2 A B C2 D2 HRect2).
assert (HNCol1 : ~ collinear A B C1) by (apply per_not_col; auto).
assert (HNCol2 : ~ collinear A B C2) by (apply per_not_col; auto).
assert (HPlg : parallelogram D2 C2 C1 D1).
  {
  apply plgs_pseudo_trans with B A.
  - apply plgs_permut, plgs_permut, plgs_comm2; split; assumption.
  - apply plgs_comm2; split; assumption.
  }
assert (HPer : rightAngle C1 C2 D2).
  {
  destruct (cop_dec A B C1 C2) as [HCop|HNCop].
  - apply perp_per_1, perp_sym, cop_par_perp__perp with A B;
    [apply plg_par_1 in HPlg2; Par| |Cop].
    assert (HCol : collinear C1 C2 B)
      by (apply cop_per2__col with A; Perp; Cop).
    apply perp_col0 with B C1; Col; apply per_perp in HPer1; Perp.
  - destruct (rect_per A B C2 D2 HRect2) as [_ [_ [HPer3 _]]].
    destruct (eq_dec_points C2 D2) as [|HC2D2']; [subst; Perp|].
    assert (HOrth : Orth_at C2 B C1 C2 C2 D2);
    [|destruct HOrth as [_ [_ [_ [_ HOrth]]]]; apply HOrth; Col; Cop].
    apply l11_61_bis with B A; Perp; Cop.
    apply l11_60_bis; Perp; Cop.
    apply ncop__ncol with A; Cop.
  }
destruct (plg_per_rect1_aux C2 D2 D1 C1) as [_ HCong];
[apply plg_comm2; assumption|assumption|].
apply plg_cong_rectangle; [apply plg_sym; assumption|Cong|assumption|].
intro; subst D2; destruct (plg_mid D1 C2 C1 D1 HPlg) as [M [HM1 HM2]].
treat_equalities; auto.
Qed.

Lemma ncol123_plg__plgs : forall A B C D,
  ~ collinear A B C -> parallelogram A B C D -> parallelogramNdg A B C D.
Proof.
intros A B C D HNCol HPlg; split; assumption.
Qed.

Lemma ncol124_plg__plgs : forall A B C D,
  ~ collinear A B D -> parallelogram A B C D -> parallelogramNdg A B C D.
Proof.
intros A B C D HNCol HPlg.
destruct (plg_cases A B C D HPlg) as [|HPlgf]; [assumption|exfalso].
apply plgf_char in HPlgf; [destruct HPlgf as [_ [HCol _]]|..]; contradiction.
Qed.

Lemma plg_per_rect1_neq : forall A B C D,
  parallelogram A B C D -> A <> B -> A <> D -> rightAngle D A B ->
  rectangle A B C D.
Proof.
intros A B C D HPlg HAB HAD HPer.
apply plg_per_rect1; [apply ncol124_plg__plgs|]; [|assumption..].
assert (HNCol : ~ collinear D A B) by (apply per_not_col; auto); Col.
Qed.

Lemma plg_per_rect2_neq : forall A B C D,
  parallelogram A B C D -> A <> B -> B <> C -> rightAngle C B A ->
  rectangle A B C D.
Proof.
intros A B C D HPlg HAB HBC HPer.
apply plg_per_rect2; [apply ncol123_plg__plgs|]; [|assumption..].
assert (HNCol : ~ collinear C B A) by (apply per_not_col; auto); Col.
Qed.

Lemma rect_par : forall A B C D,
  rectangle A B C D -> parallel A B C D /\ parallel A D B C.
Proof.
intros A B C D HR.
destruct (rect_distincts A B C D HR) as [HAB [HBC [_ [_ [_ HBD]]]]].
apply plg_par;
[assumption|assumption|apply Rectangle_Parallelogram; assumption].
Qed.

Lemma rect_par1 : forall A B C D,
  rectangle A B C D -> parallel A B C D.
Proof.
intros A B C D HR; destruct (rect_par A B C D HR) as [HPar _]; exact HPar.
Qed.

Lemma rect_par2 : forall A B C D,
  rectangle A B C D -> parallel A D B C.
Proof.
intros A B C D HR; destruct (rect_par A B C D HR) as [_ HPar]; exact HPar.
Qed.

Lemma per_rect_exists : forall A B C,
  A <> B -> B <> C -> rightAngle A B C -> exists D, rectangle A B C D.
Proof.
intros A B C HAB HBC HPer.
destruct (plg_existence A B C) as [D HPlg]; [assumption|].
exists D.
apply plg_per_rect2_neq; [assumption|assumption|assumption|].
apply l8_2; assumption.
Qed.

Lemma rect2_col : forall A B B' C C' D,
  rectangle A B C D -> rectangle A B' C' D -> collinear A B B' ->
  collinear D C C'.
Proof.
intros A B B' C C' D HR1 HR2 HCol.
assert (HAB : A <> B) by (apply (rect_distincts A B C D HR1)).
assert (HPar1 : parallel A B C D) by (apply rect_par1; assumption).
assert (HPar2 : parallel A B' C' D) by (apply rect_par1; assumption).
assert (HPar3 : parallel C D A B) by (apply par_symmetry; assumption).
assert (HPar4 : parallel C' D A B') by (apply par_symmetry; assumption).
assert (HParCD : parallel C D C' D).
  {
  apply par_trans with A B; [assumption|].
  apply par_trans with A B'; [|assumption].
  destruct (eq_dec_points B B') as [|HBB'].
  - subst B'; apply par_reflexivity, HAB.
  - assert (HParBB : parallel A B B B')
    by (apply col_par; [assumption|assumption|Col]).
    apply (par_col4__par A B B B' A B A B').
    + assumption.
    + apply (rect_distincts A B' C' D HR2).
    + exact HParBB.
    + Col.
    + Col.
    + Col.
    + Col.
  }
apply par_id, par_left_comm, par_right_comm, HParCD.
Qed.

Lemma ncol134_plg__plgs : forall A B C D,
  ~ collinear A C D -> parallelogram A B C D -> parallelogramNdg A B C D.
Proof.
intros A B C D HNCol HPlg.
destruct (plg_cases A B C D HPlg) as [|HPlgf]; [assumption|exfalso].
apply HNCol; apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong _]]]|..].
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Col|ColR].
Qed.

Lemma ncol234_plg__plgs : forall A B C D,
  ~ collinear B C D -> parallelogram A B C D -> parallelogramNdg A B C D.
Proof.
intros A B C D HNCol HPlg.
destruct (plg_cases A B C D HPlg) as [|HPlgf]; [assumption|exfalso].
apply HNCol; apply plgf_char in HPlgf;
[destruct HPlgf as [HCol1 [HCol2 [HCong _]]]|..].
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Col|ColR].
Qed.

Lemma ncol123_plg__pars1234 : forall A B C D,
  ~ collinear A B C -> parallelogram A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D HNCol HPlg; apply plgs__pars, ncol123_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol124_plg__pars1234 : forall A B C D,
  ~ collinear A B D -> parallelogram A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D HNCol HPlg; apply plgs__pars, ncol124_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol134_plg__pars1234 : forall A B C D,
  ~ collinear A C D -> parallelogram A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D HNCol HPlg; apply plgs__pars, ncol134_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol234_plg__pars1234 : forall A B C D,
  ~ collinear B C D -> parallelogram A B C D -> parallelNonReflexive A B C D.
Proof.
intros A B C D HNCol HPlg; apply plgs__pars, ncol234_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol123_plg__pars1423 : forall A B C D,
  ~ collinear A B C -> parallelogram A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HNCol HPlg; apply plgs_pars_2, ncol123_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol124_plg__pars1423 : forall A B C D,
  ~ collinear A B D -> parallelogram A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HNCol HPlg; apply plgs_pars_2, ncol124_plg__plgs; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ncol134_plg__pars1423 : forall A B C D,
  ~ collinear A C D -> parallelogram A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HNCol HPlg; apply plgs_pars_2, ncol134_plg__plgs; assumption.
Qed.

Lemma ncol234_plg__pars1423 : forall A B C D,
  ~ collinear B C D -> parallelogram A B C D -> parallelNonReflexive A D B C.
Proof.
intros A B C D HNCol HPlg; apply plgs_pars_2, ncol234_plg__plgs; assumption.
Qed.

Lemma sac_plg : forall A B C D, saccheri A B C D -> parallelogram A B C D.
Proof.
intros A B C D HSac.
apply par_2_plg;
[apply par_strict_not_col_1 with D, sac__pars1234, HSac
|apply sac__par1234, HSac|apply sac__par1423, HSac].
Qed.

Lemma sac_rectangle : forall A B C D, saccheri A B C D -> rectangle A B C D.
Proof.
intros A B C D HSac.
assert (HNCol := par_strict_not_col_1 A B C D (sac__pars1234 A B C D HSac)).
apply plg_per_rect1;
[apply ncol123_plg__plgs; [assumption|apply sac_plg, HSac]|].
destruct HSac as [HPer _]; Perp.
Qed.

Lemma exists_square : forall A B, A <> B -> exists C D, square A B C D.
Proof.
intros A B HAB.
destruct (exists_cong_per A B A B) as [C [HPer HCong]].
destruct (per__ex_saccheri B C A) as [D HSac];
[Perp|assert_diffs; auto|auto|].
exists C, D; split; [do 3 apply rect_permut; apply sac_rectangle, HSac|Cong].
Qed.

End Quadrilateral_inter_dec_3.

Section Quadrilateral_inter_dec_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma perp3__perp : forall A B C D,
  perpendicular A B B C -> perpendicular B C C D -> perpendicular C D D A ->
  perpendicular D A A B.
Proof.
intros A B C D; apply cop_perp3__perp, all_coplanar.
Qed.

(* Unused in GeoCoq. *)
Lemma perp3__rect : forall A B C D,
  perpendicular A B B C -> perpendicular B C C D -> perpendicular C D D A ->
  rectangle A B C D.
Proof.
intros A B C D; apply cop_perp3__rect, all_coplanar.
Qed.

End Quadrilateral_inter_dec_2D.

(** Closes a goal rectangle A B C D from a hypothesis stating that a
    permutation of A B C D (dihedral symmetry) is a rectangle. *)
Ltac Rect :=
  solve [assumption
        |match goal with
         | H : rectangle ?A ?B ?C ?D |- rectangle _ _ _ _ =>
             let HP := fresh in
             pose proof (rect_perm A B C D H) as HP;
             decompose [and] HP; assumption
         end].

Section Quadrilateral_inter_dec_4.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma rect_cong : forall A B C D,
  rectangle A B C D -> congruent A B C D /\ congruent A D B C.
Proof. intros A B C D HR; apply plg_cong, Rectangle_Parallelogram, HR. Qed.

Lemma rect_extend__rect : forall G H I J P Q,
  betweenNonStrict G P H -> betweenNonStrict J Q I -> congruent G P J Q ->
  G <> P -> rectangle P H I Q ->
  rectangle J G P Q.
Proof.
intros G H I J P Q HB1 HB2 HC HGP HR.
destruct (rectangle_diffs P H I Q HR) as [HPH [_ [_ [HHI _]]]].
- apply rect_permut, sac_rectangle; split; [|split; [|split]]; Cong.
  + apply l8_3 with I; [apply rect_per3 with H, rect_permut; auto| |Col].
    intro H0; treat_equalities.
    apply rect_permut, degenerated_rect_eq in HR; auto.
  + apply l8_2, l8_3 with H; [apply rect_per1 with I|..]; Col.
  + assert (HNC1 : ~ collinear P Q H).
      {
      cut (~ collinear H P Q); [Col|apply per_not_col; [auto|..]].
      - intro H0; treat_equalities.
        apply rect_permut, rect_permut, degenerated_rect_eq in HR; auto.
      - apply rect_per1 with I; auto.
      }
    assert (HNC2 : ~ collinear P Q I).
      {
      apply per_not_col; [assert_diffs; auto| |apply rect_per4 with H; auto].
      intro H0; treat_equalities.
      apply rect_permut, degenerated_rect_eq in HR; auto.
      }
    apply l9_8_1 with I; [|apply l9_2, l9_8_2 with H].
    * split; [intro; apply HNC2; ColR|].
      split; [Col|exists Q; split; [Col|Between]].
    * split; [Col|split; [intro; apply HNC1; ColR|]].
      exists P; split; [Col|Between].
    * apply l12_6, par_not_col_strict with H; Col.
      apply rect_par in HR; spliter; Par.
Qed.

Lemma Bet_Rect2__Bet : forall A B C D E F,
  betweenNonStrict B C E ->
  rectangle A B C D -> rectangle D C E F ->
  betweenNonStrict A D F.
Proof.
intros A B C D E F HB HR1 HR2.
elim (eq_dec_points A D); [intro; treat_equalities; Between|intro HAD].
elim (eq_dec_points D F); [intro; treat_equalities; Between|intro HDF].
elim (eq_dec_points A B); [intro|intro HAB].
- apply rect_cong in HR1.
  apply rect_cong in HR2.
  spliter; treat_equalities; Between.
- assert (HBC : B <> C).
    {
    apply rect_cong in HR1.
    apply rect_cong in HR2.
    intro H; spliter; treat_equalities; auto.
    }
  assert (HCD : C <> D).
    {
    apply rect_cong in HR1.
    apply rect_cong in HR2.
    intro H; spliter; treat_equalities; auto.
    }
  assert (HCE : C <> E).
    {
    apply rect_cong in HR1.
    apply rect_cong in HR2.
    intro H; spliter; treat_equalities; auto.
    }
  apply col_two_sides_bet with C; [apply par_id|].
  + apply rect_par in HR1; auto.
    spliter; apply par_trans with B C; Par.
    apply rect_par in HR2; auto.
    apply par_col4__par with C E D F; Col; spliter; Par.
  + assert (HNC1 : ~ collinear B C D)
      by (apply per_not_col; auto; apply rect_per3 with A; auto).
    assert (HNC2 : ~ collinear D C E)
      by (apply per_not_col; auto; apply rect_per2 with F; auto).
    apply l9_8_2 with B; [apply l9_2, l9_8_2 with E|]; [|apply l12_6..].
    * split; [Col|split; [Col|exists C; split; [Col|Between]]].
    * apply par_not_col_strict with E; [|Col..].
      apply rect_par in HR2; spliter; Par.
    * apply par_not_col_strict with B; [|Col..].
      apply rect_par in HR1; spliter; Par.
Qed.

Lemma extent_rect : forall A B C D E F,
  betweenNonStrict B C E ->
  rectangle A B C D -> rectangle D C E F ->
  rectangle A B E F.
Proof.
intros A B C D E F HB1 HR1 HR2.
destruct (rectangle_diffs A B C D HR1) as [HAB [_ [_ [HBC _]]]].
destruct (rectangle_diffs D C E F HR2) as [_ [_ [_ [HCE _]]]].
assert (HB2 : betweenNonStrict A D F)
  by (apply Bet_Rect2__Bet with B C E; assumption).
assert (HPer : rightAngle A B C) by (apply rect_per2 with D; auto).
  assert (HCD : C <> D).
  {
  apply rect_cong in HR1.
  intro H; spliter; treat_equalities; auto.
  }
  apply plg_per_rect2_neq;
  [apply pars_par_plg|assert_diffs; auto|assert_diffs; auto|apply l8_3 with C;
   Col; Perp].
  + apply par_not_col_strict with E; [|Col|].
    * apply rect_par in HR1; auto.
      apply rect_par in HR2; auto.
      spliter; apply par_trans with C D; Par.
    * apply per_not_col in HPer; auto; intro; apply HPer; ColR.
  + apply par_col4__par with A D B C; Col; [intro|assert_diffs; auto|].
    * apply rect_cong in HR1.
      apply rect_cong in HR2.
      spliter; treat_equalities; auto.
    * apply rect_par in HR1; spliter; Par.
Qed.

End Quadrilateral_inter_dec_4.