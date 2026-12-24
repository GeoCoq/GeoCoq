(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Tarski_dev.Ch13_5_Pappus_Pascal.

Section Desargues_Hessenberg.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma pappus : forall X Y X' Y' P Q R P' Q' R',
  X <> Y -> X' <> Y' -> Coplanar X Y X' Y' ->
  collinear X Y P -> collinear X Y Q -> collinear X Y R ->
  collinear X' Y' P' -> collinear X' Y' Q' -> collinear X' Y' R' ->
  ~ collinear X Y P' -> ~ collinear X Y Q' -> ~ collinear X Y R' ->
  ~ collinear X' Y' P -> ~ collinear X' Y' Q -> ~ collinear X' Y' R ->
  parallel Q R' R Q' -> parallel R P' P R' -> parallel P Q' Q P'.
Proof.
intros X Y X' Y' P Q R P' Q' R' HXY HX'Y' HCop HP HQ HR HP' HQ' HR'
       HN1 HN2 HN3 HN4 HN5 HN6 HPar1 HPar2.
destruct (par_dec X Y X' Y') as [HPar|HNPar].
- assert (HPs : parallelNonReflexive X Y X' Y')
    by (destruct HPar as [|[_ [_ [? ?]]]];
        [assumption|exfalso; apply HN1; ColR]).
  assert (HO : exists O, collinear X Y O /\ O <> P)
    by (destruct (eq_dec_points X P); [exists Y; subst|exists X]; split; Col).
  assert (HO' : exists O', collinear X' Y' O' /\ O' <> P')
    by (destruct (eq_dec_points X' P'); [exists Y'; subst|exists X'];
        split; Col).
  destruct HO as [O [HO1 HO2]]; destruct HO' as [O' [HO'1 HO'2]].
  apply par_right_comm, (l13_14 O P Q R O' P' Q' R'); Par; try ColR.
  apply (par_strict_col4__par_strict X Y X' Y'); auto.
- destruct (cop_npar__inter_exists X Y X' Y' HCop HNPar) as [O [HO1 HO2]].
  assert (HD : P <> O /\ Q <> O /\ R <> O /\ P' <> O /\ Q' <> O /\ R' <> O)
    by (repeat split; intro; subst; Col).
  destruct HD as [HPO [HQO [HRO [HP'O [HQ'O HR'O]]]]].
  apply (l13_11 P Q R P' Q' R' O); try assumption; try ColR.
  intro; apply HN1; ColR.
Qed.

Lemma l13_15_1 : forall A B C A' B' C' O,
  ~ collinear A B C -> ~ parallel O B A C -> Coplanar O B A C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C'->
  collinear O A A' -> collinear O B B' -> collinear O C C' ->
  parallel B C B' C'.
Proof.
intros A B C A' B' C' O HNC HNPar HCop HP1 HP2 HCol1 HCol2 HCol3.
assert (HN1 := par_strict_not_col_1 A B A' B' HP1).
assert (HN2 := par_strict_not_col_4 A B A' B' HP1).
assert (HN3 := par_strict_not_col_3 A B A' B' HP1).
assert (HN4 := par_strict_not_col_2 A B A' B' HP1).
assert (HN5 := par_strict_not_col_1 A C A' C' HP2).
assert (HN7 := par_strict_not_col_3 A C A' C' HP2).
destruct (par_strict_distinct A B A' B' HP1)
  as [HAB [HAA' [HAB' [HBA' [HBB' HA'B']]]]].
destruct (par_strict_distinct A C A' C' HP2)
  as [HAC [_ [HAC' [HCA' [HCC' HA'C']]]]].
assert (HAO : A <> O) by (intro; subst; apply HN2; Col).
assert (HNOAB : ~ collinear O A B) by (intro; apply HN1; ColR).
assert (HNOAC : ~ collinear O A C) by (intro; apply HN5; ColR).
assert (HNC' : ~ collinear A' B' C').
  {
  intro HC; apply HNC.
  assert (HPar : parallel A C A B)
    by (apply par_trans with A' C';
        [Par|apply par_col_par_2 with B'; Col; Par]).
  apply par_id in HPar; Col.
  }
assert (HA'O : A' <> O) by (intro; subst; apply HN4; Col).
assert (HB'O : B' <> O) by (intro; subst; apply HN3; Col).
assert (HOB : O <> B) by (intro; subst; apply HNOAB; Col).
assert (HOC : O <> C) by (intro; subst; apply HNOAC; Col).
destruct (col_dec O B C) as [HOBC|HNOBC];
[right; repeat split; [intro; subst; Col..|ColR|ColR]|].
assert (HPl : forall P, collinear O A P \/ collinear O B P \/ collinear O C P ->
                Coplanar O A B P).
  {
  intros P [HP|[HP|HP]]; [Cop|Cop|].
  apply col_cop2__cop with O C; [auto|Cop|Cop|Col].
  }
assert (HPl2 : forall P Q R S, Coplanar O A B P -> Coplanar O A B Q ->
                 Coplanar O A B R -> Coplanar O A B S -> Coplanar P Q R S)
  by (intros; apply coplanar_pseudo_trans with O A B; Col).
destruct (parallel_existence O B A) as [X [Y [HXY [HPXY HAXY]]]]; [auto|].
assert (HCopX : Coplanar O A B X)
  by (assert (Coplanar O B X A) by (apply col_cop__cop with Y; Col; Cop); Cop).
assert (HCopY : Coplanar O A B Y)
  by (assert (Coplanar O B Y A) by (apply col_cop__cop with X; Col; Cop); Cop).
destruct (cop_npar__inter_exists X Y A' C') as [L [HL1 HL2]];
[apply HPl2; first [assumption|apply HPl; Col]| |].
  {
  intro HPar; apply HNPar, par_trans with X Y; [|apply par_trans with A' C'];
  Par.
  }
assert (HAL : A <> L) by (intro; subst; apply HN7; Col).
assert (HCopL : Coplanar O A B L) by (apply col_cop2__cop with X Y; Col).
assert (HPar0 : parallel A L O B)
  by (apply par_symmetry, par_col2_par with X Y; Col).
assert (HPS1 : parallelNonReflexive A L O B').
  {
  apply par_not_col_strict with O; [apply par_col2_par with O B; Col|Col|].
  intro HC; apply HNOAB.
  assert (HC' : collinear A L B) by (apply not_strict_par2 with O O; Col).
  ColR.
  }
assert (HN9 := par_strict_not_col_1 A L O B' HPS1).
assert (HN10 := par_strict_not_col_2 A L O B' HPS1).
assert (HN11 := par_strict_not_col_4 A L O B' HPS1).
destruct (cop_npar__inter_exists A L O C) as [M [HM1 HM2]];
[apply HPl2; first [assumption|apply HPl; Col]| |].
  {
  intro HPar; apply HNOBC.
  assert (HPar' : parallel O B O C) by (apply par_trans with A L; Par).
  apply par_id in HPar'; Col.
  }
assert (HAM : A <> M) by (intro; subst; apply HNOAC; Col).
assert (HLA' : L <> A') by (intro; subst; apply HN9; ColR).
assert (HLB' : L <> B') by (intro; subst; apply HNC'; Col).
assert (HNLB'A' : ~ collinear L B' A') by (intro; apply HNC'; ColR).
destruct (cop_npar__inter_exists A B L B') as [N [HN'1 HN'2]];
[apply HPl2; first [assumption|apply HPl; Col]| |].
  {
  intro HPar; apply HNLB'A'.
  apply not_strict_par1 with B' B';
  [apply par_trans with A B; [Par|left; assumption]|Col|Col].
  }
assert (HAN : A <> N) by (intro; subst; apply HN11; Col).
assert (HPar1 : parallel O N A C).
  {
  apply par_trans with A' C'; [|Par].
  apply par_col2_par with L A'; [auto| |Col|Col].
  apply par_right_comm, (pappus O A L B' O A' A L N B'); Col.
  - apply HPl2; first [assumption|apply HPl; Col].
  - intro; apply HNOAB; ColR.
  - intro; apply HNOAB; ColR.
  - apply par_symmetry, par_col_par_2 with B; [auto|Col|left; assumption].
  - left; assumption.
  }
assert (HNOCN : ~ collinear O C N).
  {
  intro HC; apply HNOAC.
  assert (HPar : parallel C O C A)
    by (apply par_comm, par_col_par_2 with N; Col).
  apply par_id in HPar; Col.
  }
assert (HPar2 : parallel N M B C).
  {
  apply (pappus A B O C N B A C M O); Col;
  [Cop| |apply par_symmetry, par_col_par_2 with L; [auto|Col|Par]|Par].
  intro; apply HN9, not_strict_par1 with B B; [assumption|ColR|Col].
  }
assert (HPar3 : parallel N M B' C').
  {
  assert (HNOCA' : ~ collinear O C A') by (intro; apply HNOAC; ColR).
  destruct (eq_dec_points L C') as [|HLC'].
    {
    subst L; assert (HMC' : M = C') by (apply (l6_21 O C A C'); Col).
    subst M; right; repeat split; [intro; subst; apply HNOCN; Col|auto|Col|Col].
    }
  assert (HNOCL : ~ collinear O C L)
    by (intro; apply HLC', (l6_21 O C A' C'); Col).
  assert (HLM : L <> M) by (intro; subst M; apply HNOCL; Col).
  apply (pappus L B' O C N B' L C' M O); Col.
  - apply HPl2; first [assumption|apply HPl; Col].
  - intro; apply HNC'; ColR.
  - intro; apply HN11; ColR.
  - intro; apply HNOBC; ColR.
  - apply par_col2_par with A L;
    [auto|apply par_symmetry, par_col2_par with O B; Col|Col|Col].
  - apply par_symmetry, par_col2_par with A' C';
    [auto|apply par_trans with A C; [Par|left; assumption]|Col|Col].
  }
apply par_trans with N M; Par.
Qed.

Lemma l13_15_2_aux : forall A B C A' B' C' O,
  ~ collinear A B C -> ~ parallel O A B C -> parallel O B A C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  collinear O A A' -> collinear O B B' -> collinear O C C' ->
  parallel B C B' C'.
Proof.
intros A B C A' B' C' O HNC HNPar HPar HPs1 HPs2 HC1 HC2 HC3.
assert (HNC1 : ~ collinear O A B /\ ~ collinear O B C /\ ~ collinear O A C).
  {
  destruct HPar as [[_ HNI]|[_ [_ [HC4 HC5]]]]; repeat split; intro HC6.
  - apply HNI; exists A; split; Col.
  - apply HNI; exists C; split; Col.
  - apply HNI; exists O; split; Col.
  - apply HNC; Col.
  - apply HNC; Col.
  - apply HNC; Col.
  }
destruct HNC1 as [HNC1 [HNC2 HNC3]].
assert (HAO : A <> O) by (intro; subst; apply HNC1; Col).
assert (HBO : B <> O) by (intro; subst; apply HNC1; Col).
assert (HCO : C <> O) by (intro; subst; apply HNC2; Col).
assert (HA'O : A' <> O)
  by (intro; subst A'; destruct HPs1 as [_ HNI];
      apply HNI; exists B; split; Col).
assert (HB'O : B' <> O)
  by (intro; subst B'; destruct HPs1 as [_ HNI];
      apply HNI; exists A; split; Col).
assert (HC'O : C' <> O)
  by (intro; subst C'; destruct HPs2 as [_ HNI];
      apply HNI; exists A; split; Col).
assert (HNC4 : ~ collinear O A' B') by (intro; apply HNC1; ColR).
assert (HNC5 : ~ collinear O B' C') by (intro; apply HNC2; ColR).
assert (HNC6 : ~ collinear O A' C') by (intro; apply HNC3; ColR).
destruct (par_dec B C B' C') as [|HNPar']; [assumption|exfalso].
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
destruct (parallel_existence B C B' HBC) as [X [Y [HXY [HPar' HC4]]]].
assert (HNPar2 : ~ parallel X Y O C).
  {
  intro HP; apply HNC2.
  assert (HP' : parallel C O C B) by (apply par_comm, par_trans with X Y; Par).
  apply par_id in HP'; Col.
  }
assert (HCop : Coplanar X Y O C).
  {
  destruct HPar' as [HPs'|[_ [_ [HC5 HC6]]]]; [|Cop].
  apply coplanar_pseudo_trans with B C B'.
  - apply not_col_permutation_1, (par_not_col X Y); Par.
  - apply coplanar_perm_1, col_cop__cop with Y; Col; Cop.
  - apply coplanar_perm_1, col_cop__cop with X; Col; Cop.
  - Cop.
  - Cop.
  }
destruct (cop_npar__inter_exists X Y O C HCop HNPar2) as [C'' [HC5 HC6]].
assert (HB'C'' : B' <> C'') by (intro; subst; apply HNC2; ColR).
assert (HPar3 : parallel B' C'' B C).
  {
  destruct (eq_dec_points B' X) as [|HB'X].
  - subst X; apply par_col_par_2 with Y; [auto|Col|Par].
  - apply par_col_par_2 with X; [auto|ColR|].
    apply par_left_comm, par_col_par_2 with Y; Col; Par.
  }
assert (HPar4 : parallel A C A' C'').
  {
  apply (l13_15_1 B A C B' A' C'' O); Col; [Cop|Par|].
  destruct HPar3 as [|[_ [_ [HC7 HC8]]]]; [Par|exfalso; apply HNC2; ColR].
  }
assert (HC'C'' : C' <> C'') by (intro; subst; apply HNPar'; Par).
assert (HColA' : collinear A' C' C'') by (apply par2__col with A C; Par).
apply HC'C'', (l6_21 A' C' O C); Col; ColR.
Qed.

Lemma l13_15_2 : forall A B C A' B' C' O,
  ~ collinear A B C -> parallel O B A C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  collinear O A A' -> collinear O B B' -> collinear O C C' ->
  parallel B C B' C'.
Proof.
intros A B C A' B' C' O HNC HPar HPs1 HPs2 HC1 HC2 HC3.
destruct (par_dec B C B' C') as [|HNPar]; [assumption|].
destruct (not_par_one_not_par B C B' C' O A HNPar) as [HNPar1|HNPar1].
- apply (l13_15_2_aux A B C A' B' C' O); auto; Par.
- apply par_symmetry.
  assert (HNC' : ~ collinear A' B' C').
    {
    intro HC; apply HNC.
    assert (HP : parallel A' B' A' C') by (assert_diffs; finish).
    assert (HP' : parallel A B A C)
      by (apply (par_trans _ _ A' B'); [Par|apply (par_trans _ _ A' C'); Par]).
    ColR.
    }
  assert (HB'O : B' <> O).
    {
    intro; subst B'.
    assert (HP : parallel O A B A)
      by (apply (par_col_par_2 _ A'); Col; [assert_diffs; auto|Par]).
    destruct HP as [[_ HNI]|[_ [_ [HC4 HC5]]]];
    [apply HNI; exists A; split; Col|].
    destruct HPs1 as [_ HNI]; apply HNI; exists O; split; Col.
    }
  assert (HPar' : parallel O B O B') by (assert_diffs; finish).
  apply (l13_15_2_aux A' B' C' A B C O); Col; Par.
  + intro HP; apply HNPar1, par_symmetry, (par_col_par_2 _ A');
    [intro; treat_equalities; finish|Col|Par].
  + apply (par_trans _ _ O B); [Par|apply (par_trans _ _ A C); [Par|left; Par]].
Qed.

(** 13.15 *)

Lemma l13_15 : forall A B C A' B' C' O,
  ~ collinear A B C -> Coplanar O B A C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  collinear O A A' -> collinear O B B' -> collinear O C C' ->
  parallel B C B' C'.
Proof.
intros A B C A' B' C' O HNC HCop HPs1 HPs2 HC1 HC2 HC3.
destruct (par_dec O B A C) as [HPar|HNPar].
- apply (l13_15_2 A B C A' B' C' O); Col; Par.
- apply (l13_15_1 A B C A' B' C' O); Col; Par.
Qed.

Lemma l13_15_bis : forall A B C A' B' C' O,
  ~ collinear A B C -> Coplanar O B A C ->
  ~ collinear O A B -> ~ collinear O A C -> A <> A' ->
  parallel A B A' B' -> parallel A C A' C' ->
  collinear O A A' -> collinear O B B' -> collinear O C C' ->
  parallel B C B' C'.
Proof.
intros A B C A' B' C' O HNC HCop HNC1 HNC2 HAA' HPar1 HPar2 HC1 HC2 HC3.
assert (HAO : A <> O) by (intro; subst; apply HNC1; Col).
apply (l13_15 A B C A' B' C' O); try assumption.
- apply (par_not_col_strict _ _ _ _ A'); [exact HPar1|Col|].
  intro; apply HNC1; ColR.
- apply (par_not_col_strict _ _ _ _ A'); [exact HPar2|Col|].
  intro; apply HNC2; ColR.
Qed.

Lemma l13_15_par : forall A B C A' B' C',
  ~ collinear A B C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  parallel A A' B B' -> parallel A A' C C' -> parallel B C B' C'.
Proof.
intros A B C A' B' C' HNC HPs1 HPs2 HPar1 HPar2.
assert (HPlg1 : parallelogram B' A' A B) by (apply pars_par_plg; Par).
apply plg_permut in HPlg1.
assert (HPlg2 : parallelogram A' C' C A) by (apply pars_par_plg; Par).
apply plg_permut in HPlg2.
assert (HPlg : parallelogram B B' C' C \/ B = B' /\ A' = A /\ C = C' /\ B = C)
  by (apply (plg_pseudo_trans B B' A' A C C');
      [apply plg_sym; assumption
      |apply plg_comm2, plg_permut, plg_permut; assumption]).
assert (HPar3 : parallel B B' C C') by (apply (par_trans _ _ A A'); Par).
destruct HPar3 as [HPs3|[HBB' [HCC' [HC1 HC2]]]].
- destruct HPlg as [HPlg|[_ [_ [HCC' HBC]]]]; [assert_diffs; finish|].
  subst C C'; Par.
- destruct HPlg as [HPlg|[HBB'' _]]; [|contradiction].
  apply plg_par in HPlg; [destruct HPlg as [_ HP]; Par|auto|].
  intro; subst C'.
  assert (HC3 : collinear A B C) by (apply par2__col with A' B'; left; Par).
  ColR.
Qed.

Lemma l13_18_2 : forall A B C A' B' C' O,
  ~ collinear A B C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  (parallelNonReflexive B C B' C' /\ collinear O A A' /\ collinear O B B' ->
   collinear O C C').
Proof.
intros A B C A' B' C' O HNC HPs1 HPs2 [HPs3 [HC1 HC2]].
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
assert (HNC1 : ~ collinear O A B).
  {
  intro HC; destruct HPs1 as [_ HNI].
  destruct (eq_dec_points A O) as [|HAO];
  [subst; apply HNI; exists B'; split; Col|].
  destruct (eq_dec_points B O) as [|HBO];
  [subst; apply HNI; exists A'; split; Col|].
  apply HNI; exists O; split; [Col|ColR].
  }
assert (HBO : B <> O) by (intro; subst; apply HNC1; Col).
destruct (cop_npar__inter_exists B' C' O C) as [C'' [HC3 HC4]].
  {
  assert_diffs; apply coplanar_perm_13, col_cop__cop with B; Col; Cop.
  }
  {
  apply par_not_par with B C; [Par|].
  intro HP; destruct HP as [HPs|[_ [_ [HC5 HC6]]]]; [assert_diffs; auto|].
  destruct HPs3 as [_ HNI]; apply HNI; exists B'; split; [ColR|Col].
  }
destruct (col_dec O C C') as [|HNC2]; [assumption|exfalso].
assert (HPar1 : parallel C' C'' B C)
  by (apply (par_col_par_2 _ B'); [intro; treat_equalities; finish|Col|Par]).
assert (HPs4 : parallelNonReflexive C' C'' B C).
  {
  destruct HPar1 as [|[_ [_ [HC5 HC6]]]]; [assumption|exfalso].
  destruct (eq_dec_points C'' C) as [|HC''C];
  [subst; destruct HPs3 as [_ HNI]; apply HNI; exists C; split; Col|].
  apply HNC2; ColR.
  }
assert (HNC3 : ~ collinear O B C)
  by (intro; destruct HPs4 as [_ HNI]; apply HNI; exists B'; split; [Col|ColR]).
assert (HPar2 : parallel B' C'' B C).
  {
  apply (par_col_par_2 _ C'); Col; [|Par].
  intro HE; rewrite <- HE in HC4; apply HNC3.
  destruct (eq_dec_points B' O) as [|HB'O]; [|ColR].
  subst; exfalso; destruct HPs1 as [_ HNI]; apply HNI; exists A; split; Col.
  }
assert (HPs5 : parallelNonReflexive B' C'' B C)
  by (destruct HPar2 as [|[_ [_ [HC5 HC6]]]];
      [assumption|exfalso; apply HNC3; ColR]).
assert (HPar3 : parallel A C A' C'').
  {
  apply (l13_15 B A C B' A' C'' O); Par; Col.
  assert_diffs; apply coplanar_perm_3, coplanar_trans_1 with C'; Col.
  - apply coplanar_perm_4, col_cop__cop with A'; Col; Cop.
  - apply coplanar_perm_4, col_cop__cop with B'; Col; Cop.
  }
assert (HColA' : collinear A' C' C'') by (apply par2__col with A C; Par).
assert (HNC' : ~ collinear A' B' C')
  by (intro HC; apply HNC, (col_par_par_col A' B' C' A B C HC); left; Par).
assert (HC'C'' : C' = C'')
  by ((apply (l6_21 A' C' B' C'); Col); assert_diffs; auto).
subst C''; Col.
Qed.

Lemma l13_18_3 : forall A B C A' B' C',
  ~ collinear A B C ->
  parallelNonReflexive A B A' B' -> parallelNonReflexive A C A' C' ->
  (parallelNonReflexive B C B' C' /\ parallel A A' B B') ->
  (parallel C C' A A' /\ parallel C C' B B').
Proof.
intros A B C A' B' C' HNC HPs1 HPs2 [HPs3 HPar1].
destruct (par_distincts A A' B B' HPar1) as [_ [_ HBB']].
destruct (parallel_existence1 B B' C HBB') as [P HP].
destruct (par_distincts B B' C P HP) as [_ [_ HCP]].
assert (HPar2 : parallel C C' A A').
  {
  destruct (par_dec C P B C) as [HPar|HNPar].
    {
    exfalso; destruct HPar as [HPs|[_ [_ [HC1 HC2]]]]; [assert_diffs; auto|].
    assert (HC3 : collinear P B' C).
      {
      destruct HP as [[_ HNI]|[_ [_ [HC3 HC4]]]]; [|Col].
      exfalso; apply HNI; exists B; split; Col.
      }
    assert (HC4 : collinear C B B') by (apply (col_transitivity_1 _ P); Col).
    destruct HPs3 as [_ HNI]; apply HNI; exists B'; split; Col.
    }
  assert (HNPar' : ~ parallel C P B' C')
    by (intro; apply HNPar, (par_trans _ _ B' C'); Par).
  assert (HCop : Coplanar C P B' C').
    {
    apply coplanar_perm_2, coplanar_trans_1 with B; [|Cop..].
    apply not_col_permutation_1, par_not_col with B' C'; Par; Col.
    }
  destruct (cop_npar__inter_exists C P B' C' HCop HNPar') as [C'' [HC1 HC2]].
  destruct (eq_dec_points B' C'') as [|HB'C''].
    {
    subst C''; exfalso.
    destruct HP as [[_ HNI]|[_ [_ [HC3 HC4]]]];
    [apply HNI; exists B'; split; Col|].
    destruct HPs3 as [_ HNI]; apply HNI; exists B'; split; [ColR|Col].
    }
  assert (HPar3 : parallel C C'' B B').
    {
    apply (par_col_par_2 _ P); Col; [|Par].
    intro; subst C''; destruct HPs3 as [_ HNI]; apply HNI; exists C; split; Col.
    }
  assert (HPar4 : parallel B' C'' B C)
    by (apply (par_col_par_2 _ C'); Col; Par).
  assert (HNC' : ~ collinear A' B' C').
    {
    intro HC; apply HNC.
    assert (HP' : parallel C' A' B C)
      by (apply (par_col_par_2 _ B'); [assert_diffs; auto|Col|Par]).
    assert (HC' : collinear C B A) by (apply par2__col with A' C'; Par).
    ColR.
    }
  assert (HPar5 : parallel A C A' C'').
    {
    apply (l13_15_par B A C B' A' C''); [Col|Par| |Par|Par].
    destruct HPar4 as [|[_ [_ [HC3 HC4]]]]; [Par|].
    exfalso; destruct HPs3 as [_ HNI]; apply HNI; exists B'; split; Col.
    }
  assert (HC'C'' : C' = C'').
    {
    apply (l6_21 C' A' B' C'); Col; [assert_diffs; auto|].
    apply (col_par_par_col A C A); Col; Par.
    }
  subst C''; apply (par_trans _ _ B B'); Par.
  }
split; [Par|apply (par_trans _ _ A A'); Par].
Qed.

(** 13.18 *)

Lemma l13_18 : forall A B C A' B' C' O,
  ~ collinear A B C /\ parallelNonReflexive A B A' B' /\
  parallelNonReflexive A C A' C' ->
  (parallelNonReflexive B C B' C' /\ collinear O A A' /\ collinear O B B' ->
   collinear O C C') /\
  (parallelNonReflexive B C B' C' /\ parallel A A' B B' ->
   parallel C C' A A' /\ parallel C C' B B') /\
  (parallel A A' B B' /\ parallel A A' C C' -> parallel B C B' C').
Proof.
intros A B C A' B' C' O [HNC [HPs1 HPs2]].
split; [apply (l13_18_2 A B C A' B' C' O); assumption|].
split; [apply l13_18_3; assumption|].
intros [HPar1 HPar2]; apply (l13_15_par A B C A' B' C'); assumption.
Qed.

Lemma l13_19_aux : forall A B C D A' B' C' D' O,
  ~ collinear O A B -> A <> A' -> A <> C -> B <> D ->
  O <> A -> O <> A' -> O <> C -> O <> C' ->
  O <> B -> O <> B' -> O <> D -> O <> D' ->
  collinear O A C -> collinear O A A' -> collinear O A C' ->
  collinear O B D -> collinear O B B' -> collinear O B D' ->
  ~ parallel A B C D ->
  parallel A B A' B' -> parallel A D A' D' -> parallel B C B' C' ->
  parallel C D C' D'.
Proof.
intros A B C D A' B' C' D' O HNC HAA' HAC HBD HOA HOA' HOC HOC' HOB HOB' HOD
       HOD' HC1 HC2 HC3 HC4 HC5 HC6 HNPar HPar1 HPar2 HPar3.
assert (HCop : Coplanar A B C D) by (exists O; right; left; split; Col).
destruct (cop_npar__inter_exists A B C D HCop HNPar) as [E [HE1 HE2]].
assert (HNPar' : ~ parallel A' B' O E).
  {
  intro HPar.
  assert (HPar' : parallel A B O E) by (apply (par_trans _ _ A' B'); Par).
  destruct HPar' as [[_ HNI]|[_ [HOE [HC7 HC8]]]].
  - apply HNI; exists E; split; Col.
  - apply HNC; ColR.
  }
assert (HCop' : Coplanar A' B' O E)
  by (apply coplanar_pseudo_trans with O A B; Cop).
destruct (cop_npar__inter_exists A' B' O E HCop' HNPar') as [E' [HE'1 HE'2]].
assert (HCE : C <> E) by (intro; subst E; apply HNC; ColR).
assert (HNC7 : ~ collinear A D E).
  {
  intro HC7.
  destruct (eq_dec_points A E) as [|HAE]; [subst E; apply HNC; ColR|].
  apply HBD, (l6_21 O B A B); Col; [intro; subst; apply HNC; Col|ColR].
  }
assert (HBB' : B <> B').
  {
  intro; subst B'.
  destruct HPar1 as [HPs|[_ [_ [HC8 HC9]]]]; [assert_diffs; auto|].
  apply HNC; ColR.
  }
assert (HAE : A <> E) by (intro; subst; apply HNC7; Col).
assert (HPar4 : parallel D E D' E').
  {
  apply (l13_15_bis A _ _ A' _ _ O);
  [Col|exists B; left; split; Col|intro; apply HNC; ColR|intro; apply HNC; ColR
  |auto|exact HPar2| |Col|ColR|Col].
  apply (par_col4__par A B A' B'); Col.
  intro; subst E'; apply HNC; ColR.
  }
apply par_comm.
assert (HNC8 : ~ collinear B C E).
  {
  intro HC8.
  destruct (eq_dec_points B E) as [|HBE]; [subst E; apply HNC; ColR|].
  apply HAC, (l6_21 O A B A); Col; [intro; subst; apply HNC; Col|ColR].
  }
assert (HBE : B <> E) by (intro; subst; apply HNC8; Col).
assert (HPar5 : parallel C E C' E').
  {
  apply (l13_15_bis B _ _ B' _ _ O);
  [Col|exists D; right; left; split; Col|intro; apply HNC; ColR
  |intro; apply HNC; ColR|auto|exact HPar3| |Col|ColR|Col].
  apply (par_col4__par A B A' B'); Col.
  intro; subst E'; apply HNC; ColR.
  }
apply (par_col_par_2 _ E); Col.
- intro; subst D; apply HNC, (col_transitivity_1 _ C); Col.
- apply par_symmetry, (par_col_par_2 _ E'); Col.
  + intro; subst D'; apply HNC, (col_transitivity_1 _ C'); Col.
  + apply (col_par_par_col D E C); Par; Col.
  + Par.
Qed.

(** 13.19 *)

Lemma l13_19 : forall A B C D A' B' C' D' O,
  ~ collinear O A B ->
  O <> A -> O <> A' -> O <> C -> O <> C' ->
  O <> B -> O <> B' -> O <> D -> O <> D' ->
  collinear O A C -> collinear O A A' -> collinear O A C' ->
  collinear O B D -> collinear O B B' -> collinear O B D' ->
  parallel A B A' B' -> parallel A D A' D' -> parallel B C B' C' ->
  parallel C D C' D'.
Proof.
intros A B C D A' B' C' D' O HNC HOA HOA' HOC HOC' HOB HOB' HOD HOD'
       HC1 HC2 HC3 HC4 HC5 HC6 HPar1 HPar2 HPar3.
destruct (eq_dec_points A A') as [|HAA'].
  {
  subst A'.
  assert (HBB' : B = B') by (apply (par_col_ncol__eq O A B B'); Col).
  subst B'.
  assert (HDD' : D = D')
    by (apply (par_col_ncol__eq O A D D'); [exact HPar2|ColR|];
        intro; apply HNC; ColR).
  subst D'.
  assert (HCC' : C = C')
    by (apply (par_col_ncol__eq O B C C'); [exact HPar3|ColR|];
        intro; apply HNC; ColR).
  subst C'; apply par_reflexivity; intro; subst D; apply HNC; ColR.
  }
destruct (eq_dec_points A C) as [|HAC].
  {
  subst C.
  assert (HA'C' : A' = C')
    by (apply (par_col_ncol__eq O B' A' C');
        [apply (par_trans _ _ A B); Par|ColR|intro; apply HNC; ColR]).
  subst C'; exact HPar2.
  }
destruct (eq_dec_points A' C') as [|HA'C'].
  {
  subst C'; exfalso; apply HAC.
  apply (par_col_ncol__eq O B A C);
  [apply (par_trans _ _ A' B'); Par|ColR|intro; apply HNC; ColR].
  }
destruct (eq_dec_points B D) as [|HBD].
  {
  subst D.
  assert (HB'D' : B' = D')
    by (apply (par_col_ncol__eq O A' B' D');
        [apply (par_trans _ _ A B); Par|ColR|intro; apply HNC; ColR]).
  subst D'; Par.
  }
destruct (par_dec C D C' D') as [|HNPar]; [assumption|].
destruct (not_par_one_not_par C D C' D' A' B' HNPar) as [HNPar1|HNPar1].
- assert (HNPar2 : ~ parallel C D A B)
    by (intro; apply HNPar1, (par_trans _ _ A B); Par).
  apply (l13_19_aux A B C D A' B' C' D' O); Col; Par.
- apply par_symmetry, (l13_19_aux A' B' C' D' A B C D O); Par.
  + intro; apply HNC; ColR.
  + intro; subst D'; apply HBD, (par_col_ncol__eq O A B D);
    [apply (par_trans _ _ A' B'); Par|ColR|intro; apply HNC; Col].
  + apply (col_transitivity_1 _ A); Col.
  + Col.
  + apply (col_transitivity_1 _ A); Col.
  + apply (col_transitivity_1 _ B); Col.
  + Col.
  + apply (col_transitivity_1 _ B); Col.
Qed.

Lemma l13_19_par_aux : forall A B C D A' B' C' D' X Y,
  X <> A -> X <> A' -> X <> C -> X <> C' ->
  Y <> B -> Y <> B' -> Y <> D -> Y <> D' ->
  collinear X A C -> collinear X A A' -> collinear X A C' ->
  collinear Y B D -> collinear Y B B' -> collinear Y B D' ->
  A <> C -> B <> D -> A <> A' ->
  parallelNonReflexive X A Y B -> ~ parallel A B C D ->
  parallel A B A' B' -> parallel A D A' D' -> parallel B C B' C' ->
  parallel C D C' D'.
Proof.
intros A B C D A' B' C' D' X Y HXA HXA' HXC HXC' HYB HYB' HYD HYD'
       HXAC HXAA' HXAC' HYBD HYBB' HYBD' HAC HBD HAA' HPs HNPar HPAB HPAD HPBC.
assert (HL : forall P, collinear X A P -> collinear Y B P -> False)
  by (intros P HP1 HP2; apply HPs; exists P; split; Col).
assert (HCop : Coplanar A B C D).
  {
  apply coplanar_perm_2, col_cop__cop with Y; Col.
  apply coplanar_perm_16, col_cop__cop with X; Col; Cop.
  }
destruct (cop_npar__inter_exists A B C D HCop HNPar) as [E [HE1 HE2]].
assert (HAE : A <> E) by (intro; subst E; apply (HL D); ColR).
assert (HBE : B <> E) by (intro; subst E; apply (HL C); ColR).
assert (HCD : C <> D) by (intro; subst D; apply (HL C); Col).
assert (HNCol1 : ~ collinear A D E) by (intro; apply (HL A); ColR).
assert (HNCol2 : ~ collinear B C E) by (intro; apply (HL B); ColR).
destruct (parallel_existence1 X A E HXA) as [Z HZ].
assert (HPs1 : parallelNonReflexive X A E Z)
  by (apply par_not_col_strict with E; Col; intro; apply (HL B); ColR).
assert (HPs2 : parallelNonReflexive Y B E Z)
  by ((apply par_not_col_strict with E; Col; [apply par_trans with X A; Par|]);
      intro; apply (HL A); ColR).
assert (HNPar' : ~ parallel A' B' E Z).
  {
  intro HPar; apply (HL B); Col.
  assert (HP : parallel A B A X)
    by (apply par_trans with E Z; [apply par_trans with A' B'|]; Par).
  apply par_id in HP; Col.
  }
assert (HCop' : Coplanar A' B' E Z).
  {
  assert (HCop1 : Coplanar X A E Z) by (apply pars__coplanar; auto).
  assert (HCop2 : Coplanar X A Y B) by (apply pars__coplanar; auto).
  CopR.
  }
destruct (cop_npar__inter_exists A' B' E Z HCop' HNPar') as [E' [HE'1 HE'2]].
assert (HA'E' : A' <> E')
  by (intro; subst E'; apply HPs1; exists A'; split; Col).
assert (HB'E' : B' <> E')
  by (intro; subst E'; apply HPs2; exists B'; split; Col).
assert (HEE' : E <> E').
  {
  intro; subst E'.
  destruct HPAB as [HPs'|[HAB [HA'B' [HC1 HC2]]]];
  [apply HPs'; exists E; split; Col|apply (HL B); ColR].
  }
assert (HBB' : B <> B')
  by (intro; subst B'; apply HAA', (par_col_ncol__eq X B A A');
      [Par|Col|intro; apply (HL B); Col]).
assert (HCC' : C <> C')
  by (intro; subst C'; apply HBB', (par_col_ncol__eq Y C B B');
      [Par|Col|intro; apply (HL C); Col]).
assert (HDD' : D <> D')
  by (intro; subst D'; apply HAA', (par_col_ncol__eq X D A A');
      [Par|Col|intro; apply (HL D); Col]).
assert (HPDE : parallel D E D' E').
  {
  apply l13_15_par with A A'; auto.
  - apply par_not_col_strict with A'; Col; intro; apply (HL D); ColR.
  - apply par_not_col_strict with A'; Col;
    [apply par_col4__par with A B A' B'; Col|intro; apply (HL B); ColR].
  - apply par_col4__par with X A Y B; Col; Par.
  - apply par_col4__par with X A E Z; Col.
  }
assert (HPCE : parallel C E C' E').
  {
  apply l13_15_par with B B'; auto.
  - apply par_not_col_strict with B'; Col; intro; apply (HL C); ColR.
  - apply par_not_col_strict with B'; Col;
    [apply par_col4__par with A B A' B'; Col|intro; apply (HL A); ColR].
  - apply par_col4__par with Y B X A; Col; Par.
  - apply par_col4__par with Y B E Z; Col; apply par_strict_par; auto.
  }
assert (HC : collinear C' E' D')
  by (apply col_par_par_col with C E D; Col; Par).
apply par_col4__par with C E C' E'; Col.
intro; subst D'; apply (HL C'); Col.
Qed.

Lemma l13_19_par : forall A B C D A' B' C' D' X Y,
  X <> A -> X <> A' -> X <> C -> X <> C'->
  Y <> B -> Y <> B' -> Y <> D -> Y <> D' ->
  collinear X A C -> collinear X A A' -> collinear X A C' ->
  collinear Y B D -> collinear Y B B' -> collinear Y B D' ->
  parallelNonReflexive X A Y B ->
  parallel A B A' B' -> parallel A D A' D' -> parallel B C B' C' ->
  parallel C D C' D'.
Proof.
intros A B C D A' B' C' D' X Y HXA HXA' HXC HXC' HYB HYB' HYD HYD'
       HXAC HXAA' HXAC' HYBD HYBB' HYBD' HPs HPAB HPAD HPBC.
assert (HL : forall P, collinear X A P -> collinear Y B P -> False)
  by (intros P HP1 HP2; apply HPs; exists P; split; Col).
destruct (eq_dec_points A C) as [|HAC].
  {
  subst C.
  assert (HA'C' : A' = C')
    by (apply (par_col_ncol__eq X B' A' C');
        [apply (par_trans _ _ A B); Par|ColR|intro; apply (HL B'); ColR]).
  subst C'; exact HPAD.
  }
destruct (eq_dec_points B D) as [|HBD].
  {
  subst D.
  assert (HB'D' : B' = D')
    by (apply (par_col_ncol__eq Y A' B' D');
        [apply (par_trans _ _ A B); Par|ColR|intro; apply (HL A'); ColR]).
  subst D'; Par.
  }
destruct (eq_dec_points A A') as [|HAA'].
  {
  subst A'.
  assert (HBB' : B = B')
    by (apply (par_col_ncol__eq Y A B B'); [exact HPAB|Col|];
        intro; apply (HL A); Col).
  subst B'.
  assert (HCC' : C = C')
    by (apply (par_col_ncol__eq X B C C'); [exact HPBC|ColR|];
        intro; apply (HL B); ColR).
  subst C'.
  assert (HDD' : D = D')
    by (apply (par_col_ncol__eq Y A D D'); [exact HPAD|ColR|];
        intro; apply (HL A); ColR).
  subst D'; apply par_reflexivity; intro; subst D; apply (HL C); Col.
  }
destruct (par_dec C D C' D') as [|HNPar]; [assumption|].
destruct (not_par_one_not_par C D C' D' A B HNPar) as [HNPar1|HNPar1].
- apply (l13_19_par_aux A B C D A' B' C' D' X Y); Col; Par.
- destruct (par_distincts A B A' B' HPAB) as [_ [HAB HA'B']].
  apply par_symmetry.
  apply (l13_19_par_aux A' B' C' D' A B C D X Y); finish; [ColR..| | | |].
  + intro; subst C'; apply HAC.
    apply (par_col_ncol__eq X B A C);
    [apply (par_trans _ _ A' B'); Par|ColR|intro; apply (HL B); ColR].
  + intro; subst D'; apply HBD.
    apply (par_col_ncol__eq Y A B D);
    [apply (par_trans _ _ A' B'); Par|ColR|intro; apply (HL A); ColR].
  + destruct HPs as [HCop HNI]; split.
    * apply coplanar_perm_16, col_cop__cop with A; Col.
      apply coplanar_perm_16, col_cop__cop with B; Col.
    * intros [P [HP1 HP2]]; apply HNI; exists P; split; ColR.
  + intro HP; apply HNPar1, (par_trans _ _ A' B'); Par.
Qed.

End Desargues_Hessenberg.