Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.tarski_s_euclid_remove_degenerated_cases.
Require Import GeoCoq.Main.Annexes.parallel.

Section SPP_tarski.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma impossible_case_5 : forall P Q R S U I,
  between Q U R ->
  ~ collinear P Q S ->
  ~ collinear P R U ->
  parallel P R Q S ->
  betweenNonStrict S Q I ->
  betweenNonStrict U I P ->
  False.
Proof.
intros P Q R S U I HQUR HNC HNC' HPar HSQI HPUI.
apply BetSEq in HQUR.
apply par_symmetry in HPar.
apply (par_not_col_strict Q S P R P) in HPar; Col.
assert (HOS : sameSide Q S R U).
  {
  assert (HQS : Q <> S) by (assert_diffs; auto).
  assert (HQSQ : collinear Q S Q) by Col.
  assert (HRUQ : collinear R U Q) by (spliter; Col).
  rewrite (l9_19 Q S R U Q HQSQ HRUQ).
  spliter.
  split; [Out|apply par_strict_not_col_4 with P, HPar].
  }
apply (l9_9 Q S P U); [|apply one_side_transitivity with R; Side].
apply one_side_not_col124 in HOS.
spliter; repeat split; Col.
exists I; split; [Col|Between].
Qed.

Lemma impossible_case_6 : forall P Q R S U I,
  between Q U R ->
  ~ collinear P Q S ->
  parallel P S Q R ->
  betweenNonStrict S Q I ->
  betweenNonStrict I P U ->
  False.
Proof.
intros P Q R S U I HQUR HNC HPar HSQI HPUI.
apply BetSEq in HQUR.
apply between_symmetry in HPUI.
destruct (inner_pasch S U I Q P HSQI HPUI) as [J [HBet1 HBet2]].
assert (HParS : parallelNonReflexive P S Q U).
  {
  spliter.
  apply par_strict_col_par_strict with R; Col.
  apply par_not_col_strict with Q; Col.
  }
apply HParS; exists J; split; Col.
Qed.

Lemma impossible_case_7 : forall P Q R S U I,
  between Q U R ->
  ~ collinear P Q S ->
  ~ collinear P R U ->
  parallel P R Q S ->
  parallel P S Q R ->
  collinear P U I ->
  betweenNonStrict Q I S ->
  False.
Proof.
intros P Q R S U I HQUR HNC HNC' HPar1 HPar2 HPUI HSQI.
apply BetSEq in HQUR.
revert HPUI.
apply one_side_not_col124 with Q.
apply l9_17 with S; [|assumption].
destruct HQUR as [HQUR HDiff].
apply between_symmetry in HQUR.
exists R; split.
- spliter; apply l9_2, invert_two_sides, bet__ts; Col.
- apply l9_31.
  + apply one_side_symmetry, l9_17 with Q; [|assumption].
    apply l12_6, par_not_col_strict with Q; Par; Col.
  + apply one_side_transitivity with Q.
    * spliter; apply invert_one_side, out_one_side; [Col|Out].
    * apply l12_6, par_strict_symmetry, par_not_col_strict with P; Par; Col.
Qed.

Lemma impossible_case_8 : forall P Q R S U I,
  between Q U R ->
  ~ collinear P Q S ->
  parallel P R Q S ->
  parallel P S Q R ->
  collinear P U I ->
  betweenNonStrict I S Q ->
  False.
Proof.
intros P Q R S U I HQUR HNC HPar1 HPar2 HPUI HSQI.
apply BetSEq in HQUR.
destruct HQUR as [HQUR [HQU [HQR HUR]]].
assert (HParS : parallelNonReflexive P S Q U)
  by (apply par_strict_col_par_strict with R; Col;
      apply par_not_col_strict with Q; Col; Par).
apply between_symmetry in HSQI.
destruct HPUI as [HPUI|[HPUI|HPUI]].
- apply HParS.
  destruct (inner_pasch P Q I U S HPUI HSQI) as [J [HQJU HPJS]].
  exists J; split; Col.
- apply HParS.
  destruct (outer_pasch U Q I P S HPUI HSQI) as [J [HQJU HPSJ]].
  exists J; split; Col.
- assert (HPar3 : parallelNonReflexive P R Q I)
    by ((assert_diffs; apply par_strict_col_par_strict with S; Col);
        apply par_strict_symmetry, par_not_col_strict with P; Col; Par).
  apply HPar3.
  destruct (outer_pasch Q I U R P HQUR HPUI) as [J [HQJI HRPJ]].
  exists J; split; Col.
Qed.

Lemma strong_parallel_postulate_implies_tarski_s_euclid_aux :
  strong_parallel_postulate ->
  (forall A B D T,
   A <> B -> A <> D -> A <> T -> B <> D -> B <> T -> D <> T ->
   ~ collinear A B T -> betweenNonStrict A D T ->
   exists B', exists B'', exists MB, exists X,
     betweenNonStrict A B X /\ parallelNonReflexive T X B D /\
     between B MB T /\ between B' MB B'' /\
     congruent B MB T MB /\ congruent B' MB B'' MB /\
     collinear B B' D /\ betweenNonStrict B'' T X /\
     B <> B' /\ B'' <> T).
Proof.
intros HSPP A B D T HAB HAD HAT HBD HBT HDT HABT HADT.
destruct (symmetric_point_construction D B) as [B' HB'].
destruct (midpoint_distinct_2 B D B' HBD HB') as [HB'D HBB'].
destruct HB' as [HBDB' HCong1].
apply between_symmetry in HADT.
apply between_symmetry in HBDB'.
destruct (midpoint_existence B T) as [MB HMB].
destruct (midpoint_distinct_1 MB B T HBT HMB) as [HBMB HMBT].
destruct HMB as [HBMBT HCong2].
destruct (symmetric_point_construction B' MB) as [B'' HB''].
assert (HB'MB : MB <> B')
  by (intro; treat_equalities; apply HABT; ColR).
destruct (midpoint_distinct_2 MB B' B'' HB'MB HB'') as [HB'B'' HB''MB].
destruct HB'' as [HB'MBB'' HCong3].
assert (HNC1 : ~ collinear B T B'') by (intro; apply HABT; ColR).
assert (HBet1 : between B MB T) by (repeat split; Between).
assert (HBet2 : between B' MB B'') by (repeat split; Between).
destruct (outer_pasch T B' D A B HADT HBDB') as [B''' [HTB'''B' HABB''']].
assert (HB'B''' : B' <> B''')
  by (intro; treat_equalities; apply HABT; ColR).
assert (HB'''T : B''' <> T) by (intro; treat_equalities; Col).
assert (HBet3 : between T B''' B') by (repeat split; Between).
assert (HNC : ~ collinear B B' B''') by (intro; apply HNC1; ColR).
destruct (HSPP B T B' B'' MB B''') as [X [HBetS HX]]; Cong; [Cop|].
assert (HPar1 : parallel B B' T B'')
  by (unfold between in *; spliter; apply l12_17 with MB; [|split..]; auto).
assert (HPar2 : parallel B B'' T B').
  {
  apply not_col_distincts in HNC1; spliter.
  unfold between in *; spliter; apply l12_17 with MB; [|split..]; Between; Cong.
  }
destruct HBetS as [HBetS|HBetS].
- destruct HX as [HX|HX].
  + assert (HBetS' : between B'' T X).
      {
      repeat split; [|intro; treat_equalities..]; Col.
      apply HABT; ColR.
      }
    assert (HX' : between B B''' X).
      {
      repeat split; [|intro; treat_equalities..]; Col.
      unfold between in *; spliter; apply HNC1; ColR.
      }
    apply BetSEq in HBetS'; destruct HBetS' as [HB''TX [HB''T [HB''X HBTX]]].
    exists B', B'', MB, X.
    split; [unfold between in HX'; spliter; eBetween|].
    split.
    * apply par_strict_col_par_strict with B'; Col.
      apply par_strict_symmetry, par_strict_col_par_strict with B''; Col.
      apply par_strict_symmetry, par_not_col_strict with B; Par; Col.
    * repeat (split; [try assumption|]); Cong; Col.
  + exfalso.
    destruct HX as [HX|HX];
    [apply (impossible_case_5 B T B' B'' B''' X)
    |apply (impossible_case_6 B T B' B'' B''' X)]; assumption.
- exfalso.
  destruct HBetS as [HBetS|HBetS];
  [apply (impossible_case_7 B T B' B'' B''' X)
  |apply (impossible_case_8 B T B' B'' B''' X)]; assumption.
Qed.

Lemma strong_parallel_postulate_implies_tarski_s_euclid :
  strong_parallel_postulate -> tarski_s_parallel_postulate.
Proof.
unfold tarski_s_parallel_postulate.
intro HSPP; apply tarski_s_euclid_remove_degenerated_cases.
intros A B C D T HAB HAC HAD HAT HBC HBD HBT HCD HCT HDT HABC HADT HBDC HBCT.
assert (HNC1 : ~ collinear A B T) by (intro; apply HABC; ColR).
assert (HNC2 : ~ collinear A C T) by (intro; apply HABC; ColR).
destruct (strong_parallel_postulate_implies_tarski_s_euclid_aux HSPP A B D T)
  as [B' [B'' [MB [X [HABX [HPar' [HBet1 [HBet2 [HCong1 [HCong2
     [HBB'D [HB''TX [HBB' HB''T]]]]]]]]]]]]];
[assumption..|].
destruct (strong_parallel_postulate_implies_tarski_s_euclid_aux HSPP A C D T)
  as [_ [_ [_ [Y [HACY [HPar _]]]]]]; Between.
exists X, Y; repeat (split; [assumption|]).
destruct (col_dec X T Y) as [HXTY|HXTY].
- clear dependent MB; clear dependent B'; clear dependent B''.
  assert (HAXY : ~ collinear A X Y) by (intro; apply HABC; ColR).
  apply between_symmetry in HACY.
  destruct (outer_pasch Y B C A D HACY HBDC) as [U [HYUB HADU]].
  apply between_symmetry in HABX.
  destruct (outer_pasch X Y B A U HABX HYUB) as [V [HXVY HAUV]].
  assert (HEq : T = V) by (apply (l6_21 X Y A D); ColR).
  subst; assumption.
- clear dependent A.
  assert (HNC : ~ collinear T B'' Y) by (intro; apply HXTY; ColR).
  apply (par_strict_col_par_strict T Y C D B) in HPar; Col.
  apply (par_strict_col_par_strict T X B D C) in HPar'; Col.
  assert (HCop : Coplanar T B B'' Y).
    {
    apply not_col_distincts in HXTY; spliter.
    apply coplanar_perm_13, col_cop__cop with X; Col.
    apply coplanar_perm_4, coplanar_trans_1 with C; Col; Cop.
    }
  unfold between in *; spliter.
  destruct (HSPP T B B'' B' MB Y) as [I [HCol1 HCol2]]; Cong;
  [repeat split; Between..|].
  exfalso; apply HPar; exists I; split; ColR.
Qed.

End SPP_tarski.
