Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.tarski_s_euclid_remove_degenerated_cases.
Require Import GeoCoq.Main.Annexes.perp_bisect.
Require Import GeoCoq.Main.Annexes.parallel.

Section TCP_tarski.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma impossible_case_1 : forall A B C x y,
  betweenNonStrict A B x -> betweenNonStrict C y A ->
  parallelNonReflexive B C x y ->
  False.
Proof.
intros A B C x y HABx HACy HPar.
destruct (inner_pasch x C A B y) as [I [HBCI HIxy]]; Between.
apply HPar; exists I; split; Col.
Qed.

Lemma impossible_case_2 : forall A B C D T x y,
  B <> D -> C <> D -> ~ collinear A B C -> collinear A B x ->
  betweenNonStrict A D T -> ~ collinear B C T ->
  betweenNonStrict B D C -> betweenNonStrict y A C -> betweenNonStrict x T y ->
  False.
Proof.
intros A B C D T x y HBD HCD HABC HABx HADT HBCT HBDC HACy HxTy.
destruct (eq_dec_points A D) as [|HAD]; [treat_equalities; finish|].
destruct (eq_dec_points D T) as [|HDT]; [treat_equalities; finish|].
assert (HAy : A <> y) by (intro; apply HBCT; ColR).
revert HABx.
apply one_side_not_col124 with T.
apply bet_ts__os with y; Between.
apply l9_2, l9_8_2 with C; [apply bet__ts; Between|].
assert (HOS : sameSide A B C D)
  by (apply invert_one_side, out_one_side; [Col|Out]).
apply one_side_transitivity with D; Side.
apply one_side_not_col124 in HOS.
apply out_one_side; Out.
Qed.

Lemma impossible_case_3 : forall A B C D T x y,
  B <> D -> C <> D -> ~ collinear A B C ->
  betweenNonStrict A D T -> ~ collinear B C T ->
  betweenNonStrict B D C -> betweenNonStrict B x A -> betweenNonStrict x T y ->
  parallelNonReflexive B C x y ->
  False.
Proof.
intros A B C D T x y HBD HCD HABC HADT HBCT HBDC HABx HxTy HPar.
destruct (eq_dec_points A D) as [|HAD]; [treat_equalities; finish|].
destruct (eq_dec_points D T) as [|HDT]; [treat_equalities; finish|].
apply l12_6 in HPar.
absurd (oppositeSides B C x y); Side.
apply bet_ts__ts with T; trivial.
apply l9_8_2 with A; [repeat split; Col; exists D; split; Col|].
assert_diffs; apply out_one_side; [Col|Out].
Qed.

Lemma impossible_case_4_1 : forall A B C D T x y,
  C <> D -> ~ collinear A B C -> collinear A C y -> betweenNonStrict A D T ->
  ~ collinear B C T -> betweenNonStrict B D C -> onRay A B x ->
  betweenNonStrict T y x ->
  False.
Proof.
intros A B C D T x y HCD HABC HACy HADT HBCT HBDC HABx HTyx.
destruct (eq_dec_points A D) as [|HAD]; [treat_equalities; finish|].
revert HACy.
apply one_side_not_col124 with T.
apply l9_17 with x; trivial.
assert (HOS : sameSide A C B D)
  by (apply invert_one_side, out_one_side; [Col|Out]).
apply one_side_transitivity with D;
[apply one_side_not_col124 in HOS; apply out_one_side; Out|].
apply one_side_transitivity with B; [Side|].
rewrite (l9_19 A C B x A); [split; Col|Col..].
Qed.

Lemma impossible_case_4_2 : forall A B C D T x y,
  ~ collinear A B C -> collinear A C y -> betweenNonStrict A D T ->
  ~ collinear B C T -> betweenNonStrict B D C -> betweenNonStrict B A x ->
  betweenNonStrict T y x -> parallelNonReflexive B C x y ->
  False.
Proof.
intros A B C D T x y HABC HACy HADT HBCT HBDC HABx HTyx HPar.
assert (HTS : oppositeSides B C A T)
  by (repeat split; [..|exists D; split]; Col).
assert (HOS : sameSide B C A x)
  by (assert_diffs; rewrite (l9_19 B C A x B); [split; [Out|Col]|Col..]).
destruct (l9_8_2 B C A x T HTS HOS) as [_ [_ [I [HBCI HITx]]]].
assert (HTx : T <> x) by (intro; treat_equalities; apply HBCT; Col).
assert (HPar' : parallelNonReflexive B C x T)
  by (apply par_strict_col_par_strict with y; Col).
apply HPar'; exists I; split; Col.
Qed.

Lemma impossible_case_4 : forall A B C D T x y,
  B <> D -> C <> D -> ~ collinear A B C -> collinear A C y ->
  betweenNonStrict A D T -> ~ collinear B C T -> betweenNonStrict B D C ->
  collinear A B x -> betweenNonStrict T y x -> parallelNonReflexive B C x y ->
  False.
Proof.
intros A B C D T x y HBD HCD HABC HACy HADT HBCT HBDC HABx HTyx HPar.
destruct (or_bet_out B A x) as [HBAx|[HOut|HNCol]];
[apply (impossible_case_4_2 A B C D T x y); auto
|apply (impossible_case_4_1 A B C D T x y); auto
|apply HNCol; Col].
Qed.

Lemma impossible_two_sides_not_col : forall A B C D T Y,
  A <> D -> B <> D -> C <> D -> D <> T -> ~ collinear A B C ->
  betweenNonStrict A D T -> ~ collinear B C T ->
  betweenNonStrict B D C -> betweenNonStrict B Y T ->
  ~ collinear A C Y.
Proof.
intros A B C D T Y HAD HBD HCD HDT HABC HADT HBCT HBDC HBYT.
apply one_side_not_col124 with B; apply l9_17 with T; trivial.
assert (HOS : sameSide A C B D)
  by (apply invert_one_side, out_one_side; [Col|Out]).
apply one_side_transitivity with D; trivial.
apply one_side_not_col124 in HOS; apply out_one_side; Out.
Qed.

Lemma triangle_circumscription_implies_tarski_s_euclid_aux1 :
  forall A B C D T X Y Z M1 Z1,
    triangle_circumscription_principle ->
    B <> D -> C <> D -> D <> T -> T <> X -> ~ collinear A B C ->
    collinear A B M1 -> betweenNonStrict A D T -> ~ collinear B C T ->
    betweenNonStrict B D C -> collinear T Y Z -> betweenNonStrict Y T X ->
    betweenNonStrict Y M1 Z1 -> congruent Y T T X -> congruent Y M1 M1 Z1 ->
    perpendicular B C T Z -> perpendicular A B Y Z1 ->
    exists x,
      collinear A B x /\ parallelNonReflexive B C x T /\ congruent X x Y x.
Proof.
intros A B C D T X Y Z M1 Z1 HTC HBD HCD HDT HTX HABC HABM1 HADT HBCT HBDC
       HTYZ HYTX HYM1Z1 HCong1 HCong2 HPerp1 HPerp2.
assert (HAD : A <> D) by (intro; subst; apply HABC; Col).
assert_diffs.
assert (HCopA : Coplanar B C T A) by (exists D; left; split; Col).
assert (HCopB : Coplanar B C T B) by Cop.
assert (HCopC : Coplanar B C T C) by Cop.
assert (HCopT : Coplanar B C T T) by Cop.
assert (HCopZ : Coplanar B C T Z) by Cop.
assert (HCopY : Coplanar B C T Y) by (apply col_cop__cop with Z; Col).
assert (HCopX : Coplanar B C T X) by (apply col_cop__cop with Y; Col).
assert (HXYZ1 : ~ collinear X Y Z1).
  {
  intro HCol; apply HABC, col_permutation_4, par_id.
  assert (HTZZ1 : collinear T Z Z1) by ColR.
  assert (HCop : Coplanar B C Y Z1)
    by (apply col2_cop__cop with T Z; Col).
  apply l12_9 with Y Z1; [Cop..| |Perp|].
  - apply coplanar_pseudo_trans with B C T; auto.
    apply col_cop__cop with Z; auto.
  - apply perp_sym, perp_col2 with T Z; Perp; Col.
  }
destruct (HTC X Y Z1 HXYZ1) as [x [HCong3 [HCong4 HCop1]]]; exists x.
assert (HYM1 : Y <> M1) by (intro; treat_equalities; auto).
assert (HCopZ1 : Coplanar B C T Z1).
  {
  assert (HNCol : ~ collinear A B Y)
    by (intro; destruct (perp_not_col2 A B Y Z1) as [|HNCol]; Perp;
        apply HNCol; ColR).
  apply coplanar_pseudo_trans with A B Y;
  [| |apply coplanar_pseudo_trans with B C T..|]; Cop.
  }
assert (HCopx : Coplanar B C T x)
  by (apply coplanar_pseudo_trans with X Y Z1; trivial;
      apply coplanar_pseudo_trans with B C T; assumption).
assert (HABx : collinear A B x).
  {
  apply cong_cop2_perp_bisect_col with Y Z1; trivial;
  [apply coplanar_pseudo_trans with B C T; assumption..
  |apply cong_transitivity with X x; Cong|].
  repeat split; Perp.
  exists M1; repeat split; Between; Cong.
  }
do 2 (split; trivial).
apply par_not_col_strict with T; Col.
apply l12_9 with X Y; [apply coplanar_pseudo_trans with B C T; assumption..| |].
- apply perp_sym, perp_col2 with T Z; Perp; ColR.
- apply perp_bisect_perp; apply cong_cop_perp_bisect; Cong; [|Cop].
  intro; subst; apply HABC; ColR.
Qed.

Lemma triangle_circumscription_implies_tarski_s_euclid_aux :
  forall A B C D T X Y Z M1 Z1 M2 Z2,
    triangle_circumscription_principle ->
    B <> D -> C <> D -> D <> T -> T <> X -> ~ collinear A B C ->
    collinear A B M1 -> collinear A C M2 -> betweenNonStrict A D T ->
    ~ collinear B C T -> betweenNonStrict B D C -> collinear T Y Z ->
    betweenNonStrict Y T X -> betweenNonStrict Y M1 Z1 ->
    betweenNonStrict Y M2 Z2 -> congruent Y T T X -> congruent Y M1 M1 Z1 ->
    congruent Y M2 M2 Z2 -> perpendicular B C T Z -> perpendicular A B Y Z1 ->
    perpendicular A C Y Z2 ->
    exists x, exists y,
      betweenNonStrict A B x /\ betweenNonStrict A C y /\
      betweenNonStrict x T y.
Proof.
intros A B C D T X Y Z M1 Z1 M2 Z2 HTC HBD HCD HDT HTX HABC HABM1 HACM2 HADT
       HBCT HBDC HTYZ HYTX HYM1Z1 HYM2Z2 HCong5 HCong6 HCong7 HPerp1 HPerp2
       HPerp3.
destruct (triangle_circumscription_implies_tarski_s_euclid_aux1
            A B C D T X Y Z M1 Z1) as [x [HABx [Hx1 Hx2]]]; [assumption..|].
destruct (triangle_circumscription_implies_tarski_s_euclid_aux1
            A C B D T X Y Z M2 Z2) as [y [HACy [Hy1 Hy2]]];
[Between; Col; Perp..|].
exists x, y.
assert (HxTy : collinear x T y).
  {
  destruct (eq_dec_points T x); [subst; Col|].
  destruct (eq_dec_points T y); [subst; Col|].
  assert_diffs.
  apply col_permutation_4, cop_perp2__col with X Y;
  [|apply perp_bisect_perp, cong_cop_perp_bisect; Cong; Cop..].
  assert (HCopY : Coplanar B C T Y) by (apply col_cop__cop with Z; Col; Cop).
  assert (HCopX : Coplanar B C T X) by (apply col_cop__cop with Y; Col).
  apply coplanar_pseudo_trans with B C T; Cop.
  }
assert (HPar : parallelNonReflexive B C x y).
  {
  apply par_strict_col_par_strict with T; Col.
  intro; subst y.
  destruct HPerp3 as [_ [HAC _]].
  assert (HAx : A = x) by (apply (l6_21 A B C A); Col).
  subst; apply Hx1; exists D; split; Col.
  }
assert (HAD : A <> D) by (intro; subst; apply HABC; Col).
destruct HxTy as [HxTy|[HxTy|HxTy]].
- destruct HABx as [HABx|[HABx|HABx]].
  + destruct HACy as [HACy|[HACy|HACy]]; [repeat split; assumption|exfalso..].
    * apply (impossible_case_1 A B C x y); assumption.
    * apply (impossible_case_2 A B C D T x y); Col.
  + exfalso; apply (impossible_case_3 A B C D T x y); assumption.
  + exfalso; apply (impossible_case_2 A C B D T y x); Col; Between.
- exfalso; apply (impossible_case_4 A B C D T x y); assumption.
- exfalso; apply (impossible_case_4 A C B D T y x); Between; Col; Par.
Qed.

Lemma triangle_circumscription_implies_tarski_s_euclid :
  triangle_circumscription_principle ->
  tarski_s_parallel_postulate.
Proof.
unfold tarski_s_parallel_postulate.
intro HTC; apply tarski_s_euclid_remove_degenerated_cases.
intros A B C D T HAB HAC HAD HAT HBC HBD HBT HCD HCT HDT HABC HADT HBDC HBCT.
clear HAT HBT HCT.
destruct (l8_18_existence B C T HBCT) as [Y [HBCY HPerp]].
revert B C HAB HAC HBC HBD HCD HABC HBDC HBCT HBCY HPerp.
cut (forall B C,
       A <> B -> A <> C -> B <> C -> B <> D -> C <> D -> ~ collinear A B C ->
       betweenNonStrict B D C -> ~ collinear B C T -> collinear B C Y ->
       perpendicular B C T Y -> B <> Y ->
       exists x y : Tpoint, betweenNonStrict A B x /\ betweenNonStrict A C y /\
                            betweenNonStrict x T y).
  {
  intros Haux B C HAB HAC HBC HBD HCD HABC HBDC HBCT HBCY HPerp.
  destruct (eq_dec_points B Y) as [HBY|HBY]; [|apply Haux; auto].
  destruct (eq_dec_points C Y) as [HCY|HCY]; [subst; contradiction|].
  apply between_symmetry in HBDC.
  apply perp_left_comm in HPerp.
  destruct (Haux C B) as [y [x [HACy [HABx HxTy]]]]; Col.
  exists x, y; repeat split; Between.
  }
intros B C HAB HAC HBC HBD HCD HABC HBDC HBCT HBCY HPerp HBY.
destruct (eq_dec_points C Y) as [HCY|HCY].
- treat_equalities.
  assert (HCT : C <> T) by (assert_diffs; auto).
  destruct (midpoint_existence C T) as [Y HY].
  assert (HAY : A <> Y) by (intro; treat_equalities; apply HABC; ColR).
  destruct (midpoint_distinct_1 Y C T HCT HY) as [HCY HTY].
  apply not_eq_sym in HCY; apply not_eq_sym in HTY.
  assert (HBY : B <> Y) by (intro; subst; apply HBCT; Col).
  destruct HY as [HCTY HCYTY].
  assert (HABY : ~ collinear A B Y)
    by (apply impossible_two_sides_not_col with C D T; Between; Col).
  destruct (symmetric_point_construction Y T) as [X HX].
  destruct (midpoint_distinct_2 T Y X HTY HX) as [HTX HXY].
  apply not_eq_sym in HTX.
  destruct HX as [HXTY HXTYT].
  destruct (l10_2_existence A B Y)
    as [Z1 [[_ [[M1 [[HXM1Z1 HM1XM1Z1] HABM1]] [HZ1|]]]|[]]];
  [|treat_equalities; contradiction|contradiction].
  destruct (l10_2_existence A C Y)
    as [Z2 [[_ [[M2 [[HXM2Z2 HM2XM2Z2] HACM2]] [HZ2|]]]|[]]];
  [|treat_equalities; exfalso; apply HABC; ColR|contradiction].
  apply triangle_circumscription_implies_tarski_s_euclid_aux
    with D X Y C M1 Z1 M2 Z2; Col.
- destruct (symmetric_point_construction Y T) as [X HX].
  destruct (perp_distinct B C T Y HPerp) as [_ HTY].
  destruct (midpoint_distinct_2 T Y X HTY HX) as [HTX HXY].
  apply not_eq_sym in HTX.
  destruct HX as [HXTY HXTYT].
  assert (HABY : ~ collinear A B Y)
    by (intro; apply HBY, l6_21 with A B C B; Col).
  assert (HACY : ~ collinear A C Y)
    by (intro; apply HCY, l6_21 with A C B C; Col).
  destruct (l10_2_existence A B Y)
    as [Z1 [[_ [[M1 [[HXM1Z1 HM1XM1Z1] HABM1]] [HZ1|]]]|[]]];
  [|treat_equalities; contradiction|contradiction].
  destruct (l10_2_existence A C Y)
    as [Z2 [[_ [[M2 [[HXM2Z2 HM2XM2Z2] HACM2]] [HZ2|]]]|[]]];
  [|treat_equalities; contradiction|contradiction].
  apply triangle_circumscription_implies_tarski_s_euclid_aux
    with D X Y Y M1 Z1 M2 Z2; Col.
Qed.

End TCP_tarski.