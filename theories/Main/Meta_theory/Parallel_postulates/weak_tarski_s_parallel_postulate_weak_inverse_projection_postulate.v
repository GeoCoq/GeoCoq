Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.
Require Import GeoCoq.Main.Annexes.suma.

Section weak_tarski_s_parallel_postulate_weak_inverse_projection_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Formalization of a proof from Bachmann's article "Zur Parallelenfrage" *)

Lemma weak_tarski_s_parallel_postulate__weak_inverse_projection_postulate_aux :
  weak_tarski_s_parallel_postulate ->
  forall A B C P T,
    rightAngle A B C -> insideAngle T A B C ->
    P <> T -> congruentAngles P B A P B C -> rightAngle B P T ->
    Coplanar A B C P ->
    (exists X, onRay B A X /\ collinear T P X) \/
    (exists Y, onRay B C Y /\ collinear T P Y).
Proof.
intros tora A B C P T HPer HInAngle HPT HCongA HPerP HCop.
assert_diffs.
assert (HIn : insideAngle P A B C)
  by (apply conga_cop_inangle_per2__inangle with T; assumption).
assert (HAcute : acute P B A)
  by (apply acute_sym, conga_inangle_per__acute with C; assumption).
assert (HAcute' : acute P B C)
  by (apply (acute_conga__acute P B A); assumption).
assert (HPerp : perpendicular B P P T) by (apply per_perp; auto).
assert (HNCol : ~ collinear A B C) by (apply per_not_col; auto).
assert (HNCol1 : ~ collinear B P T) by (apply per_not_col; auto).
destruct (col_dec A B T) as [HColT|HNColT].
- left; exists T; split; Col.
  apply l6_6, acute_col_perp__out_1 with P; Col.
- destruct (tora A B C T) as [U [V [HU [HV HUTV]]]]; trivial.
  destruct (col_dec P T U) as [HCol|HNCol2]; [left; exists U; split; Col|].
  destruct (col_dec P T V) as [HCol|HNCol3]; [right; exists V; split; Col|].
  destruct (cop__one_or_two_sides P T B U) as [HTS|HOS]; Col; [CopR|..].
  + destruct HTS as [_ [_ [X [HX1 HX2]]]].
    left; exists X; split; Col.
    apply l6_7 with U; auto.
    apply l6_6, bet_out; auto.
    intro; subst; apply HNCol1, HX1.
  + assert (HTS : oppositeSides P T B V)
      by (apply l9_8_2 with U; Side; repeat split; [..|exists T; split]; Col).
    destruct HTS as [_ [_ [Y [HY1 HY2]]]].
    right; exists Y; split; Col.
    apply l6_7 with V; auto.
    assert (HYB : Y <> B) by (intro; subst; apply HNCol1, HY1).
    Out.
Qed.

Lemma weak_tarski_s_parallel_postulate__weak_inverse_projection_postulate :
  weak_tarski_s_parallel_postulate -> weak_inverse_projection_postulate.
Proof.
intro wtpp.
cut (forall A B C P T,
       rightAngle A B C -> insideAngle T A B C ->
       P <> T -> congruentAngles P B A P B C -> Coplanar A B C P ->
       rightAngle B P T ->
       exists X Y, onRay B A X /\ collinear T P X /\ onRay B C Y /\
                   collinear T P Y).
  {
  intros rabp A B C D E F P Q HAcute HPerE HSuma HOut HPQ HPerP HCop.
  assert (HNCol1 : ~ collinear A B C)
    by ((intro; assert_diffs; apply (per_not_col D E F); auto);
        apply (col2_suma__col A B C A B C); assumption).
  assert (HNCol2 : ~ collinear B P Q)
    by (assert_diffs; apply per_not_col; auto).
  assert (HCongA : congruentAngles A B C P B C)
    by (assert_diffs; apply out2__conga; [apply l6_6|apply out_trivial]; auto).
  assert (HNCol3 : ~ collinear P B C)
    by (apply (ncol_conga_ncol A B C); assumption).
  assert (HPerp : perpendicular B P P Q)
    by (apply per_perp; assert_diffs; auto).
  apply suma_left_comm in HSuma.
  destruct HSuma as [J [HJ1 [HJ2 [HJ3 HJ4]]]].
  assert (HQ' : exists Q', P <> Q' /\ collinear P Q Q' /\ insideAngle Q' C B P).
    {
    destruct (cop_not_par_same_side B P Q P P C) as [Q0 []]; Col; [CopR|].
    destruct (one_side_dec B C P Q0) as [HOS'|HNOS];
    [exists Q0; split; [assert_diffs; auto|split; [Col|Side]]|].
    assert (HQ' : exists Q', collinear P Q Q' /\ collinear B C Q').
      {
      destruct (col_dec B C Q0) as [HCol0|HNCol0]; [exists Q0; Col|].
      assert_diffs.
      destruct (cop_nos__ts B C P Q0) as [_ [_ [Q' [HCol' HBet]]]]; Col; Cop.
      exists Q'; split; ColR.
      }
    destruct HQ' as [Q' [HCol1 HCol2]]; exists Q'.
    assert (HPQ' : P <> Q') by (intro; subst; apply HNCol3; Col).
    split; auto; split; Col.
    apply out321__inangle; auto; [assert_diffs; auto|].
    apply l6_6, (acute_col_perp__out_1 P); Col;
    [apply (acute_conga__acute A B C); assumption|].
    apply perp_col1 with Q; auto.
    }
  destruct HQ' as [Q' [HPQ' [HCol HInangle]]].
  apply l6_6 in HOut.
  assert (HInangle' : insideAngle Q' C B J).
    {
    apply in_angle_trans with P; trivial.
    apply l11_25 with A C J; [|assert_diffs..]; [|apply out_trivial..|]; auto.
    apply os_ts__inangle; [| |assert_diffs; auto..].
    - apply cop_nos__ts; Col; Cop.
      cut (~ collinear A B J); [Col|apply (ncol_conga_ncol A B C); CongA].
    - apply invert_one_side, one_side_symmetry, cop_nts__os; Col;
      [|apply conga_sams_nos__nts with A B C; SumA].
      cut (~ collinear C B J); [Col|apply (ncol_conga_ncol D E F); CongA].
      apply per_not_col; assert_diffs; auto.
    }
  destruct (rabp C B J P Q') as [Y [_ [HY1 [HY2 _]]]]; trivial;
  [apply (l11_17 D E F); CongA
  |assert_diffs; apply l11_10 with A C A J; try (apply out_trivial); CongA
  |CopR|apply per_col with Q; auto|].
  exists Y; split; ColR.
  }
intros A B C P T HPer HInAngle HPT HCongA HCop HPerP.
assert (HNOut : ~ onRay B A C)
  by (intro; assert_diffs; apply (per_not_col A B C); Col).
assert (HPerp : perpendicular B P P T) by (assert_diffs; apply per_perp; auto).
destruct
  (weak_tarski_s_parallel_postulate__weak_inverse_projection_postulate_aux
     wtpp A B C P T) as [[X [HX1 HX2]]|[Y [HY1 HY2]]]; trivial.
- destruct (symmetric_point_construction X P) as [Y HY].
  assert (HXY : X <> Y).
    {
    intro; treat_equalities.
    apply HNOut, l6_7 with P; [easy|apply (l11_21_a P B A); Out].
    }
  assert (HOutY : onRay B C Y).
    {
    apply conga_cop_out_reflectl__out with A P X; trivial.
    apply l10_4_spec; split; [exists P; split; Col|].
    left; apply perp_col2_bis with P T; ColR.
    }
  exists X, Y; repeat (split; [assumption|]); ColR.
- destruct (symmetric_point_construction Y P) as [X HX].
  assert (HXY : X <> Y).
    {
    intro; treat_equalities; apply HNOut, l6_7 with P; apply l6_6; trivial.
    apply (l11_21_a P B C); [Out|CongA].
    }
  assert (HOutX : onRay B A X).
    {
    apply conga_cop_out_reflectl__out with C P Y; Out; [Cop|CongA|].
    apply l10_4_spec; split; [exists P; split; Col|].
    left; apply perp_col2_bis with P T; ColR.
    }
  exists X, Y; repeat (split; [try assumption|]); ColR.
Qed.

End weak_tarski_s_parallel_postulate_weak_inverse_projection_postulate.