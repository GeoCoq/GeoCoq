Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.bachmann_s_lotschnittaxiom_variant.
Require Import GeoCoq.Main.Annexes.suma.

Section bachmann_s_lotschnittaxiom_weak_inverse_projection_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** Formalization of a proof from Bachmann's article "Zur Parallelenfrage" *)

Lemma bachmann_s_lotschnittaxiom__weak_inverse_projection_postulate :
  bachmann_s_lotschnittaxiom -> weak_inverse_projection_postulate.
Proof.
rewrite bachmann_s_lotschnittaxiom_aux.
intros lotschnitt A B C D E F P Q HAcute HPer HSuma HOut HPQ HPerP HCop.
assert_diffs.
assert (HNCol : ~ collinear A B C).
  {
  intro HCol; apply (per_not_col D E F); auto.
  apply (col2_suma__col A B C A B C); assumption.
  }
assert (HNCol1 : ~ collinear B C P) by (intro; apply HNCol; ColR).
destruct (l10_6_existence_spec B C P) as [P' HP']; auto.
assert (HP'1 : reflection P P' B C) by (apply is_image_is_image_spec; auto).
assert (HNCol2 : ~ collinear B C P') by (apply osym_not_col with P; trivial).
destruct (l10_6_existence_spec B C Q) as [Q' HQ']; auto.
assert (HQ'1 : reflection Q Q' B C) by (apply is_image_is_image_spec; auto).
assert_diffs.
assert (HP'Q' : P' <> Q')
  by (intro; subst Q';
      assert (P = Q) by (apply (l10_2_uniqueness B C P'); assumption); auto).
assert (HCongA : congruentAngles C B P' A B C)
  by ((apply l11_10 with C P' P C; Out);
      (apply conga_sym, conga_left_comm, reflectl__conga; auto);
      apply is_image_spec_rev, HP').
assert (HTS : oppositeSides B C P P')
  by (repeat split; Col; destruct HP' as [[X [HX1 HX2]] _];
      exists X; split; [Col|Between]).
apply l6_6 in HOut.
assert (HCop1 : Coplanar P' C A B)
  by (apply col2_cop__cop with P B; Col; Cop).
assert (HCop2 : Coplanar B P P' Q) by CopR.
assert (HPer1 : rightAngle A B P').
  {
  apply l11_17 with D E F; trivial.
  apply (suma2__conga A B C A B C); trivial.
  apply conga3_suma__suma with A B C C B P' A B P'; CongA.
  exists P'; repeat (split; try (apply conga_refl; auto)); [|Cop].
  apply l9_9, l9_5 with P B; Col.
  }
assert (HNCol3 : ~ collinear A B P') by (apply per_not_col; auto).
assert (HNCol4 : ~ collinear B P' P) by (intro; apply HNCol3; ColR).
assert (HPerp1 : perpendicular A B B P') by (apply per_perp; auto).
assert (HPerp2 : perpendicular A B P Q)
  by (apply perp_left_comm, perp_col with P; Col; apply per_perp; auto).
assert (HPerp3 : perpendicular B P' P' Q')
  by (apply per_perp; auto;
      apply image_spec_preserves_per with B P Q B C; trivial;
      apply col__refl; Col).
assert (HNCol5 : ~ collinear P' P Q)
  by ((apply (par_not_col B P'); Col); (apply par_not_col_strict with P; Col);
      apply l12_9 with A B; Perp; CopR).
assert (Hdup := HPerp2); destruct Hdup as [I [_ [_ [HCol1 [HCol2 _]]]]].
destruct (lotschnitt A B B P' P Q P' Q' B P P') as [Y [HY1 HY2]]; Col; Cop.
- destruct (col_dec B C Q) as [HColQ|HNColQ]; [|CopR].
  assert (Q = Q'); [|treat_equalities; Cop].
  apply col_image_spec__eq with B C; Col.
- exists Y; split; trivial.
  apply col_one_side_out with A.
  + apply col_permutation_1, intersection_with_image_gen with P Q P' Q'; Col.
  + apply invert_one_side, one_side_transitivity with P'.
    * apply cop_nts__os; Col; Cop.
      apply (conga_sams_nos__nts A B C A B C P'); SumA.
      apply l9_9, l9_5 with P B; Col.
    * apply l12_6, par_strict_col_par_strict with Q'; Col;
      [intro; subst; apply HNCol5; Col|].
      apply par_not_col_strict with P'; Col.
      apply l12_9 with B P'; Perp; Cop.
      destruct (col_dec B C Q) as [HColQ|HNColQ]; [|CopR].
      assert (Q = Q'); [|treat_equalities; CopR].
      apply col_image_spec__eq with B C; Col.
Qed.

End bachmann_s_lotschnittaxiom_weak_inverse_projection_postulate.
