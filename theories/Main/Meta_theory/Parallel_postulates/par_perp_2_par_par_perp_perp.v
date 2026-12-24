Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_perp_2_par_par_perp_perp.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma par_perp_2_par_implies_par_perp_perp :
  postulate_of_parallelism_of_perpendicular_transversals ->
  perpendicular_transversal_postulate.
Proof.
intros HPPP A B C D P Q HPar HPerp HCop.
destruct HPar as [HPar|HPar]; [|spliter; apply perp_col2 with A B; auto; ColR].
assert (Hdup := HPerp); destruct Hdup as [X HX].
destruct (col_dec C D X) as [HCDX|HCDX].
- exfalso; apply HPar; exists X; unfold perpendicularAt in HX; spliter; Col.
- destruct (l8_18_existence C D X HCDX) as [Y [HCDY HPerp']].
  assert (HPar' : parallel P Q X Y).
    {
    destruct HX as [_ [_ [HCol [HCol' HF]]]]; assert_diffs.
    assert (HCop1 : Coplanar C D X A)
      by (apply col2_cop__cop with A B; Col; apply pars__coplanar; Par).
    assert (HCop2 : Coplanar C D X B)
      by (apply col2_cop__cop with A B; Col; apply pars__coplanar; Par).
    assert (HCop3 : Coplanar C D X P)
      by (apply col2_cop__cop with P Q; Col; apply perp__coplanar; Perp).
    assert (HCop4 : Coplanar C D X Q)
      by (apply col2_cop__cop with P Q; Col; apply perp__coplanar; Perp).
    assert (HCop5 : Coplanar C D X Y) by Cop.
    apply HPPP with A B C D; Perp; try solve [left; auto];
    try solve [apply col2_cop__cop with P Q; Col; Cop]; CopR.
    }
  destruct HPar' as [HPar'|[HPQ [HXY [HCol1 HCol2]]]].
  + exfalso; apply HPar'; exists X; unfold perpendicularAt in HX; spliter; Col.
  + apply perp_sym, perp_col2 with X Y; Col; Perp.
Qed.

End par_perp_2_par_par_perp_perp.
