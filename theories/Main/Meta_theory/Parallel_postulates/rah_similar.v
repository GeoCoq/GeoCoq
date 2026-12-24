Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rah_similar.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rah__similar :
  postulate_of_right_saccheri_quadrilaterals ->
  postulate_of_existence_of_similar_triangles.
Proof.
intro rah.
destruct lower_dim_ex as [A [B0 [C HNC]]].
assert (HNCol : ~ collinear A B0 C) by (unfold collinear; assumption).
destruct (l10_15 C A C B0) as [B [HPerp HOS]]; Col.
assert (HNCol1 : ~ collinear C A B)
  by (apply (one_side_not_col123 _ _ _ B0); Side).
assert (HPer : rightAngle A C B) by Perp.
destruct (symmetric_point_construction A B) as [B' HB'].
assert_diffs.
assert (HNCol2 : ~ collinear A C B') by (intro; apply HNCol1; ColR).
assert (HNCol3 : ~ collinear B B' C) by (intro; apply HNCol2; ColR).
destruct (l8_18_existence A C B') as [C' [HCol HPerp']]; auto.
exists A, B, C, A, B', C'.
assert (HPars : parallelNonReflexive B C B' C')
  by (apply (par_not_col_strict _ _ _ _ B'); Col;
      apply (l12_9 _ _ _ _ A C); Perp; Cop).
assert (HNCol4 : ~ collinear B C C')
  by (apply (par_strict_not_col_4 _ _ B'); auto).
assert_diffs.
assert (HBet : betweenNonStrict A C C').
  {
  apply (col_two_sides_bet _ B); Col.
  apply l9_2, (l9_8_2 _ _ B').
  - repeat split; Col; exists B; split; Col; Between.
  - apply l12_6; Par.
  }
assert (HAC' : A <> C') by (intro; treat_equalities; auto).
assert (HPer' : rightAngle B' C' A)
  by (apply perp_per_1, (perp_col1 _ _ _ C); Col; Perp).
assert (HConga1 : congruentAngles B C A B' C' A) by (apply l11_16; Perp).
assert (HConga2 : congruentAngles C A B C' A B')
  by (apply out2__conga; apply l6_6, bet_out; Between).
split; Col; split.
- intro HE; absurd (B = B'); auto.
  apply (between_cong A); Between.
- split; [|split; auto].
  apply (sams2_suma2__conga456 C A B _ _ _ _ _ _ B C A).
  + SumA.
  + apply (conga2_sams__sams C' A B' A B' C'); CongA; SumA.
  + apply t22_12__rah; Perp.
  + apply (conga3_suma__suma C' A B' A B' C' B' C' A); CongA;
    apply t22_12__rah; auto.
Qed.

End rah_similar.
