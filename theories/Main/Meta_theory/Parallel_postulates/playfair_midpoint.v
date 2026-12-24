Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Tarski_dev.Ch13_1_projections.

Section playfair_midpoints.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma playfair_s_postulate_implies_midpoint_converse_postulate :
  playfair_s_postulate -> midpoint_converse_postulate.
Proof.
intros HP A B C P Q HNC HM HPar HCol.
destruct (midpoint_existence A C) as [X HX].
assert (HXQ : X = Q).
  {
  assert (HPars : parallelNonReflexive A B X P)
    by (apply triangle_mid_par with C; assumption).
  assert_diffs; assert_cols.
  apply l6_21 with A C P Q; [|auto|Col|Col| |Col].
  - intro; assert (collinear A B C) by ColR; contradiction.
  - destruct (HP A B Q P X P P) as [HCol1 HCol2]; Col.
    apply par_strict_par; Par.
  }
treat_equalities; assumption.
Qed.

End playfair_midpoints.
