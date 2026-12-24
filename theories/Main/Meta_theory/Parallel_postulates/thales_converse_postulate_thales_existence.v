Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Tarski_dev.Ch10_line_reflexivity.

Section thales_converse_postulate_thales_existence.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma thales_converse_postulate__thales_existence :
  thales_converse_postulate -> existential_thales_postulate.
Proof.
intro thales.
destruct lower_dim_ex as [C [A [B0 HNC]]].
assert (HNCol : ~ collinear C A B0) by (unfold collinear; assumption).
destruct (l10_15 C A C B0) as [B [HPerp HOS]]; Col.
assert (HNCol' : ~ collinear C A B)
  by (apply (one_side_not_col123 _ _ _ B0); Side).
assert (HPer : rightAngle A C B) by Perp.
destruct (midpoint_existence A B) as [M HM].
exists A, B, C, M.
repeat (split; Col).
apply (thales _ B); assumption.
Qed.

End thales_converse_postulate_thales_existence.
