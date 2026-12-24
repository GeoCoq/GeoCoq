Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.saccheri.

Section rah_thales_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma rah__thales_postulate :
  postulate_of_right_saccheri_quadrilaterals -> thales_postulate.
Proof.
intros rah A B C M HM HCong.
destruct (col_dec A B C) as [HCol|HNC];
[|apply (t22_17__rah _ _ _ M); assumption].
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Perp|].
destruct (l7_20 M A C) as [|HM']; [ColR|Cong|subst; Perp|].
assert (B = C) by (apply l7_9 with M A; Midpoint).
subst; Perp.
Qed.

End rah_thales_postulate.
