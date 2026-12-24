Require Export GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.out_lines.

From Stdlib Require Import Classical.

Section Dedekind_variant.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma dedekind_equiv : dedekind_s_axiom <-> dedekind_variant.
Proof.
split; intros HDede Alpha Beta.
- intros A C HA HC HDij HCut.
  apply HDede; exists A; intros X Y HX HY; apply HCut; assumption.
- intros [A HCut].
  destruct (classic (Beta A)) as [HA|HNA].
    {
    exists A; intros X Y HX HY.
    assert (HBet : betweenNonStrict A X A) by (apply HCut; assumption).
    treat_equalities; Between.
    }
  destruct (classic (exists C, Beta C)) as [[C HC]|HN];
  [|exists A; intros X Y HX HY; exfalso; apply HN; exists Y; apply HY].
  destruct (classic (exists P, Alpha P /\ Beta P)) as [[P [HP1 HP2]]|HNConj];
  [exists P; intros X Y HX HY; apply (between_exchange3 A); auto|].
  destruct (classic (exists X, Alpha X /\ X <> A)) as [HAlpha|HN];
  [|exists A; intros X Y HX HY; destruct (eq_dec_points X A);
    [subst; Between|exfalso; apply HN; exists X; split; assumption]].
  pose (Alpha' := fun X' =>
                    X' = A \/ exists X, Alpha X /\ betweenNonStrict A X' X).
  pose (Beta' := fun Y' => onRay A Y' C /\
                           ~ exists X, Alpha X /\ betweenNonStrict A Y' X).
  cut (exists B, forall X Y, Alpha' X -> Beta' Y -> betweenNonStrict X B Y).
    {
    intros [B HB]; exists B; intros X Y HX HY.
    apply HB; [right; exists X; split; Between|].
    clear X HX; split.
    - destruct HAlpha as [X [HX HXA]].
      apply l6_7 with X; Out.
    - intros [X [HX HAYX]].
      apply HNConj; exists Y.
      assert (HBet : betweenNonStrict A X Y) by auto.
      treat_equalities; split; assumption.
    }
  apply (HDede Alpha' Beta' A C).
  + left; reflexivity.
  + split; [apply out_trivial; intro; subst; auto|].
    intros [X [HX HACX]].
    apply HNConj; exists C.
    assert (HCX : C = X) by (apply (between_equality_2 A); auto).
    subst; split; assumption.
  + intros P HP.
    destruct (classic (exists X, Alpha X /\ betweenNonStrict A P X));
    [left; right|right; split]; auto.
  + intros X' Y' HX' [HY' HN].
    destruct (eq_dec_points X' A) as [|HX'A];
    [subst; split; [Between|destruct HY'; auto]|].
    destruct HX' as [|[X [HX HAX'X]]]; [contradiction|].
    assert (HBet : betweenNonStrict A X C) by (apply HCut; assumption).
    assert (HAX : A <> X) by (apply bet_neq21__neq with X'; assumption).
    assert (HOut : onRay A X' Y')
      by (apply l6_7 with X; [|apply l6_7 with C]; Out).
    assert (HOut' : onRay Y' A X').
      {
      apply not_bet_out; [Col|].
      intro HBet'; apply HN; exists X; split; [assumption|].
      apply between_exchange4 with X'; assumption.
      }
    split; [apply out2__bet; assumption|].
    destruct HOut' as [_ [HY'X' _]]; auto.
Qed.

End Dedekind_variant.