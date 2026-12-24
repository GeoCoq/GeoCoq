Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.midpoint.

Section Dedekind_archimedes.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma archimedes_aux :
  (forall A B C, onRay A B C -> Reach A B A C) -> archimedes_axiom.
Proof.
intros Haux A B C D HAB.
destruct (eq_dec_points C D) as [|HCD].
- subst; exists B; split; [apply grad_init|Le].
- destruct (segment_construction_3 A B C D) as [E [HOut HCong]]; [auto..|].
  destruct (Haux A B E HOut) as [B' [HGrad HLe]].
  exists B'; split; [assumption|apply le_transitivity with A E; Le].
Qed.

(* Unused in GeoCoq. *)
Lemma dedekind_variant__archimedes :
  (forall A B C D, Reach A B C D \/ ~ Reach A B C D) ->
  dedekind_variant -> archimedes_axiom.
Proof.
intros Hdec dedekind.
apply archimedes_aux.
intros A B C HOut.
destruct (Hdec A B A C) as [|HNReach]; [assumption|exfalso].
assert (HX : exists X, forall P Q,
                 (P = A \/ onRay A B P /\ Reach A B A P) ->
                 (onRay A B Q /\ ~ Reach A B A Q) -> betweenNonStrict P X Q).
  {
  apply dedekind with A C.
  - left; reflexivity.
  - split; assumption.
  - intros P HP.
    assert (HOut' : onRay A B P) by (apply l6_7 with C; Out).
    destruct (Hdec A B A P); [left; right|right]; split; assumption.
  - intros P Q [HP|[HP1 HP2]] [HQ1 HQ2].
    + subst; destruct HQ1 as [_ [HQA _]]; split; Between.
    + split; [|intro; subst; apply HQ2, HP2].
      assert (HOut' : onRay A P Q) by (apply l6_7 with B; Out).
      destruct HOut' as [_ [_ [|Habs]]]; [assumption|exfalso].
      apply HQ2; destruct HP2 as [B' [HGrad HLe]].
      exists B'; split; [assumption|apply le_transitivity with A P; Le].
  }
destruct HX as [X HX].
assert (Hdup := HOut); destruct Hdup as [HBA [HCA HBet0]].
assert (HGrad := grad_init A B).
assert (HBet : betweenNonStrict B X C)
  by (apply HX; [right|]; split; Out; exists B; split; Le).
assert (HOut' : onRay A B X) by (apply out_bet_out_1 with C; auto).
destruct HBet0 as [HBet2|HBet2];
[|exfalso; apply HNReach; exists B; split; Le].
absurd (~ Reach A B A X).
- intro HAbs.
  assert (HXB : X <> B) by (intro; apply HAbs; exists B; subst; split; Le).
  destruct (le_cases X A A B) as [HLe|HLe];
  [apply HAbs; exists B; split; Le|].
  assert (HBet3 : betweenNonStrict A B X) by (apply l6_13_1; Le).
  destruct HLe as [X0 [HBet1 HCong]].
  absurd (~ Reach A B A X0).
  + intro HNReach0.
    assert (HXOut : onRay X X0 B).
      {
      apply l6_7 with A; [|apply l6_6]; apply bet_out; Between.
      intro; treat_equalities; auto.
      }
    destruct (le_cases X B X X0) as [HLe|HLe].
    * apply HNReach0; exists B; split; [assumption|].
      exists X0; split; [|Cong].
      apply between_inner_transitivity with X; Between.
      apply between_symmetry, l6_13_1; [apply l6_6|]; assumption.
    * assert (HXX0 : X <> X0) by (intro; treat_equalities; auto).
      apply HXX0, between_equality with B; [apply l6_13_1; assumption|].
      apply between_symmetry, HX; [right; split; [Out|]|split; [|assumption]].
      -- exists B; split; Le.
      -- apply l6_7 with X; [assumption|apply l6_6, bet_out; Between].
         intro; subst X0; apply HXB; symmetry; apply between_cong with A; Cong.
  + intros [B' [HGrad' HLe]].
    destruct (segment_construction A B' A B) as [B1' [HBet' HCong']].
    apply HAbs; exists B1'; split; [apply grad_stab with B'; Cong|].
    apply bet2_le2__le1346 with X0 B'; Le; Between.
    apply cong__le, cong_transitivity with A B; Cong.
- intro HReach.
  destruct (segment_construction_3 X C A B) as [X1 [HOut1 HCong]];
  [intro; subst; contradiction|auto|].
  assert (HBet1 : betweenNonStrict A X X1)
    by (apply between_symmetry, bet_out__bet with C; eBetween).
  apply (not_bet_and_out X1 X C).
  split; [|apply l6_6; assumption].
  apply HX; [right|]; split; [| |apply bet_out; auto|assumption].
  + apply l6_7 with X; [Out|].
    apply bet_out; [intro; treat_equalities; auto|assumption].
  + destruct HReach as [B' [HGrad' HLe]].
    destruct (segment_construction A B' A B) as [B1' [HBet' HCong']].
    exists B1'; split; [apply grad_stab with B'; Cong|].
    apply bet2_le2__le1346 with X B'; Le.
    apply cong__le, cong_transitivity with A B; Cong.
Qed.

(*
Lemma dedekind__archimedes : (forall A B C D, ~ ~ Reach A B C D ->
  Reach A B C D) ->
  dedekind_s_axiom -> archimedes_axiom.
Proof.
  intros Hstab dedekind.
  apply archimedes_aux.
  intros A B C HOut.
  apply Hstab.
  intro HNReach.
  assert (HX : exists X, forall P Q, (onRay A B P /\ ~ ~ Reach A B A P) ->
                                       (onRay A B Q /\ ~ Reach A B A Q) ->
                                         betweenNonStrict P X Q).
  { apply dedekind.
    exists A.
    intros X Y [HXOut HX] [HYOut HY].
    assert (HOut' : onRay A X Y) by (apply l6_7 with B; [apply l6_6|]; trivial).
    destruct (HOut') as [_ [_ [|Habs]]]; trivial.
    exfalso.
    apply HX; clear HX.
    intro HX.
    apply HY.
    destruct HX as [B' [HGrad HLe]].
    exists B'; split; trivial.
    apply le_transitivity with A X; Le.
  }
  destruct HX as [X HX].
  assert_diffs.
  assert (HGrad := grad_init A B).
  assert (HBet : betweenNonStrict B X C).
  { apply HX; split; trivial.
      apply out_trivial; auto.
    intro HAbs; apply HAbs.
    exists B; split; Le.
  }
  assert (onRay A B X) by (apply out_bet_out_1 with C; auto).
  destruct HOut as [_ [_ [HBet2|HBet2]]];
  [|exfalso; apply HNReach; exists B; split; Le].
  absurd (~ Reach A B A X).
  - intro HAbs.
    destruct (eq_dec_points X B).
      subst; apply HAbs; exists B; split; Le.
    destruct (le_cases X A A B) as [HLe|HLe].
      apply HAbs; exists B; split; Le.
    assert (betweenNonStrict A B X) by (apply l6_13_1; Le).
    destruct HLe as [X0 [HBet1 HCong]].
    absurd (~ Reach A B A X0).
    { intro HNReach0.
      assert (HXOut : onRay X X0 B).
        apply l6_7 with A; [|apply l6_6]; apply bet_out; Between.
        intro; treat_equalities; auto.
      destruct (le_cases X B X X0) as [HLe|HLe].
      - apply HNReach0; exists B; split; trivial.
        exists X0; split; Cong.
        apply between_inner_transitivity with X; Between.
        apply between_symmetry, l6_13_1; trivial.
        apply l6_6; trivial.
      - absurd (X = X0).
          assert_diffs; auto.
        apply between_equality with B.
          apply l6_13_1; trivial.
        apply between_symmetry, HX; split; trivial.
          apply out_trivial; auto.
          intro HN; apply HN; exists B; split; Le.
        apply l6_7 with X; trivial.
        apply l6_6, bet_out; Between.
        intro; subst X0; apply HNReach0.
        exists B; split; Le.
    }
    intro HReach.
    destruct HReach as [B' [HGrad' HLe]].
    destruct (segment_construction A B' A B) as [B1' [HBet' HCong']].
    apply HAbs; exists B1'; split.
      apply grad_stab with B'; Cong.
    apply bet2_le2__le1346 with X0 B'; Le; Between.
    apply cong__le, cong_transitivity with A B; Cong.
  - intro HReach.
    destruct (segment_construction_3 X C A B) as [X1 [HOut' HCong]]; auto.
      intro; subst; contradiction.
    assert (HBet1 : betweenNonStrict A X X1).
      apply between_symmetry, bet_out__bet with C; eBetween.
    apply (not_bet_and_out X1 X C).
    split; [|apply l6_6; trivial].
    apply HX; split; trivial; [| |apply bet_out; auto].
    { apply l6_7 with X; trivial.
      assert_diffs; apply bet_out; auto.
    }
    destruct HReach as [B' [HGrad' HLe]].
    destruct (segment_construction A B' A B) as [B1' [HBet' HCong']].
    intro HAbs; apply HAbs.
    exists B1'; split.
      apply grad_stab with B'; Cong.
    apply bet2_le2__le1346 with X B'; Le.
    apply cong__le, cong_transitivity with A B; Cong.
Qed.
*)

End Dedekind_archimedes.