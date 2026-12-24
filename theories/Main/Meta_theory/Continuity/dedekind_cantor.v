Require Export GeoCoq.Axioms.continuity_axioms.
Require Export GeoCoq.Main.Annexes.midpoint.
From Stdlib Require Import Arith.

Section Dedekind_cantor.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma nested__diff0 : forall A B,
  Nested A B -> forall n An Bn, A n An -> B n Bn -> An <> Bn.
Proof.
intros A B [HEx HAB] [|n].
- intros A0 B0 HA0 HB0.
  destruct (HEx 1) as [A1 [B1 [HA1 HB1]]].
  destruct (HAB O A0 A1 B1 B0) as [HBet1 [HBet2 HNeq]]; [assumption..|].
  intro; treat_equalities; auto.
- intros Am Bm HAm HBm.
  destruct (HEx n) as [An [Bn [HAn HBn]]].
  destruct (HAB n An Am Bm Bn) as [HBet1 [HBet2 HNeq]]; assumption.
Qed.

Lemma nested_sym : forall A B, Nested A B -> Nested B A.
Proof.
intros A B [HEx HAB]; split; intro n.
- destruct (HEx n) as [An [Bn [HAn HBn]]]; exists Bn, An; split; assumption.
- intros Bn Bm Am An HBn HBm HAm HAn.
  destruct (HAB n An Am Bm Bn HAn HAm HBm HBn) as [HBet1 [HBet2 HNeq]].
  repeat split; Between.
Qed.

Lemma nested__ex_left : forall A B n, Nested A B -> exists An, A n An.
Proof.
intros A B n [HEx _].
destruct (HEx n) as [An [_ [HAn _]]]; exists An; assumption.
Qed.

Lemma nested__ex_right : forall A B n, Nested A B -> exists Bn, B n Bn.
Proof.
intros A B n HAB; apply nested__ex_left with A, nested_sym, HAB.
Qed.

Lemma nested_aux1 : forall A B n m An Am Bm,
  Nested A B -> n < m -> A n An -> A m Am -> B m Bm ->
  betweenNonStrict An Am Bm.
Proof.
intros A B n m An Am Bm [HEx HAB] HLt.
destruct (HEx n) as [_ [Bn [_ HBn]]].
revert Am Bm.
induction HLt as [|m HLt IH].
- intros Am Bm HAn HAm HBm.
  destruct (HAB n An Am Bm Bn) as [HBet _]; assumption.
- intros Am' Bm' HAn HAm' HBm'.
  destruct (HEx m) as [Am [Bm [HAm HBm]]].
  assert (HBet : betweenNonStrict An Am Bm) by (apply IH; assumption).
  destruct (HAB m Am Am' Bm' Bm) as [HBet1 [HBet2 HNeq]]; [assumption..|].
  assert (HBet3 : betweenNonStrict An Am Bm') by eBetween.
  clear HBet HBet2; eBetween.
Qed.

Lemma nested_aux2 : forall A B n m An Am Bn,
  Nested A B -> n < m -> A n An -> A m Am -> B n Bn ->
  betweenNonStrict An Am Bn.
Proof.
intros A B n m An Am Bn HAB HLt HAn HAm HBn.
destruct (nested__ex_right A B m HAB) as [Bm HBm].
apply outer_transitivity_between with Bm.
- apply (nested_aux1 A B n m); assumption.
- apply between_symmetry, (nested_aux1 B A n m); auto using nested_sym.
- apply (nested__diff0 A B HAB m); assumption.
Qed.

Lemma nested__bet : forall A B n n1 m An An1 Bm,
  Nested A B -> n < n1 -> A n An -> A n1 An1 -> B m Bm ->
  betweenNonStrict An An1 Bm.
Proof.
intros A B n n1 m An An1 Bm HAB HLt HAn HAn1 HBm.
destruct (Nat.eq_dec n1 m) as [|HNeq];
[subst n1; apply (nested_aux1 A B n m); assumption|].
destruct (nested__ex_right A B n1 HAB) as [Bn1 HBn1].
assert (HBet : betweenNonStrict An An1 Bn1)
  by (apply (nested_aux1 A B n n1); assumption).
destruct (Nat.lt_gt_cases n1 m) as [[HLt1|HLt1] _]; [assumption| |].
- apply between_inner_transitivity with Bn1; [assumption|].
  apply between_symmetry, (nested_aux2 B A n1 m); auto using nested_sym.
- apply outer_transitivity_between with Bn1; [assumption| |].
  + apply between_symmetry, (nested_aux1 B A m n1); auto using nested_sym.
  + apply (nested__diff0 A B HAB n1); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma nested__diff : forall A B n m An Bm,
  Nested A B -> A n An -> B m Bm -> An <> Bm.
Proof.
intros A B n m An Bm HAB HAn HBm.
destruct (Nat.lt_trichotomy n m) as [HLt|[HEq|HLt]].
- destruct (nested__ex_left A B m HAB) as [Am HAm].
  apply bet_neq23__neq with Am.
  + apply (nested__bet A B n m m); assumption.
  + apply (nested__diff0 A B HAB m); assumption.
- subst; apply (nested__diff0 A B HAB m); assumption.
- destruct (nested__ex_right A B n HAB) as [Bn HBn].
  apply nested_sym in HAB.
  apply not_eq_sym, bet_neq23__neq with Bn.
  + apply (nested__bet B A m n n); assumption.
  + apply (nested__diff0 B A HAB n); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma dedekind__cantor : dedekind_s_axiom -> cantor_s_axiom.
Proof.
intros HDede A B HAB.
destruct (HDede (fun An => exists n, 0 < n /\ A n An)
                (fun Bm => exists m, B m Bm)) as [X HX].
  {
  destruct (nested__ex_left A B 0 HAB) as [A0 HA0].
  exists A0; intros An Bm [n [Hn HAn]] [m HBm].
  apply (nested__bet A B 0 n m); assumption.
  }
exists X; intros n An Bn HAn HBn.
destruct (Nat.eq_0_gt_0_cases n) as [|Hn];
[|apply HX; [exists n|exists n]; auto].
subst; destruct (nested__ex_left A B 1 HAB) as [A1 HA1].
apply between_exchange2 with A1.
- apply (nested_aux2 A B 0 1); auto.
- apply HX; [exists 1; split|exists 0]; auto.
Qed.

End Dedekind_cantor.