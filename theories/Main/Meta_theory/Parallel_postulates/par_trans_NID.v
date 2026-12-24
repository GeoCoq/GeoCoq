Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_trans_NID.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma par_dec_NID :
  decidability_of_parallelism <-> decidability_of_not_intersection.
Proof.
split; intros Hdec A B C D; destruct (cop_dec A B C D) as [HCop|HNCop].
- destruct (Hdec A B C D) as [[HParS|Heq]|HNPar].
  + left; unfold parallelNonReflexive in HParS; spliter; assumption.
  + right; intro Habs; apply Habs; exists B; spliter; Col.
  + right; intro Habs.
    destruct (eq_dec_points A B) as [|HAB];
    [apply Habs; exists C; subst; split; Col|].
    destruct (eq_dec_points C D) as [|HCD];
    [apply Habs; exists A; subst; split; Col|].
    apply HNPar; left; unfold parallelNonReflexive; repeat split; assumption.
- left; intros [I [HI1 HI2]]; apply HNCop; exists I; left; split; Col.
- destruct (eq_dec_points A B) as [|HAB];
  [right; subst; intro; assert_diffs; auto|].
  destruct (eq_dec_points C D) as [|HCD];
  [right; subst; intro; assert_diffs; auto|].
  destruct (col_dec A C D) as [HACD|HNACD].
  + destruct (col_dec B C D) as [HBCD|HNBCD];
    [left; right; repeat split; assumption|].
    right; intros [[_ Habs]|HPar];
    [apply Habs; exists A; split; Col|spliter; auto].
  + destruct (Hdec A B C D) as [HPar|HNPar];
    [left; left; repeat split; assumption|].
    right; intros [HParS|Heq];
    [apply HNPar; unfold parallelNonReflexive in HParS; spliter; assumption
    |spliter; auto].
- right; intro HPar; apply HNCop, par__coplanar, HPar.
Qed.

Lemma par_trans__par_dec :
  postulate_of_transitivity_of_parallelism ->
  decidability_of_parallelism.
Proof.
intros HTP A B C D.
destruct (eq_dec_points A B) as [HAB|HAB];
[treat_equalities; right; intro; assert_diffs; auto|].
destruct (eq_dec_points C D) as [HCD|HCD];
[treat_equalities; right; intro; assert_diffs; auto|].
destruct (parallel_existence1 A B C HAB) as [D' HPar].
destruct (col_dec C D D') as [HCol|HNCol];
[left; apply par_col_par with D'; Par; Col
|right; intro; apply HNCol, par_id, HTP with A B; Par].
Qed.

(*
Lemma col_int : forall A B C,
  collinear A B C <->
  ~ (~ betweenNonStrict A B C /\ ~ betweenNonStrict B C A /\
     ~ betweenNonStrict C A B).
Proof.
intros A B C; unfold Col.
induction (bet_dec A B C); induction (bet_dec B C A); induction (bet_dec C A B);
intuition.
Qed.
*)

Definition playfair_ter := forall A1 A2 B1 B2 C1 C2 P,
  A1 <> A2 -> B1 <> B2 -> C1 <> C2 ->
  collinear P B1 B2 -> collinear P C1 C2 ->
  ~ (collinear A1 B1 B2 /\ collinear A2 B1 B2) ->
  ~ (collinear A1 C1 C2 /\ collinear A2 C1 C2) ->
  ~ (collinear C1 B1 B2 /\ collinear C2 B1 B2) ->
  (exists I, ~ (~ (collinear A1 A2 I /\ collinear B1 B2 I) /\
                ~ (collinear A1 B1 I /\ collinear A2 B2 I) /\
                ~ (collinear A1 B2 I /\ collinear A2 B1 I))) ->
  (exists I, ~ (~ (collinear A1 A2 I /\ collinear C1 C2 I) /\
               ~ (collinear A1 C1 I /\ collinear A2 C2 I) /\
               ~ (collinear A1 C2 I /\ collinear A2 C1 I))) ->
  ~ (~ (exists I, collinear I A1 A2 /\ collinear I B1 B2) /\
     ~ (exists I, collinear I A1 A2 /\ collinear I C1 C2)).

Definition playfair_quater_qf A1 A2 B1 B2 C1 C2 P :=
  A1 <> A2 /\ B1 <> B2 /\ C1 <> C2 /\
  collinear P B1 B2 /\ collinear P C1 C2 /\
  ~ (collinear A1 B1 B2 /\ collinear A2 B1 B2) /\
  ~ (collinear A1 C1 C2 /\ collinear A2 C1 C2) /\
  ~ (collinear C1 B1 B2 /\ collinear C2 B1 B2) /\
  (exists I, ~ (~ (collinear A1 A2 I /\ collinear B1 B2 I) /\
                ~ (collinear A1 B1 I /\ collinear A2 B2 I) /\
                ~ (collinear A1 B2 I /\ collinear A2 B1 I))) /\
  (exists I, ~ (~ (collinear A1 A2 I /\ collinear C1 C2 I) /\
                ~ (collinear A1 C1 I /\ collinear A2 C2 I) /\
                ~ (collinear A1 C2 I /\ collinear A2 C1 I))) /\
  ~ (exists I, collinear I A1 A2 /\ collinear I B1 B2) /\
  ~ (exists I, collinear I A1 A2 /\ collinear I C1 C2).

Definition playfair_quater := ~ exists A1 A2 B1 B2 C1 C2 P,
  playfair_quater_qf A1 A2 B1 B2 C1 C2 P.

Lemma col2_dec : forall A B C D E F,
  (collinear A B C /\ collinear D E F) \/
  ~ (collinear A B C /\ collinear D E F).
Proof.
intros A B C D E F.
destruct (col_dec A B C); destruct (col_dec D E F);
[left; split; assumption|right; intros [HC1 HC2]; auto..].
Qed.

(** The quantifier-free condition used in playfair_ter and playfair_quater is
    equivalent to coplanarity. *)

Lemma ex_qf__coplanar : forall A1 A2 B1 B2,
  (exists I, ~ (~ (collinear A1 A2 I /\ collinear B1 B2 I) /\
                ~ (collinear A1 B1 I /\ collinear A2 B2 I) /\
                ~ (collinear A1 B2 I /\ collinear A2 B1 I))) ->
  Coplanar A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 [I HI]; exists I.
destruct (col2_dec A1 A2 I B1 B2 I) as [|H1]; [left; assumption|].
destruct (col2_dec A1 B1 I A2 B2 I) as [|H2]; [right; left; assumption|].
destruct (col2_dec A1 B2 I A2 B1 I) as [|H3]; [right; right; assumption|].
exfalso; apply HI; repeat split; assumption.
Qed.

Lemma coplanar__ex_qf : forall A1 A2 B1 B2,
  Coplanar A1 A2 B1 B2 ->
  exists I, ~ (~ (collinear A1 A2 I /\ collinear B1 B2 I) /\
               ~ (collinear A1 B1 I /\ collinear A2 B2 I) /\
               ~ (collinear A1 B2 I /\ collinear A2 B1 I)).
Proof.
intros A1 A2 B1 B2 [I HI]; exists I; intros [H1 [H2 H3]].
destruct HI as [HI|[HI|HI]]; [apply H1|apply H2|apply H3];
spliter; split; Col.
Qed.

Lemma playfair__playfair_ter :
  playfair_s_postulate -> playfair_ter.
Proof.
intros HP A1 A2 B1 B2 C1 C2 P HA HB HC HP1 HP2 HNC1 HNC2 HNC3 HIAB HIAC.
intros [HAB HAC]; apply HNC3.
apply (HP A1 A2 B1 B2 C1 C2 P); Col; left;
repeat (split; Col); apply ex_qf__coplanar; assumption.
Qed.

Lemma playfair__playfair_quater :
  playfair_s_postulate -> playfair_quater.
Proof.
intros HP [A1 [A2 [B1 [B2 [C1 [C2 [P HPQ]]]]]]].
destruct HPQ as [HD1 [HD2 [HD3 [HC1 [HC2 HPQ]]]]].
destruct HPQ as [HNC1 [HNC2 [HNC3 [HIAB [HIAC [HNI1 HNI2]]]]]].
apply HNC3, (HP A1 A2 B1 B2 C1 C2 P); Col; left;
repeat (split; try assumption); auto; apply ex_qf__coplanar; assumption.
Qed.

Lemma playfair_ter__playfair :
  playfair_ter -> playfair_s_postulate.
Proof.
intros HP A1 A2 B1 B2 C1 C2 P HPar1 HP1 HPar2 HP2.
destruct (col_dec A1 B1 B2) as [HNC1|HNC1].
- assert (HA : A1 <> A2) by (assert_diffs; auto).
  assert (HB : B1 <> B2) by (assert_diffs; auto).
  assert (HC : C1 <> C2) by (assert_diffs; auto).
  apply (not_strict_par _ _ _ _ A1) in HPar1; Col.
  destruct HPar1 as [HC1 HC2]; clear HNC1.
  apply (not_strict_par _ _ _ _ P) in HPar2; spliter; [split|..]; ColR.
- destruct (col_dec A1 C1 C2) as [HNC2|HNC2].
  + assert (HA : A1 <> A2) by (assert_diffs; auto).
    assert (HB : B1 <> B2) by (assert_diffs; auto).
    assert (HC : C1 <> C2) by (assert_diffs; auto).
    apply (not_strict_par _ _ _ _ A1) in HPar2; Col.
    destruct HPar2 as [HC1 HC2]; clear HNC2.
    apply (not_strict_par _ _ _ _ P) in HPar1; spliter; [split|..]; ColR.
  + assert (HNN : ~ ~ (collinear C1 B1 B2 /\ collinear C2 B1 B2) ->
                  collinear C1 B1 B2 /\ collinear C2 B1 B2)
      by (destruct (col_dec C1 B1 B2); destruct (col_dec C2 B1 B2); intuition).
    assert_diffs; apply HNN; clear HNN; intro HNC3.
    apply (HP A1 A2 B1 B2 C1 C2 P); Col; try (intros [HC1 HC2]; auto);
    [apply coplanar__ex_qf, par__coplanar; assumption
    |apply coplanar__ex_qf, par__coplanar; assumption|].
    apply par_symmetry in HPar1; apply par_symmetry in HPar2.
    apply (par_not_col_strict _ _ _ _ A1) in HPar1; Col.
    apply (par_not_col_strict _ _ _ _ A1) in HPar2; Col.
    destruct HPar1 as [_ HI1]; destruct HPar2 as [_ HI2].
    split; intros [I [HC1 HC2]]; [apply HI1|apply HI2]; exists I; Col.
Qed.

Lemma not_ex_forall_not_7 :
  forall (T : Type) (P : T -> T -> T -> T -> T -> T -> T -> Prop),
  ~(exists x1 : T, exists x2 : T, exists x3 : T,
    exists x4 : T, exists x5 : T, exists x6 : T,
    exists x7 :T, P x1 x2 x3 x4 x5 x6 x7) <->
  forall x1 : T, forall x2 : T, forall x3 : T,
  forall x4 : T, forall x5 : T, forall x6 : T,
  forall x7 : T, ~ P x1 x2 x3 x4 x5 x6 x7.
Proof.
intros T P; split; intro H1; intros; intro H2;
[apply H1; exists x1, x2, x3, x4, x5, x6, x7; auto|].
destruct H2 as [x1 [x2 [x3 [x4 [x5 [x6 [x7 H2]]]]]]].
apply (H1 x1 x2 x3 x4 x5 x6 x7); auto.
Qed.

Lemma playfair_quater__playfair :
  playfair_quater -> playfair_s_postulate.
Proof.
intros HP A1 A2 B1 B2 C1 C2 P HPar1 HP1 HPar2 HP2.
assert (HEq : playfair_quater <->
              forall A1 A2 B1 B2 C1 C2 P,
                ~ playfair_quater_qf A1 A2 B1 B2 C1 C2 P)
  by (apply not_ex_forall_not_7).
rewrite HEq in HP; clear HEq.
assert (HEq : collinear C1 B1 B2 /\ collinear C2 B1 B2 <->
              ~ ~ (collinear C1 B1 B2 /\ collinear C2 B1 B2))
  by (destruct (col_dec C1 B1 B2); destruct (col_dec C2 B1 B2); tauto).
apply HEq; clear HEq; intro HNC; apply (HP A1 A2 B1 B2 C1 C2 P).
assert_diffs.
repeat (split; [assumption|]).
assert (HNC1 : ~ collinear A1 B1 B2).
  {
  intro HCol.
  apply (not_strict_par _ _ _ _ A1) in HPar1; Col; spliter.
  apply (not_strict_par _ _ _ _ P) in HPar2; spliter;
  [apply HNC; split|..]; ColR.
  }
assert (HNC2 : ~ collinear A1 C1 C2).
  {
  intro HCol.
  apply (not_strict_par _ _ _ _ A1) in HPar2; Col; spliter.
  apply (not_strict_par _ _ _ _ P) in HPar1; spliter;
  [apply HNC; split|..]; ColR.
  }
apply par_symmetry in HPar1; apply (par_not_col_strict _ _ _ _ A1) in HPar1;
Col; apply par_strict_symmetry in HPar1; destruct HPar1 as [HCop1 HPar1].
apply par_symmetry in HPar2; apply (par_not_col_strict _ _ _ _ A1) in HPar2;
Col; apply par_strict_symmetry in HPar2; destruct HPar2 as [HCop2 HPar2].
repeat (split; [tauto|]); intuition; apply coplanar__ex_qf; assumption.
Qed.

End par_trans_NID.
