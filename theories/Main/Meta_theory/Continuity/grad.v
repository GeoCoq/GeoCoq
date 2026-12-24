Require Import GeoCoq.Main.Annexes.orthogonality.
From Stdlib Require Import Relations.

Section Grad.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma grad__bet : forall A B C, Grad A B C -> betweenNonStrict A B C.
Proof.
intros A B C HG; induction HG; [Between|eBetween].
Qed.

Lemma grad__col : forall A B C, Grad A B C -> collinear A B C.
Proof.
intros A B C HG; apply bet_col, grad__bet, HG.
Qed.

Lemma grad_neq__neq13 : forall A B C, Grad A B C -> A <> B -> A <> C.
Proof.
intros A B C HG HAB HAC; subst C.
apply HAB, between_identity, grad__bet, HG.
Qed.

Lemma grad112__eq : forall A B, Grad A A B -> A = B.
Proof.
intros A B HG.
assert (HG' : exists A', A' = A /\ Grad A A' B)
  by (exists A; split; [reflexivity|assumption]).
destruct HG' as [A' [HEq HG']]; clear HG; revert HEq.
induction HG' as [|A B C C' HG IH HBet HCong]; [auto|intro HEq].
treat_equalities; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma grad_neq__neq12 : forall A B C, Grad A B C -> A <> C -> A <> B.
Proof.
intros A B C HG HAC HAB; subst B; apply HAC, grad112__eq, HG.
Qed.

Lemma grad121__eq : forall A B, Grad A B A -> A = B.
Proof.
intros A B HG; apply between_identity, grad__bet, HG.
Qed.

Lemma grad__le : forall A B C, Grad A B C -> lessEqual A B A C.
Proof.
intros A B C HG; apply grad__bet in HG.
exists B; split; Cong.
Qed.

Lemma bet_cong2_grad__grad2 : forall A B C D E F,
  Grad A B C -> betweenNonStrict D E F ->
  congruent A B D E -> congruent B C E F ->
  Grad2 A B C D E F.
Proof.
intros A B C D E F HGrad.
destruct (eq_dec_points D E) as [|HDE].
  {
  intros HBet HCong1 HCong2; treat_equalities.
  apply grad112__eq in HGrad; treat_equalities; apply grad2_init.
  }
revert F.
induction HGrad as [A B|A B C C' HGrad IH HBet1 HCong1].
- intros F HBet HCong1 HCong2; treat_equalities; apply grad2_init.
- intros F' HBet HCong2 HCong3.
  destruct (segment_construction D E B C) as [F [HBet2 HCong4]].
  destruct (eq_dec_points E F) as [|HEF];
  [treat_equalities; apply grad2_stab with B E; [apply grad2_init|..|CongR];
   assumption|].
  assert (HBet3 : betweenNonStrict B C C')
    by (apply grad__bet in HGrad; apply between_exchange3 with A; assumption).
  assert (HBet4 : betweenNonStrict E F F').
    {
    apply cong_preserves_bet with B C C'; Cong.
    assert (HBC : B <> C) by (intro; treat_equalities; auto).
    apply l6_2 with D; Between.
    intro; treat_equalities; auto.
    }
  apply grad2_stab with C F; Cong.
  + apply outer_transitivity_between2 with E; assumption.
  + apply cong_transitivity with A B; [Cong|].
    apply cong_transitivity with C C'; [assumption|].
    apply l4_3_1 with B E; Cong.
Qed.

Lemma grad2__grad123 : forall A B C D E F, Grad2 A B C D E F -> Grad A B C.
Proof.
intros A B C D E F HG; induction HG;
[apply grad_init|apply (grad_stab _ _ C); auto].
Qed.

Lemma grad2__grad456 : forall A B C D E F, Grad2 A B C D E F -> Grad D E F.
Proof.
intros A B C D E F HG; induction HG;
[apply grad_init|apply (grad_stab _ _ F); auto].
Qed.

Lemma grad_sum : forall A B C D E,
  Grad A B C -> Grad A B D -> betweenNonStrict A C E -> congruent A D C E ->
  Grad A B E.
Proof.
intros A B C D E HGC HGD.
destruct (eq_dec_points A B) as [|HAB].
  {
  intros HBet HCong; subst B.
  assert (HAC : A = C) by (apply grad112__eq; assumption).
  assert (HAD : A = D) by (apply grad112__eq; assumption).
  treat_equalities; assumption.
  }
revert E.
induction HGD as [A B|A B D D' HGD IH HBet0 HCong0];
[intro E; apply grad_stab; assumption|].
intros E' HBet' HCong'.
destruct (segment_construction A C A D) as [E [HBet HCong]].
assert (HBet1 : betweenNonStrict A B C) by (apply grad__bet; assumption).
assert (HBet2 : betweenNonStrict A B D) by (apply grad__bet; assumption).
assert (HBet3 : betweenNonStrict C E E').
  {
  apply l6_13_1.
  - assert (HAD : A <> D) by (intro; treat_equalities; auto).
    assert (HAD' : A <> D') by (intro; treat_equalities; auto).
    assert (HAC : A <> C) by (intro; treat_equalities; auto).
    assert (HCE : C <> E) by (intro; treat_equalities; auto).
    assert (HCE' : C <> E') by (intro; treat_equalities; auto).
    apply l6_2 with A; Between.
  - apply (l5_6 A D A D'); Cong.
    apply bet__le1213; assumption.
  }
apply grad_stab with E; auto with cong; [eBetween|].
apply cong_transitivity with D D'; [assumption|].
apply l4_3_1 with A C; Cong.
Qed.

Lemma gradexp__grad : forall A B C, GradExp A B C -> Grad A B C.
Proof.
intros A B C HG; induction HG;
[apply grad_init|apply grad_sum with C C; auto].
Qed.

(* Unused in GeoCoq. *)
Lemma gradexp_le__reach : forall A B C D B',
  GradExp A B B' -> lessEqual C D A B' ->
  Reach A B C D.
Proof.
intros A B C D B' HGE HLe.
exists B'; split; [apply gradexp__grad|]; assumption.
Qed.

Lemma grad__ex_gradexp_le : forall A B C,
  Grad A B C ->
  exists D, GradExp A B D /\ lessEqual A C A D.
Proof.
intros A B C HG; induction HG as [A B|A B C C' HG IH HBet HCong].
- exists B; split; [apply gradexp_init|Le].
- destruct IH as [D [HGE HLe]].
  destruct (segment_construction A D A D) as [D' [HBet' HCong']].
  exists D'; split; [apply gradexp_stab with D; Cong|].
  apply bet2_le2__le1346 with C D; Le.
  apply gradexp__grad, grad__bet in HGE.
  apply l5_6 with A B A D; Cong; Le.
Qed.

Lemma reach__ex_gradexp_le : forall A B C D,
  Reach A B C D -> exists B', GradExp A B B' /\ lessEqual C D A B'.
Proof.
intros A B C D [B0 [HG HLe]].
destruct (grad__ex_gradexp_le A B B0 HG) as [B' [HG2 HLe2]].
exists B'; split; [assumption|].
apply le_transitivity with A B0; assumption.
Qed.

Lemma gradexp2__gradexp123 : forall A B C D E F,
  GradExp2 A B C D E F -> GradExp A B C.
Proof.
intros A B C D E F HG; induction HG;
[apply gradexp_init|apply (gradexp_stab _ _ C); auto].
Qed.

(* Unused in GeoCoq. *)
Lemma gradexp2__gradexp456 : forall A B C D E F,
  GradExp2 A B C D E F -> GradExp D E F.
Proof.
intros A B C D E F HG; induction HG;
[apply gradexp_init|apply (gradexp_stab _ _ F); auto].
Qed.

Inductive GradExpInv : Tpoint -> Tpoint -> Tpoint -> Prop :=
    gradexpinv_init : forall A B, GradExpInv A B B
  | gradexpinv_stab : forall A B B' C,
                        betweenNonStrict A B' B -> congruent A B' B' B ->
                        GradExpInv A B C -> GradExpInv A B' C.

Lemma gradexp_clos_trans : forall A B C, GradExp A B C <->
  clos_refl_trans_n1 Tpoint (fun X Y => midpoint X A Y) B C.
Proof.
intros A B C; split; intro HG; induction HG; try constructor.
- apply Relation_Operators.rtn1_trans with C; [split|]; assumption.
- apply gradexp_stab with y; Between; Cong.
Qed.

Lemma gradexpinv_clos_trans : forall A B C, GradExpInv A B C <->
  clos_refl_trans_1n Tpoint (fun X Y => midpoint X A Y) B C.
Proof.
intros A B C; split; intro HG; induction HG; try constructor.
- apply Relation_Operators.rt1n_trans with B; [split|]; assumption.
- apply gradexpinv_stab with y; Between; Cong.
Qed.

Lemma gradexp__gradexpinv : forall A B C,
  GradExp A B C <-> GradExpInv A B C.
Proof.
intros A B C.
rewrite gradexp_clos_trans, gradexpinv_clos_trans.
rewrite <- clos_rt_rt1n_iff, <- clos_rt_rtn1_iff.
reflexivity.
Qed.

(** D is the last graduation of A B before or equal to C, and E the first
    graduation after C. *)

Lemma reach__grad_min : forall A B C,
  A <> B -> betweenNonStrict A B C -> Reach A B A C ->
  exists D E, betweenNonStrict A D C /\ Grad A B D /\ E <> C /\
              betweenNonStrict A C E /\ betweenNonStrict A D E /\
              congruent A B D E.
Proof.
intros A B C HAB HBet [D [HD1 HD2]].
apply l6_13_1 in HD2;
[|apply l6_7 with B; [apply l6_6|]; apply bet_out; auto; apply grad__bet, HD1].
generalize dependent C.
induction HD1 as [A B|A B C0 C' HD1 IH HBet0 HCong0]; intros C HBet HD2.
- assert (HBC : B = C) by (apply between_equality with A; Between); subst C.
  destruct (segment_construction A B A B) as [C [HBet' HCong']].
  assert (HBC : B <> C) by (intro; treat_equalities; auto).
  exists B, C; repeat split; Between; Cong; constructor.
- destruct (l5_3 A C C0 C') as [HBet1|HBet1]; [assumption..| |].
  + apply IH; assumption.
  + destruct (eq_dec_points C' C) as [|HC'C].
    * subst C.
      destruct (segment_construction A C' A B) as [C'' [HBet' HCong']].
      assert (HC'C'' : C' <> C'') by (intro; treat_equalities; auto).
      exists C', C''; repeat split; Cong.
      apply grad_stab with C0; assumption.
    * exists C0, C'; repeat split; assumption.
Qed.

Lemma reach__ex_gradexp_lt : forall A B P Q,
  A <> B -> Reach P Q A B -> exists C, GradExp A C B /\ lessThan A C P Q.
Proof.
intros A B P Q HAB HReach.
apply reach__ex_gradexp_le in HReach; [destruct HReach as [R [HR1 HR2]]|..].
generalize dependent B.
induction HR1 as [P Q|P Q R R' HR1 IH HBet HCong];
intros B HAB HLe.
- destruct (midpoint_existence A B) as [C [HBet' HCong']].
  exists C; split.
  + rewrite gradexp__gradexpinv.
    apply gradexpinv_stab with B; [assumption|assumption|constructor].
  + apply le3456_lt__lt with A B; [|assumption].
    split; [Le|].
    intro HCong''; assert (HCB : C = B) by (apply (between_cong A); assumption).
    treat_equalities; auto.
- destruct (midpoint_existence A B) as [M HM].
  assert (HAM : A <> M) by (intro; treat_equalities; auto).
  destruct (IH M) as [C [HC1 HC2]]; [assumption| |].
  + apply le_mid2__le12 with B R'; [|split|]; assumption.
  + exists C; split; [|assumption].
    destruct HM as [HBetM HCongM].
    apply gradexp_stab with M; assumption.
Qed.

End Grad.

#[global]
Hint Resolve grad__bet : between.
#[global]
Hint Resolve grad__col : col.
#[global]
Hint Resolve grad__le : le.