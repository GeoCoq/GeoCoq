Require Export GeoCoq.Main.Tarski_dev.Ch15_lengths.

Section PythagoreanFun.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma Ps_Col : forall O E A, Ps O E A -> collinear O E A.
Proof.
intros O E A HPs.
apply out_col in HPs; Col.
Qed.

Lemma PythRel_exists : forall O E E', ~ collinear O E  E' -> forall A B,
  collinear O E A -> collinear O E B ->
  exists C, PythRel O E E' A B C.
Proof.
intros O E E' HNC A B HA HB.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (eq_dec_points O B) as [|HOB].
- subst B; exists A.
  split; [repeat split; Col|left; split; [|left]; reflexivity].
- destruct (perp_exists O E O) as [X HX]; [auto|].
  assert (HXO : X <> O) by (apply perp_distinct in HX; destruct HX; auto).
  destruct (segment_construction_2 X O O B HXO) as [B' [HB1 HB2]].
  destruct (segment_construction_2 E O A B') as [C [HC1 HC2]]; [auto|].
  exists C; split; [repeat split; [assumption..|destruct HC1; Col]|right].
  exists B'; split; [|split; Cong].
  assert (HB'O : B' <> O)
    by (intro; subst; apply HOB, (cong_reverse_identity O); Cong).
  assert (HPerp : perpendicular O X O B)
    by (apply (perp_col1 O X O E B); Col; Perp).
  apply perp_sym, (perp_col1 O B O X B'); [auto|Perp|destruct HB1; Col].
Qed.

Lemma PythOK : forall O E E' A B C A2 B2 C2,
  PythRel O E E' A B C ->
  Prod O E E' A A A2 -> Prod O E E' B B B2 -> Prod O E E' C C C2 ->
  Sum O E E' A2 B2 C2.
Proof.
intros O E E' A B C A2 B2 C2 [[HNC [HColA [HColB HColC]]] HPyth] HA2 HB2
  HC2.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct HPyth as [[HOB HAC]|[B' [HPerp [HCongB HCongC]]]].
- subst B; rewrite (prod_O_l_eq O E E' O B2 HB2).
  replace C2 with A2;
    [apply sum_A_O; [|destruct (prod_ar2 O E E' A A A2 HA2) as [_ [_ [_ ?]]]];
     assumption|].
  apply (prod_uniqueness O E E' C C); [|assumption].
  destruct HAC as [|HOpp]; [subst; assumption|].
  apply (prod_opp2 O E E' A A A2); assumption.
- assert (Hsq : forall P Q X X2,
            collinear O E X -> congruent O X P Q -> Prod O E E' X X X2 ->
            exists L, Length O E E' P Q L /\ Prod O E E' L L X2).
    {
    intros P Q X X2 HColX HCong HX2.
    destruct (length_existence O E E' P Q HNC) as [L HL].
    exists L; split; [assumption|].
    assert (HColL : collinear O E L)
      by (destruct HL as [_ [? _]]; assumption).
    assert (HCong' : congruent O X O L)
      by (apply cong_transitivity with P Q; [|apply (length_cong O E E')];
          assumption).
    destruct (l7_20 O X L) as [|HMid]; [ColR|assumption|subst; assumption|].
    assert (HOpp : Opp O E E' X L)
      by (apply midpoint_opp; [repeat split; Col|assumption]).
    apply (prod_opp2 O E E' X X X2); assumption.
    }
  destruct (Hsq A O A A2) as [LA [HLA HLA2]]; [assumption|Cong|assumption|].
  destruct (Hsq B' O B B2) as [LB [HLB HLB2]]; [assumption|Cong|assumption|].
  destruct (Hsq A B' C C2) as [LC [HLC HLC2]]; [assumption..|].
  apply (pythagoras O E E' A B' O LA LB LC); try assumption.
  assert_diffs; apply l8_2, per_col with B; [auto|apply perp_per_1; Perp|ColR].
Qed.

Lemma PythRel_uniqueness : forall O E E' A B C1 C2,
  PythRel O E E' A B C1 ->
  PythRel O E E' A B C2 ->
  ((Ps O E C1 /\ Ps O E C2) \/ C1 = O)->
  C1 = C2.
Proof.
intros O E E' A B C1 C2 HP1 HP2 HOr.
destruct HP1 as [[HNC [HA [HB HC1]]] HP1'].
destruct HP2 as [[_ [_ [_ HC2]]] HP2'].
destruct (prod_exists O E E' HNC A A HA HA) as [A2 HA2].
destruct (prod_exists O E E' HNC B B HB HB) as [B2 HB2].
destruct (prod_exists O E E' HNC C1 C1 HC1 HC1) as [D1 HD1].
destruct (prod_exists O E E' HNC C2 C2 HC2 HC2) as [D2 HD2].
assert (HS1 : Sum O E E' A2 B2 D1)
  by (apply (PythOK O E E' A B C1); [split; [repeat split|]|..]; assumption).
assert (HS2 : Sum O E E' A2 B2 D2)
  by (apply (PythOK O E E' A B C2); [split; [repeat split|]|..]; assumption).
rewrite (sum_uniqueness O E E' A2 B2 D1 D2 HS1 HS2) in HD1.
destruct (eq_squares_eq_or_opp O E E' C1 C2 D2 HD1 HD2) as [|HOpp];
  [assumption|].
destruct HOr as [[HPs1 HPs2]|HC1O].
- exfalso; apply (pos_not_neg O E C2 HPs2), (opp_pos_neg O E E' C1); assumption.
- subst C1; symmetry; apply (opp0_uniqueness O E E' HNC), HOpp.
Qed.

End PythagoreanFun.