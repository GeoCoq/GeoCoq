Require Import GeoCoq.Main.Annexes.orthogonality.

Section Coplanar.

Context {Tn   : Tarski_neutral}.

Lemma coplanar_perm_1 : forall A B C D,
  Coplanar A B C D -> Coplanar A B D C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_2 : forall A B C D,
  Coplanar A B C D -> Coplanar A C B D.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_3 : forall A B C D,
  Coplanar A B C D -> Coplanar A C D B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_4 : forall A B C D,
  Coplanar A B C D -> Coplanar A D B C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_5 : forall A B C D,
  Coplanar A B C D -> Coplanar A D C B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_6 : forall A B C D,
  Coplanar A B C D -> Coplanar B A C D.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_7 : forall A B C D,
  Coplanar A B C D -> Coplanar B A D C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_8 : forall A B C D,
  Coplanar A B C D -> Coplanar B C A D.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_9 : forall A B C D,
  Coplanar A B C D -> Coplanar B C D A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_10 : forall A B C D,
  Coplanar A B C D -> Coplanar B D A C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_11 : forall A B C D,
  Coplanar A B C D -> Coplanar B D C A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_12 : forall A B C D,
  Coplanar A B C D -> Coplanar C A B D.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_13 : forall A B C D,
  Coplanar A B C D -> Coplanar C A D B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_14 : forall A B C D,
  Coplanar A B C D -> Coplanar C B A D.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_15 : forall A B C D,
  Coplanar A B C D -> Coplanar C B D A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_16 : forall A B C D,
  Coplanar A B C D -> Coplanar C D A B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_17 : forall A B C D,
  Coplanar A B C D -> Coplanar C D B A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_18 : forall A B C D,
  Coplanar A B C D -> Coplanar D A B C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_19 : forall A B C D,
  Coplanar A B C D -> Coplanar D A C B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_20 : forall A B C D,
  Coplanar A B C D -> Coplanar D B A C.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_21 : forall A B C D,
  Coplanar A B C D -> Coplanar D B C A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_22 : forall A B C D,
  Coplanar A B C D -> Coplanar D C A B.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma coplanar_perm_23 : forall A B C D,
  Coplanar A B C D -> Coplanar D C B A.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]];
exists X; Col5.
Qed.

Lemma ncoplanar_perm_1 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar A B D C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_1, HCop.
Qed.

Lemma ncoplanar_perm_2 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar A C B D.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_2, HCop.
Qed.

Lemma ncoplanar_perm_3 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar A C D B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_4, HCop.
Qed.

Lemma ncoplanar_perm_4 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar A D B C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_3, HCop.
Qed.

Lemma ncoplanar_perm_5 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar A D C B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_5, HCop.
Qed.

Lemma ncoplanar_perm_6 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B A C D.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_6, HCop.
Qed.

Lemma ncoplanar_perm_7 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B A D C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_7, HCop.
Qed.

Lemma ncoplanar_perm_8 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B C A D.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_12, HCop.
Qed.

Lemma ncoplanar_perm_9 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B C D A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_18, HCop.
Qed.

Lemma ncoplanar_perm_10 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B D A C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_13, HCop.
Qed.

Lemma ncoplanar_perm_11 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar B D C A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_19, HCop.
Qed.

Lemma ncoplanar_perm_12 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C A B D.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_8, HCop.
Qed.

Lemma ncoplanar_perm_13 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C A D B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_10, HCop.
Qed.

Lemma ncoplanar_perm_14 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C B A D.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_14, HCop.
Qed.

Lemma ncoplanar_perm_15 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C B D A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_20, HCop.
Qed.

Lemma ncoplanar_perm_16 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C D A B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_16, HCop.
Qed.

Lemma ncoplanar_perm_17 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar C D B A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_22, HCop.
Qed.

Lemma ncoplanar_perm_18 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D A B C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_9, HCop.
Qed.

Lemma ncoplanar_perm_19 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D A C B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_11, HCop.
Qed.

Lemma ncoplanar_perm_20 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D B A C.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_15, HCop.
Qed.

Lemma ncoplanar_perm_21 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D B C A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_21, HCop.
Qed.

Lemma ncoplanar_perm_22 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D C A B.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_17, HCop.
Qed.

Lemma ncoplanar_perm_23 : forall A B C D,
  ~ Coplanar A B C D -> ~ Coplanar D C B A.
Proof.
intros A B C D HNCop HCop; apply HNCop.
apply coplanar_perm_23, HCop.
Qed.

Lemma coplanar_trivial : forall A B C, Coplanar A A B C.
Proof.
intros A B C; exists B; Col5.
Qed.

Lemma col__coplanar : forall A B C D, collinear A B C -> Coplanar A B C D.
Proof.
intros A B C D HCol; exists C; Col5.
Qed.

Lemma ncop__ncol : forall A B C D, ~ Coplanar A B C D -> ~ collinear A B C.
Proof.
intros A B C D HNCop HCol; apply HNCop, col__coplanar, HCol.
Qed.

Lemma ncop__ncols : forall A B C D,
  ~ Coplanar A B C D ->
  ~ collinear A B C /\ ~ collinear A B D /\
  ~ collinear A C D /\ ~ collinear B C D.
Proof.
intros A B C D HNCop; repeat split.
- apply ncop__ncol with D, HNCop.
- apply ncop__ncol with C, ncoplanar_perm_1, HNCop.
- apply ncop__ncol with B, ncoplanar_perm_3, HNCop.
- apply ncop__ncol with A, ncoplanar_perm_9, HNCop.
Qed.

Lemma bet__coplanar : forall A B C D,
  betweenNonStrict A B C -> Coplanar A B C D.
Proof.
intros A B C D HBet; apply col__coplanar; Col.
Qed.

Lemma out__coplanar : forall A B C D, onRay A B C -> Coplanar A B C D.
Proof.
intros A B C D HOut; apply col__coplanar; Col.
Qed.

Lemma midpoint__coplanar : forall A B C D, midpoint A B C -> Coplanar A B C D.
Proof.
intros A B C D [HBet _]; apply col__coplanar; Col.
Qed.

Lemma perp__coplanar : forall A B C D,
  perpendicular A B C D -> Coplanar A B C D.
Proof.
intros A B C D [P [_ [_ [HCol1 [HCol2 _]]]]].
exists P; left; split; Col.
Qed.

Lemma ts__coplanar : forall A B C D,
  oppositeSides A B C D -> Coplanar A B C D.
Proof.
intros A B C D [_ [_ [X [HCol HBet]]]].
exists X; left; split; Col.
Qed.

Lemma reflectl__coplanar : forall A B C D,
  reflectionStrict A B C D -> Coplanar A B C D.
Proof.
intros A B C D [[X [[HBet _] HCol]] _].
exists X; left; split; Col.
Qed.

Lemma reflect__coplanar : forall A B C D,
  reflection A B C D -> Coplanar A B C D.
Proof.
intros A B C D [[_ HR]|[HEq _]]; [apply reflectl__coplanar, HR|].
subst; apply coplanar_perm_16, coplanar_trivial.
Qed.

Lemma inangle__coplanar : forall A B C D,
  insideAngle A B C D -> Coplanar A B C D.
Proof.
intros A B C D [_ [_ [_ [X [HBet HDij]]]]].
exists X; right; left; split; [|Col].
destruct HDij as [|HOut]; [subst|]; Col.
Qed.

Lemma pars__coplanar : forall A B C D,
  parallelNonReflexive A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HCop _]; exact HCop.
Qed.

Lemma par__coplanar : forall A B C D,
  parallel A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HPars|[_ [_ [HCol1 HCol2]]]];
[apply pars__coplanar, HPars|exists A; left; split; Col].
Qed.

Lemma plg__coplanar : forall A B C D,
  parallelogram A B C D -> Coplanar A B C D.
Proof.
intros A B C D [_ [M [[HBet1 _] [HBet2 _]]]].
exists M; right; left; split; Col.
Qed.

Lemma plgs__coplanar : forall A B C D,
  parallelogramNdg A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HPlg _]; apply plg__coplanar, HPlg.
Qed.

Lemma plgf__coplanar : forall A B C D,
  parallelogramFlat A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HPlg _]; apply plg__coplanar, HPlg.
Qed.

Lemma rhombus__coplanar : forall A B C D,
  rhombus A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HPlg _]; apply plg__coplanar, HPlg.
Qed.

Lemma rectangle__coplanar : forall A B C D,
  rectangle A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HPlg _]; apply plg__coplanar, HPlg.
Qed.

Lemma square__coplanar : forall A B C D,
  square A B C D -> Coplanar A B C D.
Proof.
intros A B C D [HRect _]; apply rectangle__coplanar, HRect.
Qed.

Lemma lambert__coplanar : forall A B C D,
  lambert A B C D -> Coplanar A B C D.
Proof.
intros A B C D [_ [_ [_ [_ [_ [_ [_ HCop]]]]]]]; exact HCop.
Qed.

End Coplanar.

#[global]
Hint Resolve
  coplanar_perm_1 coplanar_perm_2 coplanar_perm_3 coplanar_perm_4
  coplanar_perm_5 coplanar_perm_6 coplanar_perm_7 coplanar_perm_8
  coplanar_perm_9 coplanar_perm_10 coplanar_perm_11 coplanar_perm_12
  coplanar_perm_13 coplanar_perm_14 coplanar_perm_15 coplanar_perm_16
  coplanar_perm_17 coplanar_perm_18 coplanar_perm_19 coplanar_perm_20
  coplanar_perm_21 coplanar_perm_22 coplanar_perm_23 ncoplanar_perm_1
  ncoplanar_perm_2 ncoplanar_perm_3 ncoplanar_perm_4 ncoplanar_perm_5
  ncoplanar_perm_6 ncoplanar_perm_7 ncoplanar_perm_8 ncoplanar_perm_9
  ncoplanar_perm_10 ncoplanar_perm_11 ncoplanar_perm_12 ncoplanar_perm_13
  ncoplanar_perm_14 ncoplanar_perm_15 ncoplanar_perm_16 ncoplanar_perm_17
  ncoplanar_perm_18 ncoplanar_perm_19 ncoplanar_perm_20 ncoplanar_perm_21
  ncoplanar_perm_22 ncoplanar_perm_23
  : cop_perm.

#[global]
Hint Resolve
  coplanar_trivial col__coplanar bet__coplanar out__coplanar midpoint__coplanar
  perp__coplanar ts__coplanar reflectl__coplanar reflect__coplanar
  inangle__coplanar pars__coplanar par__coplanar plg__coplanar plgs__coplanar
  plgf__coplanar rhombus__coplanar rectangle__coplanar square__coplanar
  lambert__coplanar
  : cop.

Ltac not_exist_hyp_perm_cop_aux A B C D :=
  not_exist_hyp (Coplanar A B C D); not_exist_hyp (Coplanar A B D C);
  not_exist_hyp (Coplanar A C B D); not_exist_hyp (Coplanar A C D B);
  not_exist_hyp (Coplanar A D B C); not_exist_hyp (Coplanar A D C B).

Ltac not_exist_hyp_perm_cop A B C D :=
  not_exist_hyp_perm_cop_aux A B C D; not_exist_hyp_perm_cop_aux B A C D;
  not_exist_hyp_perm_cop_aux C A B D; not_exist_hyp_perm_cop_aux D A B C.

Ltac assert_cops :=
  repeat match goal with
  | H : perpendicular ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply perp__coplanar, H)
  | H : oppositeSides ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply ts__coplanar, H)
  | H : reflectionStrict ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply reflectl__coplanar, H)
  | H : reflection ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply reflect__coplanar, H)
  | H : insideAngle ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply inangle__coplanar, H)
  | H : parallelNonReflexive ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply pars__coplanar, H)
  | H : parallel ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply par__coplanar, H)
  | H : parallelogram ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply plg__coplanar, H)
  | H : parallelogramNdg ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply plgs__coplanar, H)
  | H : parallelogramFlat ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply plgf__coplanar, H)
  | H : rhombus ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply rhombus__coplanar, H)
  | H : rectangle ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply rectangle__coplanar, H)
  | H : square ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply square__coplanar, H)
  | H : lambert ?X1 ?X2 ?X3 ?X4 |- _ =>
      not_exist_hyp_perm_cop X1 X2 X3 X4;
      assert (Coplanar X1 X2 X3 X4) by (apply lambert__coplanar, H)
  end.

Ltac exist_hyp_perm_cop_aux A B C D := first
  [exist_hyp (Coplanar A B C D)|exist_hyp (Coplanar A B D C)
  |exist_hyp (Coplanar A C B D)|exist_hyp (Coplanar A C D B)
  |exist_hyp (Coplanar A D B C)|exist_hyp (Coplanar A D C B)].

Ltac exist_hyp_perm_cop A B C D := first
  [exist_hyp_perm_cop_aux A B C D|exist_hyp_perm_cop_aux B A C D
  |exist_hyp_perm_cop_aux C A B D|exist_hyp_perm_cop_aux D A B C].

Ltac exist_hyp_perm_ncop_aux A B C D := first
  [exist_hyp (~ Coplanar A B C D)|exist_hyp (~ Coplanar A B D C)
  |exist_hyp (~ Coplanar A C B D)|exist_hyp (~ Coplanar A C D B)
  |exist_hyp (~ Coplanar A D B C)|exist_hyp (~ Coplanar A D C B)].

Ltac exist_hyp_perm_ncop A B C D := first
  [exist_hyp_perm_ncop_aux A B C D|exist_hyp_perm_ncop_aux B A C D
  |exist_hyp_perm_ncop_aux C A B D|exist_hyp_perm_ncop_aux D A B C].

Ltac Cop := auto; try (intros; solve
  [apply col__coplanar; Col
  |apply coplanar_perm_1, col__coplanar; Col
  |apply coplanar_perm_4, col__coplanar; Col
  |apply coplanar_perm_18, col__coplanar; Col
  |assert_cops; auto 2 with cop_perm]).