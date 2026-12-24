Require Import GeoCoq.Algebraic.Counter_models.nD.independence.
Require Import GeoCoq.Algebraic.Counter_models.nD.independent_version.
Require Import GeoCoq.Algebraic.Counter_models.nD.bet_identity.
Require Import GeoCoq.Algebraic.Counter_models.nD.stability_properties.

Section pasch_ndc.

Context {Pred : predicates}
        {ITn  : independent_Tarski_neutral Pred}
        {ES   : Eq_stability Pred ITn}
        {Dim  : dimension}
        {ITnD : independent_Tarski_nD Pred ITn (incr (incr Dim))}.

Lemma neg_cases (Q P : Prop) : (Q -> ~ P) -> (~ Q -> ~ P) -> ~ P.
Proof. tauto. Qed.

Lemma bet_exchange3 : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A C D -> betweenNonStrict B C D.
Proof.
intros A B C D HBet1 HBet2.
apply bet_symmetry, bet_inner_transitivity with A; apply bet_symmetry; auto.
Qed.

Local Ltac bet_neq H := intro; subst; apply bet_identity_aux in H; auto.

(** Automation for betweenness and congruence in this setting. *)

Lemma bet_sym : forall A B C,
  betweenNonStrict A B C -> betweenNonStrict C B A.
Proof. exact bet_symmetry. Qed.

Lemma bet_inner_trans : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict B C D -> betweenNonStrict A B C.
Proof. exact bet_inner_transitivity. Qed.

Lemma cong_trans : forall A B C D E F,
  congruent A B C D -> congruent C D E F -> congruent A B E F.
Proof.
intros A B C D E F HCong1 HCong2.
apply (cong_inner_transitivity A B E F C D); [|apply g2_2]; assumption.
Qed.

#[local] Hint Resolve bet_sym bet_inner_trans bet_exchange3 bet_outer_trans
  : bet_nD.
#[local] Hint Resolve g2_1 g2_2 g2_3 g2_4 : cong_nD.
#[local] Hint Resolve cong_trans : cong_trans_nD.

Local Ltac BetN := solve [eauto with bet_nD].
Local Ltac CongN := solve [auto with cong_nD].
Local Ltac eCongN := solve [eauto with cong_nD cong_trans_nD].

Lemma addition_segments : forall A A' B B' C C',
  congruent A B A' B' -> congruent B C B' C'->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent A C A' C'.
Proof.
intros A A' B B' C C' HC1 HC2 HB1 HB2.
apply (point_equality_stability__cong_stability point_equality_stability).
apply (neg_cases (A = B)); intro;
[subst; apply g2_5 in HC1|apply g2_7_2 with B B'; auto].
assert (A' = B') by (apply HC1; auto); subst; auto.
Qed.

Lemma g2_24 : forall A A' B B' C C' D D',
  congruent A B A' B' -> congruent B C B' C' ->
  congruent A D A' D' -> congruent C D C' D' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent B D B' D'.
Proof.
intros A A' B B' C C' D D' ? ? ? ? HB1 HB2.
apply (point_equality_stability__cong_stability point_equality_stability).
assert (HC1 : congruent A C A' C') by (apply addition_segments with B B'; auto).
apply (neg_cases (A = C)); intro HAC.
  {
  subst; apply g2_2, cong_identity in HC1; subst.
  apply bet_identity_aux in HB1; apply bet_identity_aux in HB2.
  intro HF; apply HB1; intro; apply HB2; intro; subst; auto.
  }
destruct (segment_construction A C A C HAC) as [E [? HC2]].
destruct (segment_construction A' C' A C) as [E' [? ?]];
[intro; subst; apply cong_identity in HC1; auto|].
assert (congruent E D E' D').
  {
  apply five_segment with A A' C C'; auto.
  apply cong_inner_transitivity with A C; auto.
  }
assert (congruent B D B' D'); [|auto].
apply five_segment with E E' C C'; auto; [apply g2_3, g2_4..| | |]; auto;
[apply cong_inner_transitivity with A C|apply bet_inner_transitivity with A|
 apply bet_inner_transitivity with A'|intro; subst]; auto;
[apply bet_symmetry..|apply g2_2, cong_identity in HC2; subst]; auto.
Qed.

(** Two instances of SST 4.17 *)

Lemma l4_17_outer : forall X Y Z P Q,
  betweenNonStrict X Y Z -> X <> Y ->
  congruent X P X Q -> congruent Y P Y Q -> congruent Z P Z Q.
Proof.
intros X Y Z P Q HBet HXY HCong1 HCong2.
apply five_segment with X X Y Y; [apply g2_1|apply g2_1|assumption..].
Qed.

Lemma l4_17_inner : forall X Y Z P Q,
  betweenNonStrict X Z Y ->
  congruent X P X Q -> congruent Y P Y Q -> congruent Z P Z Q.
Proof.
intros X Y Z P Q HBet HCong1 HCong2.
apply g2_24 with X X Y Y; [apply g2_1|apply g2_1|assumption..].
Qed.

Lemma outer_connectivity_ext1 : forall A B X P Q,
  betweenNonStrict A B X -> A <> B -> B <> X -> P <> Q ->
  exists X', betweenNonStrict A X X' /\ congruent X X' P Q /\ A <> X' /\
             betweenNonStrict B X X' /\ B <> X' /\ X <> X'.
Proof.
intros A B X P Q HBet HAB HBX HPQ.
assert (HAX : A <> X) by bet_neq HBet.
destruct (segment_construction A X P Q HAX) as [X' [HBet' HCong]].
assert (HBet'' : betweenNonStrict B X X') by (apply bet_exchange3 with A; auto).
exists X'; repeat split; [assumption|assumption|bet_neq HBet'|assumption|
                          bet_neq HBet''|].
intro; subst; apply HPQ, (g2_5 _ _ _ _ HCong); auto.
Qed.

Lemma outer_connectivity_ext2 : forall A B Z Y P,
  betweenNonStrict A Z Y -> betweenNonStrict B Z Y ->
  A <> Y -> B <> Y -> Z <> Y -> P <> B ->
  exists X, betweenNonStrict A Y X /\ congruent Y X P B /\ A <> X /\
            betweenNonStrict B Y X /\ B <> X /\ Z <> X /\ Y <> X.
Proof.
intros A B Z Y P HBet1 HBet2 HAY HBY HZY HPB.
destruct (segment_construction A Y P B HAY) as [X [HBet3 HCong]].
assert (HBet4 : betweenNonStrict B Y X).
  {
  apply bet_outer_trans with Z; auto.
  apply bet_exchange3 with A; auto.
  }
exists X; repeat split; [assumption|assumption|bet_neq HBet3|assumption|
                         bet_neq HBet4| |].
- intro; subst; assert (HF : betweenNonStrict X Y X)
    by (apply bet_inner_transitivity with A; apply bet_symmetry; auto).
  apply bet_identity_aux in HF; auto.
- intro; subst; apply HPB, (g2_5 _ _ _ _ HCong); auto.
Qed.

Lemma bet_outer_connectivity : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A B D -> A <> B ->
  ~ (~ betweenNonStrict A C D /\ ~ betweenNonStrict A D C).
Proof.
intros A B C D HB1 HB2 HAB.
apply (neg_cases (B = C)); intro HBC; [subst; tauto|].
apply (neg_cases (B = D)); intro HBD; [subst; tauto|].
apply (neg_cases (C = D)); intro HCD;
[subst; intros [HF _]; apply HF, g2_6_1; bet_neq HB1|].
assert (HAC : A <> C) by bet_neq HB1.
assert (HAD : A <> D) by bet_neq HB2.
destruct (outer_connectivity_ext1 A B D C D)
  as [C' [HB3 [HC1 [HAC' [HB4 [HBC' HDC']]]]]]; [auto..|].
destruct (outer_connectivity_ext1 A B C C D)
  as [D' [HB5 [HC2 [HAD' [HB6 [HBD' HCD']]]]]]; [auto..|].
destruct (outer_connectivity_ext2 A B D C' C)
  as [B' [HB7 [HC3 [HAB' [HB8 [HBB' [HDB' HC'B']]]]]]]; [auto..|].
destruct (outer_connectivity_ext2 A B C D' D)
  as [B'' [HB9 [HC4 [HAB'' [HB10 [HBB'' [HCB' HD'B'']]]]]]]; [auto..|].
assert (HB11 : betweenNonStrict B'' D' C) by BetN.
assert (HB12 : betweenNonStrict B'' C B) by BetN.
assert (HC5 : congruent B C' B'' C)
  by (apply (addition_segments B B'' D D' C' C); [CongN|eCongN|BetN|BetN]).
assert (HC6 : congruent B B' B'' B)
  by (apply (addition_segments B B'' C' C B' B); [assumption|eCongN|BetN|BetN]).
assert (HB'B'' : B' = B'').
  {
  apply g2_8 with A B; [..|apply g2_4|]; auto;
  [apply bet_symmetry, bet_outer_trans with C'|
   apply bet_symmetry, bet_outer_trans with C]; auto;
  [|apply bet_outer_trans with D|]; auto; apply bet_symmetry; auto.
  }
subst B''; clear HC6.
assert (HC6 : congruent C' D' C D).
  {
  apply g2_3, g2_4, (five_segment B B' C C' D' D C' C); eCongN || BetN || auto.
  }
assert (HC : collinear Tpoint betweenNonStrict C D B' ->
              ~ (~ betweenNonStrict A C D /\ ~ betweenNonStrict A D C)).
  {
  intros HC [HB13 HB14]; apply HC; split; [|split]; intro HBet; clear HC.
  - apply HB13; BetN.
  - assert (HB15 : betweenNonStrict A C B') by BetN.
    assert (HB16 : betweenNonStrict A B' C) by BetN.
    assert (HF : betweenNonStrict C B' C) by BetN.
    apply bet_identity_aux in HF; auto.
  - apply HB14; apply bet_inner_trans with B'; [|BetN].
    apply bet_sym, bet_outer_trans with C'; BetN || auto.
  }
apply (neg_cases (collinear Tpoint betweenNonStrict C D B')); [auto|intro HNC].
destruct (inner_pasch C D B' D' C') as [E [HB13 HB14]];
[BetN|BetN|auto..|clear HC].
assert (HC7 : congruent E C E C') by (apply (l4_17_inner D' D); eCongN || BetN).
assert (HC8 : congruent E D E D') by (apply (l4_17_inner C' C); eCongN || BetN).
apply (neg_cases (C' = C)); intro HCC'; [subst; intuition|].
destruct (segment_construction C' C C D' HCC') as [P [HB15 HC9]].
destruct (segment_construction D' C C E) as [R [HB16 HC10]]; [auto|].
assert (HC11 : congruent P R E D).
  {
  apply cong_trans with E D'; [|CongN].
  apply g2_3, (five_segment D' P C C R E P D'); eCongN || BetN || auto.
  }
apply (neg_cases (D = D')); intro HDD'; [subst; intuition|].
destruct (segment_construction P R P R) as [Q [HB17 HC12]];
[intro; subst; apply g2_2, cong_identity in HC11; subst;
 apply g2_2, cong_identity in HC8; subst; auto|].
assert (HC13 : congruent P Q D D')
  by (apply (addition_segments P D R E Q D'); eCongN || BetN).
assert (HC14 : congruent C P C Q).
  {
  apply cong_trans with C D'; [assumption|].
  apply cong_trans with C D; [assumption|].
  apply g2_2, g2_3, g2_4, (five_segment P D' R E Q D C C);
  [eCongN..|assumption|assumption|].
  intro; subst; apply cong_identity in HC12; subst.
  apply g2_2, cong_identity in HC13; subst; auto.
  }
assert (HC15 : congruent D' P D' Q).
  {
  apply (l4_17_outer R C D'); [BetN|intro; subst| |auto].
  - apply g2_2, cong_identity in HC10; subst.
    apply g2_2, cong_identity in HC7; subst; auto.
  - eCongN.
  }
assert (HC16 : congruent B P B Q) by (apply (l4_17_outer D' C B); auto; BetN).
assert (HC17 : congruent B' P B' Q)
  by (apply (l4_17_outer C D' B'); auto; BetN).
assert (HC18 : congruent C' P C' Q) by (apply (l4_17_inner B B' C'); auto).
exfalso; apply HDD', (g2_5 _ _ _ _ HC13), cong_identity with P.
apply g2_2, (l4_17_outer C' C P); auto.
Qed.

Lemma stronger_inner_pasch : forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  A <> P -> P <> C -> B <> Q -> Q <> C ->
  ~ collinear _ betweenNonStrict A B C ->
  exists X, (P <> X /\ X <> B /\ betweenNonStrict P X B) /\
            (Q <> X /\ X <> A /\ betweenNonStrict Q X A).
Proof.
intros A B C P Q HB1 HB2 ? ? ? ? HNC.
destruct (inner_pasch A B C P Q) as [X []]; [auto..|]; [split; auto..|].
assert (HAC : A <> C).
  {
  intro; subst; apply HNC; intros [_ [HF _]]; apply HF, g2_6_1; intro; subst.
  apply bet_identity_aux in HB1; auto.
  }
assert (HBC : B <> C).
  {
  intro; subst; apply HNC; intros [HF _]; apply HF, g2_6_1; intro; subst.
  apply bet_identity_aux in HB1; auto.
  }
exists X; split; split; try split; auto; intro; subst;
[|apply HNC; intros [HF _]; apply HF;
  apply bet_symmetry, bet_outer_trans with Q; auto; apply bet_symmetry; auto|
 |apply HNC; intros [_ [_ HF]]; apply HF;
  apply bet_outer_trans with P; auto; apply bet_symmetry; auto].
- apply (bet_outer_connectivity A X C Q); [|apply bet_symmetry| |]; [auto..|].
  split; intro HB3.
  + apply HNC; intros [_ [HF _]]; apply HF, bet_outer_trans with Q; auto.
    apply bet_symmetry; auto.
  + apply (bet_outer_connectivity C Q A B); auto;
    [apply bet_symmetry; auto..|].
    split; intro; apply HNC; unfold collinear;
    [intros [_ [_ HF]]|intros [HF _]]; apply HF; auto; apply bet_symmetry; auto.
- apply (bet_outer_connectivity B X C P); [|apply bet_symmetry| |]; [auto..|].
  split; intro HB3.
  + apply HNC; intros [_ [HF _]]; apply HF, bet_symmetry.
    apply bet_outer_trans with P; auto; apply bet_symmetry; auto.
  + apply (bet_outer_connectivity C P A B); auto;
    [apply bet_symmetry; auto..|].
    split; intro; apply HNC; unfold collinear;
    [intros [_ [_ HF]]|intros [HF _]]; apply HF; auto; apply bet_symmetry; auto.
Qed.

End pasch_ndc.