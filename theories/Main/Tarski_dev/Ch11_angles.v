Require Export GeoCoq.Main.Tarski_dev.Ch10_line_reflexivity.

Section T11.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l11_3 : forall A B C D E F,
  congruentAngles A B C D E F ->
  exists A', exists C', exists D', exists F',
  onRay B A' A /\ onRay B C C' /\ onRay E D' D /\ onRay E F F' /\
  congruentTriangles A' B C' D' E F'.
Proof.
intros A B C D E F HCongA.
destruct HCongA as [H1 [H2 [H3 [H4 [A' [C' [D' [F' HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
exists A', C', D', F'.
assert_diffs.
repeat split; auto; apply cong_left_commutativity.
- apply l2_11 with A D; Cong; Between.
- apply l2_11 with C F; Cong; Between.
Qed.

Lemma l11_aux : forall B A A' A0 E D D' D0,
  onRay B A A' -> onRay E D D' -> congruent B A' E D' ->
  betweenNonStrict B A A0 -> betweenNonStrict E D D0 -> congruent A A0 E D ->
  congruent D D0 B A ->
  congruent B A0 E D0 /\ congruent A' A0 D' D0.
Proof.
intros B A A' A0 E D D' D0 HOutA HOutD HCong HBA0 HED0 HCA0 HCD0.
assert (HBA0ED0 : congruent B A0 E D0)
  by (apply cong_right_commutativity, l2_11 with A D; Cong; Between).
assert (HAB : A <> B) by (exact (out_diff1 B A A' HOutA)).
assert (HDE : D <> E) by (exact (out_diff1 E D D' HOutD)).
assert (HOutA'A : onRay B A' A).
  {
  destruct HOutA as [HAB' [HA'B [HBetAA'|HBetA'A]]].
  - apply l6_6; repeat split; [assumption|assumption|left; exact HBetAA'].
  - apply bet_out; [assumption|exact HBetA'A].
  }
assert (HOutAA0 : onRay B A A0) by (apply bet_out; [exact HAB|exact HBA0]).
assert (HOutA'A0 : onRay B A' A0) by (apply l6_7 with A; assumption).
assert (HOutD'D : onRay E D' D).
  {
  destruct HOutD as [HDE' [HD'E [HBetDD'|HBetD'D]]].
  - apply l6_6; repeat split; [assumption|assumption|left; exact HBetDD'].
  - apply bet_out; [assumption|exact HBetD'D].
  }
assert (HOutDD0 : onRay E D D0) by (apply bet_out; [exact HDE|exact HED0]).
assert (HOutD'D0 : onRay E D' D0) by (apply l6_7 with D; assumption).
split; [exact HBA0ED0|].
apply (out_cong_cong B A' A0 E D' D0); assumption.
Qed.

Lemma l11_3_bis : forall A B C D E F,
  (exists A', exists C', exists D', exists F',
  onRay B A' A /\ onRay B C' C /\ onRay E D' D /\ onRay E F' F /\
  congruentTriangles A' B C' D' E F') -> congruentAngles A B C D E F.
Proof.
intros A B C D E F HEx.
destruct HEx as [A' [C' [D' [F' [HOutA [HOutC [HOutD [HOutF HC3]]]]]]]].
destruct (segment_construction B A E D) as [A0 [HBetBA0 HCBA0]].
destruct (segment_construction B C E F) as [C0 [HBetBC0 HCBC0]].
destruct (segment_construction E D B A) as [D0 [HBetED0 HCED0]].
destruct (segment_construction E F B C) as [F0 [HBetEF0 HCEF0]].
repeat split; assert_diffs; auto.
exists A0, C0, D0, F0.
repeat split; try assumption.
unfold congruentTriangles in HC3; destruct HC3 as [HC3a [HC3b HC3c]].
assert (HCongAux1 : congruent B A0 E D0 /\ congruent A' A0 D' D0)
  by (apply l11_aux with A D; Out; Cong).
assert (HCongAux2 : congruent B C0 E F0 /\ congruent C' C0 F' F0)
  by (apply l11_aux with C F; Out).
destruct HCongAux1 as [HCong1 HCong2].
destruct HCongAux2 as [HCong3 HCong4].
assert (congruentTriangles B A' A0 E D' D0) by (repeat split; Cong).
assert (congruentTriangles B C' C0 E F' F0) by (repeat split; Cong).
assert (HCongC0 : congruent C0 A' F0 D')
  by (apply l4_16 with B C' E F'; unfold FSC; repeat split; Cong; ColR).
apply l4_16 with B A' E D'; unfold FSC; repeat split; Cong; ColR.
Qed.

Lemma l11_4_1 : forall A B C D E F,
  congruentAngles A B C D E F -> A<>B /\ C<>B /\ D<>E /\ F<>E /\
  (forall A' C' D' F', onRay B A' A /\ onRay B C' C /\ onRay E D' D /\
  onRay E F' F /\
  congruent B A' E D' /\ congruent B C' E F' -> congruent A' C' D' F').
Proof.
intros A B C D E F HCongA.
assert (HEx := HCongA); apply l11_3 in HEx.
destruct HEx as [A0 [C0 [D0 [F0 [HOut1 [HOut2 [HOut3 [HOut4 HC3]]]]]]]].
destruct HCongA as [H1 [H2 [H3 [H4 _]]]].
repeat split; try assumption.
intros A' C' D' F' [HOutA' [HOutC' [HOutD' [HOutF' [HCongA' HCongC']]]]].
unfold congruentTriangles in HC3; destruct HC3 as [HC3a [HC3b HC3c]].
assert (HOutA'0 : onRay B A' A0)
  by (eapply l6_7; [apply HOutA'|apply l6_6; assumption]).
assert (HOutD'0 : onRay E D' D0)
  by (eapply l6_7; [apply HOutD'|apply l6_6; assumption]).
assert (HCongA'0 : congruent A' A0 D' D0)
  by (apply (out_cong_cong B A' A0 E D' D0); Cong).
assert (HCongA'C0 : congruent A' C0 D' F0).
  {
  apply (l4_16 B A0 A' C0 E D0 D' F0).
  - repeat split; [Col|Cong|assumption|Cong|assumption..].
  - intro; subst A0; unfold onRay in HOut1; spliter; absurde.
  }
assert (HOutC'0 : onRay B C' C0)
  by (eapply l6_7; [apply HOutC'|assumption]).
assert (HOutF'0 : onRay E F' F0)
  by (eapply l6_7; [apply HOutF'|assumption]).
assert (HCongC'0 : congruent C' C0 F' F0)
  by (apply out_cong_cong with B E; auto).
apply cong_commutativity.
apply (l4_16 B C0 C' A' E F0 F' D'); repeat split; Col; Cong.
assert_diffs; auto.
Qed.

Lemma l11_4_2 : forall A B C D E F,
  A <> B /\ C <> B /\ D <> E /\ F <> E /\
  (forall A' C' D' F',
     onRay B A' A /\ onRay B C' C /\ onRay E D' D /\ onRay E F' F /\
     congruent B A' E D' /\ congruent B C' E F' -> congruent A' C' D' F') ->
  congruentAngles A B C D E F.
Proof.
intros A B C D E F [H1 [H2 [H3 [H4 HForall]]]].
apply l11_3_bis.
destruct (segment_construction B A E D) as [A' [HBetBA' HCA'D]].
destruct (segment_construction B C E F) as [C' [HBetBC' HCC'F]].
destruct (segment_construction E D B A) as [D' [HBetED' HCD'A]].
destruct (segment_construction E F B C) as [F' [HBetEF' HCF'C]].
exists A', C', D', F'.
assert (HCong1 : congruent A' B D' E)
  by (apply cong_right_commutativity, l2_11 with A D; Cong; Between).
assert (HCong2 : congruent B C' E F')
  by (apply cong_right_commutativity, l2_11 with C F; Cong; Between).
assert_diffs; repeat split; auto.
apply HForall; repeat split; Cong.
Qed.

Lemma conga_refl : forall A B C,
  A <> B -> C <> B -> congruentAngles A B C A B C.
Proof.
intros A B C HAB HCB.
apply l11_3_bis.
exists A, C, A, C.
repeat split; Between; Cong.
Qed.

Lemma conga_sym : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> congruentAngles A' B' C' A B C.
Proof.
intros A B C A' B' C' HCongA.
unfold congruentAngles in HCongA;
  destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [D0 [F0 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
repeat split; try assumption.
exists D0, F0, A0, C0; repeat split; Cong.
Qed.

Lemma l11_10 : forall A B C D E F A' C' D' F',
  congruentAngles A B C D E F -> onRay B A' A -> onRay B C' C -> onRay E D' D ->
  onRay E F' F ->
  congruentAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HCongA HOutA HOutC HOutD HOutF.
apply l11_4_1 in HCongA; destruct HCongA as [_ [_ [_ [_ HForall]]]].
apply l11_4_2; repeat split; [assert_diffs; auto..|].
intros A0 C0 D0 F0 [HOut1 [HOut2 [HOut3 [HOut4 [HCong1 HCong2]]]]].
apply HForall; repeat split; try solve [assert_diffs; auto];
[apply l6_7 with A'|apply l6_7 with C'|apply l6_7 with D'|apply l6_7 with F'];
Out.
Qed.

Lemma out2__conga : forall A B C A' C',
  onRay B A' A -> onRay B C' C -> congruentAngles A B C A' B C'.
Proof.
  intros A B C A' C' HAOut HCOut.
  assert_diffs.
  apply l11_10 with A C A C; Out.
  apply conga_refl;auto.
Qed.

Lemma cong3_diff : forall A B C A' B' C',
  A <> B -> congruentTriangles A B C A' B' C' -> A' <> B'.
Proof.
intros A B C A' B' C' HAB HCong3.
unfold congruentTriangles in HCong3; spliter; assert_diffs; auto.
Qed.

Lemma cong3_diff2 : forall A B C A' B' C',
  B <> C -> congruentTriangles A B C A' B' C' -> B' <> C'.
Proof. intros A B C A' B' C' HBC [? []]; assert_diffs; auto. Qed.

Lemma cong3_conga : forall A B C A' B' C',
  A <> B -> C <> B ->
  congruentTriangles A B C A' B' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HAB HCB HCong3.
assert (A' <> B') by (eauto using cong3_diff).
assert (B' <> C') by (eauto using cong3_diff2).
apply l11_3_bis; exists A, C, A', C'; intuition Out.
Qed.

Lemma cong3_conga2 : forall A B C A' B' C' A'' B'' C'',
  congruentTriangles A B C A' B' C' ->
  congruentAngles A B C A'' B'' C'' ->
  congruentAngles A' B' C' A'' B'' C''.
Proof.
intros A B C A' B' C' A'' B'' C'' HCong3 HCongA.
destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [A2 [C2 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
destruct HCong3 as [HC3a [HC3b HC3c]].
repeat split; [assert_diffs; auto..|].
destruct (segment_construction B' A' B'' A'') as [A1 [HBet1 HCon1]].
destruct (segment_construction B' C' B'' C'') as [C1 [HBet2 HCon2]].
exists A1, C1, A2, C2.
repeat split; try assumption; [eCong..|].
assert (HCongAA1 : congruent A A0 A' A1)
  by (apply cong_transitivity with B'' A''; Cong).
assert (HCongBA1 : congruent B A0 B' A1) by (apply l2_11 with A A'; Cong).
assert (HCongCC1 : congruent C C0 C' C1)
  by (apply cong_transitivity with B'' C''; Cong).
assert (HCongBC1 : congruent B C0 B' C1) by (eapply l2_11 with C C'; auto).
assert (HFSC1 : FSC B A A0 C B' A' A1 C') by (assert_cols; repeat split; Cong).
assert (HCongA0C : congruent A0 C A1 C') by (eauto using l4_16).
apply cong_commutativity.
assert (HCongC0A0 : congruent C0 A0 C1 A1)
  by (apply (l4_16 B C C0 A0 B' C' C1 A1); assert_cols; repeat split; Cong).
apply cong_transitivity with A0 C0; Cong.
Qed.

Lemma conga_diff1 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> A <> B.
Proof. intros A B C A' B' C' [H1 _]; exact H1. Qed.

Lemma conga_diff2 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> C <> B.
Proof. intros A B C A' B' C' H; destruct H as [_ [H1 _]]; exact H1. Qed.

Lemma conga_diff45 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> A' <> B'.
Proof.
intros A B C A' B' C' H.
apply (conga_diff1 A' B' C' A B C), conga_sym; assumption.
Qed.

Lemma conga_diff56 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> C' <> B'.
Proof.
intros A B C A' B' C' H.
apply (conga_diff2 A' B' C' A B C), conga_sym; assumption.
Qed.

Lemma conga_trans : forall A B C A' B' C' A'' B'' C'',
  congruentAngles A B C A' B' C' -> congruentAngles A' B' C' A'' B'' C'' ->
  congruentAngles A B C A'' B'' C''.
Proof.
intros A B C A' B' C' A'' B'' C'' HCongA HCongA'.
assert (HCopy := HCongA).
destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [A1 [C1 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
assert (HDiff : A'' <> B'' /\ C'' <> B'')
  by (destruct HCongA' as [HAB' [HCB' [HAB'' [HCB'' _]]]]; split; assumption).
destruct HDiff as [HA''B'' HC''B''].
assert (HCon1 : congruentAngles A1 B' C1 A'' B'' C'')
  by (apply l11_10 with A' C' A'' C''; repeat Out).
assert (HCon0 : congruentAngles A0 B C0 A' B' C')
  by (apply l11_10 with A C A' C'; [exact HCopy|Out|Out|Out|Out]).
assert (HCongBA1 : congruent B A0 B' A1)
  by (apply cong_right_commutativity, l2_11 with A A'; Between; Cong).
assert (HCongBC1 : congruent B C0 B' C1)
  by (apply cong_right_commutativity, l2_11 with C C'; Between; Cong).
assert (HCongA0C0 : congruent A0 C0 A1 C1).
  {
  apply l11_4_1 in HCon0; destruct HCon0 as [_ [_ [_ [_ HForall]]]].
  assert_diffs; apply HForall; repeat split; Between.
  }
assert (HCong3 : congruentTriangles A0 B C0 A1 B' C1) by (repeat split; Cong).
apply cong_3_sym in HCong3.
assert (HCon : congruentAngles A0 B C0 A'' B'' C'')
  by (eauto using cong3_conga2).
apply l11_10 with A0 C0 A'' C''; repeat Out.
Qed.

Lemma conga_pseudo_refl : forall A B C,
  A <> B -> C <> B -> congruentAngles A B C C B A.
Proof.
intros A B C HAB HCB.
unfold congruentAngles.
repeat split; try assumption.
destruct (segment_construction B A B C) as [A' [HB1 HC1]].
destruct (segment_construction B C B A) as [C' [HB2 HC2]].
destruct (segment_construction B A B C) as [A'' [HB3 HC3]].
destruct (segment_construction B C B A) as [C'' [HB4 HC4]].
exists A', C', C'', A''.
repeat split; try assumption.
assert (HA' : A' = A'') by (pose (construction_uniqueness B A); eauto).
assert (HC' : C' = C'') by (pose (construction_uniqueness B C); eauto).
treat_equalities; Cong.
Qed.

Lemma conga_trivial_1 : forall A B C D,
  A <> B -> C <> D -> congruentAngles A B A C D C.
Proof.
intros A B C D HAB HCD.
unfold congruentAngles.
repeat split; try assumption.
destruct (segment_construction B A D C) as [A' [HB1 HC1]].
destruct (segment_construction D C B A) as [C' [HB2 HC2]].
exists A', A', C', C'.
repeat split; Cong.
Qed.

Lemma l11_13 : forall A B C D E F A' D',
  congruentAngles A B C D E F -> betweenNonStrict A B A' -> A'<> B ->
  betweenNonStrict D E D' -> D'<> E ->
  congruentAngles A' B C D' E F.
Proof.
intros A B C D E F A' D' HCongA HBet1 HA'B HBet2 HD'E.
destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [A1 [C1 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
destruct (segment_construction B A' E D') as [A2 [HB5 HC55]].
destruct (segment_construction E D' B A') as [D2 [HB6 HC6]].
repeat split; try assumption.
exists A2, C0, D2, C1; repeat split; try assumption.
apply (five_segment_with_def A0 B A2 C0 A1 E D2 C1); [|assert_diffs; auto].
repeat split ; [eBetween..| | |Cong|].
- apply cong_left_commutativity , (l2_11 B A A0 A1 D E); [Between..|Cong|Cong].
- apply cong_right_commutativity, (l2_11 B A' A2 D2 D'); [Between..|Cong|Cong].
- apply cong_right_commutativity, (l2_11 B C C0 C1 F); [Between..|Cong|Cong].
Qed.

Lemma conga_right_comm : forall A B C D E F,
  congruentAngles A B C D E F -> congruentAngles A B C F E D.
Proof.
intros A B C D E F HCongA.
assert (HCopy := HCongA).
destruct HCopy as [_ [_ [HDE [HFE _]]]].
apply conga_trans with D E F; [assumption|].
apply conga_pseudo_refl; assumption.
Qed.

Lemma conga_left_comm : forall A B C D E F,
  congruentAngles A B C D E F -> congruentAngles C B A D E F.
Proof.
intros A B C D E F HCongA.
apply conga_sym, conga_right_comm, conga_sym; assumption.
Qed.

Lemma conga_comm : forall A B C D E F,
  congruentAngles A B C D E F -> congruentAngles C B A F E D.
Proof.
intros A B C D E F HCongA.
apply conga_left_comm, conga_right_comm; assumption.
Qed.

Lemma conga_line : forall A B C A' B' C',
  A <> B -> B <> C -> A' <> B' -> B' <> C' -> betweenNonStrict A B C ->
  betweenNonStrict A' B' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HAB HBC HA'B' HB'C' HBet1 HBet2.
assert (HCongTriv : congruentAngles A B A A' B' A')
  by (apply conga_trivial_1; assumption).
assert (HCongExt : congruentAngles C B A C' B' A').
  {
  apply (l11_13 A B A A' B' A' C C'); [easy|easy| |easy|]; assert_diffs; auto.
  }
apply conga_comm; exact HCongExt.
Qed.

Lemma l11_14 : forall A B C A' C',
  betweenNonStrict A B A' -> A <> B -> A' <> B -> betweenNonStrict C B C' ->
  B <> C -> B <> C' ->
  congruentAngles A B C A' B C'.
Proof.
intros A B C A' C' HB1 HAB HA'B HB2 HBC HBC'.
assert_diffs.
assert (HCon : congruentAngles A' B C C' B A)
  by (apply l11_13 with A C; Between; apply conga_pseudo_refl; auto).
apply l11_13 with A' A; Between.
apply conga_right_comm; assumption.
Qed.

Lemma l11_16 : forall A B C A' B' C',
  rightAngle A B C    -> A <> B  -> C <> B ->
  rightAngle A' B' C' -> A'<> B' -> C'<> B'->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HPer HAB HCB HPer' HA'B' HC'B'.
destruct (segment_construction B C B' C') as [C0 [HBetBC0 HC0]].
destruct (segment_construction B' C' B C) as [C1 [HBetBC1 HC1]].
destruct (segment_construction B A B' A') as [A0 [HBetBA0 HA0]].
destruct (segment_construction B' A' B A) as [A1 [HBetBA1 HA1]].
repeat split; try assumption.
exists A0, C0, A1, C1.
repeat split; try assumption.
assert (HPer0 : rightAngle A0 B C0).
  {
  apply (per_col _ _ C); [intro; subst; absurde| |left; assumption].
  apply l8_2, (per_col _ _ A);
  [intro; subst; absurde|apply l8_2; assumption|left; assumption].
  }
assert (HPer1 : rightAngle A1 B' C1).
  {
  apply (per_col _ _ C'); [intro; subst; absurde| |left; assumption].
  apply l8_2, (per_col _ _ A');
  [intro; subst; absurde|apply l8_2; assumption|unfold collinear; left;
   assumption].
  }
apply (l10_12 A0 B C0 A1 B' C1); [exact HPer0|exact HPer1| |].
- apply cong_right_commutativity, l2_11 with A A'; Between; Cong.
- apply cong_right_commutativity, l2_11 with C C'; Between; Cong.
Qed.

Lemma l11_17 : forall A B C A' B' C',
  rightAngle A B C -> congruentAngles A B C A' B' C' -> rightAngle A' B' C'.
Proof.
intros A B C A' B' C' HPer HCongA.
destruct (l11_3 A B C A' B' C' HCongA)
as [A0 [C0 [A1 [C1 [HA0 [HC0 [HA1 [HC1 HCong3]]]]]]]].
assert (HPer0 : rightAngle A0 B C0).
  {
  apply (per_col _ _ C); [assert_diffs; easy| |apply out_col, HC0].
  apply l8_2, (per_col _ _ A); [assert_diffs; easy|apply l8_2, HPer|].
  apply out_col, l6_6, HA0.
  }
apply (l8_10 A0 B C0 A1 B' C1) in HPer0; [|exact HCong3].
apply (per_col _ _ C1); [assert_diffs; easy| |apply out_col, l6_6, HC1].
apply l8_2, (per_col _ _ A1); [assert_diffs; easy|apply l8_2, HPer0|].
apply out_col, HA1.
Qed.

Lemma l11_18_1 : forall A B C D,
  betweenNonStrict C B D -> B <> C -> B <> D -> A <> B -> rightAngle A B C ->
  congruentAngles A B C A B D.
Proof.
intros A B C D HBet HBC HBD HAB HPer.
apply l11_16; auto.
eapply per_col; [exact HBC|exact HPer|right; right; Between].
Qed.

Lemma l11_18_2 : forall A B C D,
  betweenNonStrict C B D -> congruentAngles A B C A B D -> rightAngle A B C.
Proof.
intros A B C D HBet HCongA.
destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [A1 [D0 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
cut (A1 = A0); [intro; subst|apply (construction_uniqueness B A B A); finish].
assert (HBetMid : betweenNonStrict C0 B D0).
  {
  apply (outer_transitivity_between2 C0 C B D0); [Between| |assumption].
  apply (outer_transitivity_between C B D D0);
  [assumption|assumption|intro H; subst; absurde].
  }
assert (HCongMid : congruent C0 B B D0)
  by (apply l2_11 with C D; [Between|assumption|Cong|Cong]).
assert (HPer0 : rightAngle A0 B C0) by (exists D0; repeat split; assumption).
apply (per_col A B C0 C); [apply (bet_neq21__neq B C C0); assumption| |Col].
eapply l8_3; [exact HPer0| |Col].
apply not_eq_sym; apply (bet_neq21__neq B A A0); assumption.
Qed.

Lemma cong3_preserves_out : forall A B C A' B' C',
  onRay A B C -> congruentTriangles A B C A' B' C' -> onRay A' B' C'.
Proof.
intros A B C A' B' C' HOut HCong3.
unfold onRay in HOut; unfold congruentTriangles in HCong3.
destruct HCong3 as [HC1 [HC2 HC3]].
destruct HOut as [HBA [HCA HDisj]].
split; [intro; treat_equalities; absurde|].
split; [intro; treat_equalities; absurde|].
destruct HDisj as [HBet|HBet].
- left; apply (l4_6 A B C); [exact HBet|repeat split; assumption].
- right; apply (l4_6 A C B); [exact HBet|repeat split; Cong].
Qed.

Lemma l11_21_a : forall A B C A' B' C',
  onRay B A C -> congruentAngles A B C A' B' C' -> onRay B' A' C'.
Proof.
intros A B C A' B' C' HOut HCongA.
destruct (l11_3 A B C A' B' C' HCongA)
as [A0 [C0 [A1 [C1 [HA0 [HC0 [HA1 [HC1 HCong3]]]]]]]].
assert (HOut0 : onRay B A0 C0)
  by (apply l6_7 with A; [|apply l6_7 with C]; easy).
apply (cong3_preserves_out B A0 C0 B' A1 C1) in HOut0;
[|destruct HCong3 as [HC1' [HC2' HC3']]; repeat split; Cong].
apply l6_7 with A1; [apply l6_6, HA1|].
apply l6_7 with C1; [easy|apply l6_6, HC1].
Qed.

Lemma l11_21_b : forall A B C A' B' C',
  onRay B A C -> onRay B' A' C' -> congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HOut HOut'.
assert_diffs.
assert (HA'B' : A' <> B') by (apply (out_diff1 B' A' C'), HOut').
apply (conga_trans A B C A B A);
[apply out2__conga; [apply out_trivial; auto|assumption]|].
apply (conga_trans A B A A' B' A'); [apply conga_trivial_1; assumption|].
apply conga_sym, out2__conga; [apply out_trivial; auto|assumption].
Qed.

Lemma conga_cop__or_out_ts : forall A B C C',
  Coplanar A B C C' -> congruentAngles A B C A B C' ->
  onRay B C C' \/ oppositeSides A B C C'.
Proof.
intros A B C C' HCop HConga.
destruct HConga as [HAB [HCB [_ [HC'B [A0 [C0 [A1 [C1 HC]]]]]]]].
destruct HC as [HBA0 [HA0 [HBC0 [HC0 [HBA1 [HA1 [HBC1 [HC1 HCong]]]]]]]].
assert (A0 = A1) by (apply (construction_uniqueness B A B A); auto); subst A1.
elim (eq_dec_points C0 C1); intro HC01;
[subst C1; left; repeat split; auto; apply l5_3 with C0; auto|right].
assert (HCong' : congruent B C0 B C1)
  by (apply cong_right_commutativity, l2_11 with C C'; Between; Cong).
destruct (midpoint_existence C0 C1) as [M HM].
assert (HPer1 : rightAngle A0 M C0) by (exists C1; split; Cong).
assert (HPer2 : rightAngle B M C0) by (exists C1; split; Cong).
assert (HColM : collinear A B M).
  {
  assert (collinear A0 B M); [|ColR].
  apply cop_per2__col with C0; [|assert_diffs; auto|auto..].
  assert (collinear B A A0 /\ collinear B C C0 /\ collinear B C' C1 /\
          collinear C0 C1 M)
    by (apply midpoint_col in HM; repeat split; Col); spliter.
  assert (Coplanar A C B C1)
    by (apply col_cop__cop with C'; [Cop|apply not_eq_sym; auto|Col]).
  assert (Coplanar A C1 B C0)
    by (apply col_cop__cop with C; [Cop|apply not_eq_sym; auto|Col]).
  assert (Coplanar C1 C0 B A0)
    by (apply col_cop__cop with A; [Cop|apply not_eq_sym; auto|Col]).
  assert (Coplanar B A0 C0 M); [|Cop].
  apply col_cop__cop with C1; [Cop|auto|Col].
  }
assert (HRefl : reflection C1 C0 A B).
  {
  left; split; auto; split; [exists M; split; auto|left].
  elim (eq_dec_points B M); intro HBM; [subst M|].
  - assert (HP : perpendicular A0 B B C0)
    by (assert_diffs; apply per_perp; auto).
    apply perp_col4 with A0 B B C0; Col.
  - assert (HP : perpendicular B M M C0)
    by (assert_diffs; apply per_perp; auto).
    apply perp_col4 with B M M C0; Col.
  }
apply l9_2, l9_5 with C1 B; Col; [|apply l6_6, bet_out; auto].
apply l9_2, l9_5 with C0 B; Col; [|apply l6_6, bet_out; auto].
apply l9_2, l10_14; auto.
Qed.

Lemma conga_os__out : forall A B C C',
  congruentAngles A B C A B C' -> sameSide A B C C' -> onRay B C C'.
Proof.
intros A B C C' HCongA HOS.
assert (HDisj : onRay B C C' \/ oppositeSides A B C C')
  by (apply conga_cop__or_out_ts; [Cop|exact HCongA]).
destruct HDisj as [HOut|HTS]; [exact HOut|].
exfalso; apply (l9_9 A B C C'); [exact HTS|exact HOS].
Qed.

Lemma cong2_conga_cong : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> congruent A B A' B' ->
  congruent B C B' C' ->
  congruent A C A' C'.
Proof.
intros A B C A' B' C' HCongA HAB HBC.
apply l11_4_1 in HCongA.
destruct HCongA as [HAB0 [HCB [HA'B' [HC'B' HForall]]]].
apply HForall; repeat split; Cong; apply out_trivial; auto.
Qed.

Lemma angle_construction_1 : forall A B C A' B' P,
  ~ collinear A B C -> ~ collinear A' B' P ->
  exists C', congruentAngles A B C A' B' C' /\ sameSide A' B' C' P.
Proof.
intros A B C A' B' P HNC HNC'.
destruct (segment_construction_3 B' A' B A) as [A0 [HOut HCong]];
[intro; subst; Col|intro; subst; Col|].
assert (HCol := out_col B' A' A0 HOut).
destruct (l10_16 A B C A0 B' P) as [C' [HCong3 HOS]];
[Col|intro; apply HNC'; ColR|Cong|].
assert (HB'C' : B' <> C')
  by (destruct HCong3 as [_ [_ ?]]; assert_diffs; auto).
exists C'; split.
- assert_diffs; apply l11_10 with A C A0 C'; [apply cong3_conga|..]; auto; Out.
- assert_diffs; apply invert_one_side, col_one_side with A0; Col; Side.
Qed.

Lemma angle_construction_2 : forall A B C A' B' P,
  A <> B -> A <> C -> B <> C -> A' <> B' -> ~ collinear A' B' P ->
  exists C', congruentAngles A B C A' B' C' /\ (sameSide A' B' C' P \/
  collinear A' B' C').
Proof.
intros A B C A' B' P HAB HAC HBC HA'B' HNCol'.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (out_dec B A C) as [HOut|HNOut].
  + exists A'; split; [apply l11_21_b; Out|right; Col].
  + destruct (segment_construction A' B' A' B') as [C' [HBet HCong]].
    exists C'; split; [assert_diffs|right; Col].
    apply conga_line; [..|apply not_out_bet|]; Between.
- destruct (angle_construction_1 A B C A' B' P) as [C' [HCongA HOS]]; auto.
  exists C'; auto.
Qed.

Lemma l11_15 : forall A B C D E P,
  ~ collinear A B C -> ~ collinear D E P ->
  exists F, congruentAngles A B C D E F /\ sameSide E D F P /\
            (forall F1 F2,
               ((congruentAngles A B C D E F1 /\ sameSide E D F1 P) /\
                (congruentAngles A B C D E F2 /\ sameSide E D F2 P)) ->
                onRay E F1 F2).
Proof.
intros A B C D E P HNC HNC'.
destruct (angle_construction_1 A B C D E P HNC HNC') as [F [HCongA HOS]].
exists F; split; [exact HCongA|].
split; [apply invert_one_side; exact HOS|].
intros F1 F2 [[HCongA1 HOS1] [HCongA2 HOS2]].
apply (conga_os__out D).
- apply conga_trans with A B C; [apply conga_sym|]; assumption.
- apply invert_one_side,one_side_transitivity with P; Side.
Qed.

Lemma l11_19 : forall A B P1 P2,
  rightAngle A B P1 -> rightAngle A B P2 -> sameSide A B P1 P2 ->
  onRay B P1 P2.
Proof.
intros A B P1 P2 HPer1 HPer2 HOS.
destruct (col_dec A B P1) as [HCol1|HNCol1].
- destruct (l8_9 A B P1 HPer1 HCol1) as [HEq|HEq]; exfalso; treat_equalities;
  destruct HOS as [R [HTS _]]; destruct HTS as [HNC _]; apply HNC; Col.
- destruct (col_dec A B P2) as [HCol2|HNCol2].
  + destruct (l8_9 A B P2 HPer2 HCol2) as [HEq|HEq]; exfalso; treat_equalities;
    destruct HOS as [R [[HNC1 _] [HNC2 _]]]; [apply HNC1|apply HNC2]; Col.
  + destruct (l11_15 A B P1 A B P2 HNCol1 HNCol2) as [F [HCongA [HOSF HUniq]]].
    apply (HUniq P1 P2); split; split; [..|apply one_side_reflexivity; Col];
    assert_diffs; [apply conga_refl; auto|Side|apply l11_16; Perp].
Qed.

Lemma l11_22_bet :
 forall A B C P A' B' C' P',
  betweenNonStrict A B C ->
  oppositeSides P' B' A' C' ->
  congruentAngles A B P A' B' P' /\ congruentAngles P B C  P' B' C' ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C P A' B' C' P' HBet HTS [HCong1 HCong2].
assert (HCB : C <> B) by (exact (conga_diff2 P B C P' B' C' HCong2)).
destruct (segment_construction A' B' B C) as [C'' [HBetA' HCC'']].
assert (HC''neB' : C'' <> B') by (assert_diffs; auto).
assert (HCong3 : congruentAngles C B P C'' B' P')
  by (apply (l11_13 A B P A' B' P' C C''); assumption).
assert (HCong4 : congruentAngles C'' B' P' C' B' P')
  by (apply conga_trans with C B P; [apply conga_sym|apply conga_comm]; easy).
assert (HDisj : onRay B' C' C'' \/ oppositeSides P' B' C' C'').
  {
  destruct (ts_distincts P' B' A' C' HTS) as [_ [_ [_ [HB'A' _]]]].
  apply conga_cop__or_out_ts; [|apply conga_comm; apply conga_sym; easy].
  apply coplanar_perm_2, col_cop__cop with A'; Col; Cop; auto.
  }
destruct HDisj as [HOut|HTS'].
- destruct HOut as [HC'B' [HC''B' [HBet1|HBet1]]].
  + apply between_inner_transitivity with C''; [exact HBetA'|exact HBet1].
  + apply outer_transitivity_between with C''; [easy..|].
    intro; treat_equalities; easy.
- destruct (col_dec C' B' P') as [|HNC]; [exfalso; apply (proj1 HTS'); Col|].
  assert (HTS2 : oppositeSides B' P' A' C'').
    {
    split; [intro; apply (proj1 HTS); Col|].
    split; [intro; apply (proj1 (proj2 HTS')); Col|].
    exists B'; split; [apply col_trivial_1|exact HBetA'].
    }
  assert (HOS : sameSide B' P' C' C'')
    by (apply (l9_8_1 B' P' C' C'' A'); Side).
  exfalso; apply (l9_9_bis B' P' C' C'' HOS).
  apply invert_two_sides; exact HTS'.
Qed.

Lemma l11_22a : forall A B C P A' B' C' P',
  oppositeSides B P A C /\ oppositeSides B' P' A' C' /\
  congruentAngles A B P A' B' P' /\ congruentAngles P B C P' B' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C P A' B' C' P' [HTS [HTS' [HCong1 HCong2]]].
assert (HTS0 := HTS); destruct HTS0 as [HNC1 [HNC2 [T [HColT HBetT]]]].
assert (HTS0 := HTS'); destruct HTS0 as [HNC1' [HNC2' _]].
destruct (eq_dec_points B T) as [|HBT].
- treat_equalities; apply conga_line; [assert_diffs; easy..|].
  apply (l11_22_bet A B C P A' B' C' P'); Side.
- assert (HB'A' : B' <> A') by (assert_diffs; easy).
  assert (HBA : B <> A) by (assert_diffs; easy).
  destruct (segment_construction_3 B' A' B A) as [A'' [HOutA'' HCongA'']]; auto.
  assert (HT'' : exists T'', collinear B' P' T'' /\ congruent B' T'' B T /\
                   forall X X', congruentAngles X B P X' B' P' <->
                     congruentAngles X B T X' B' T'').
    {
    destruct (bet_dec P B T) as [HBet|HNBet].
    - destruct (segment_construction P' B' B T) as [T'' [HBet' HCong']].
      exists T''; split; [Col|split; [Cong|]].
      assert (HB'T'' : B' <> T'') by (intro; treat_equalities; auto).
      intros X X'; split; intro HX; apply conga_comm;
      [apply (l11_13 P B X P' B' X')|apply (l11_13 T B X T'' B' X')];
      try solve [assert_diffs; easy]; Between; apply conga_comm; easy.
    - apply not_bet_out in HNBet; [|Col].
      assert (HB'P' : B' <> P') by (assert_diffs; easy).
      destruct (segment_construction_3 B' P' B T) as [T'' [HOut' HCong']]; auto.
      exists T''; split; [Col|split; [Cong|]].
      intros X X'; split; intro HX;
      assert (HXB : X <> B) by (apply (conga_diff1 _ _ _ _ _ _ HX));
      assert (HX'B' : X' <> B') by (apply (conga_diff45 _ _ _ _ _ _ HX));
      [apply (l11_10 X B P X' B' P')|apply (l11_10 X B T X' B' T'')]; Out.
    }
  destruct HT'' as [T'' [HColT'' [HCongT'' HT'']]].
  assert (HB'T'' : B' <> T'') by (intro; treat_equalities; auto).
  assert (HAT : A <> T) by (intro; subst; Col).
  destruct (segment_construction A'' T'' T C) as [C'' [HBetC'' HCongC'']].
  assert (HCongT : congruentAngles A B T A'' B' T'')
    by (apply (l11_10 A B T A' B' T''); [apply HT''|..]; Out).
  assert (HAT'' : congruent A T A'' T'')
    by (apply (cong2_conga_cong A B T A'' B' T''); Cong).
  assert (HAC : congruent A C A'' C'')
    by (apply (l2_11 A T C A'' T'' C''); Cong).
  assert (HCB : congruent C B C'' B')
    by (apply (five_segment A A'' T T'' C C'' B B'); Cong).
  assert (HBC : C <> B) by (assert_diffs; easy).
  assert (HPBC : congruentAngles P B C P' B' C'')
    by (apply conga_comm, HT'', cong3_conga; auto; repeat split; Cong).
  assert (HA''T'' : A'' <> T'') by (intro; treat_equalities; auto).
  assert (HCop : Coplanar P' B' C' C'').
    {
    assert (Coplanar A' B' P' A'') by (apply out_col in HOutA''; Cop).
    assert (Coplanar A' B' P' C'')
      by (apply col_cop2__cop with A'' T''; Cop; Col).
    assert (Coplanar A' B' P' C') by (apply ts__coplanar in HTS'; Cop).
    apply coplanar_pseudo_trans with A' B' P'; Cop.
    }
  assert (HC'' : congruentAngles P' B' C' P' B' C'')
    by (apply conga_trans with P B C; [apply conga_sym|]; assumption).
  destruct (conga_cop__or_out_ts P' B' C' C'' HCop HC'') as [HOut|HTS2].
  + apply (l11_10 A B C A'' B' C''); Out.
    apply cong3_conga; auto; repeat split; Cong.
  + exfalso; apply (l9_9 B' P' A'' C'').
    * split; [intro; apply HNC1'; apply out_col in HOutA''; ColR|].
     split; [|exists T''; split; Col].
     apply invert_two_sides in HTS2; destruct HTS2 as [_ [? _]]; easy.
    * apply l9_8_1 with C'; [apply (l9_5 B' P' A' C' B'); Col|].
      apply l9_2, invert_two_sides; assumption.
Qed.

Lemma l11_22b : forall A B C P A' B' C' P',
  sameSide B P A C /\ sameSide B' P' A' C' /\
  congruentAngles A B P A' B' P' /\ congruentAngles P B C  P' B' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C P A' B' C' P' [HOS [HOS' [HCong1 HCong2]]].
assert (HAB : A <> B) by (exact (conga_diff1 _ _ _ _ _ _ HCong1)).
assert (HA'B' : A' <> B') by (exact (conga_diff45 _ _ _ _ _ _ HCong1)).
destruct (segment_construction A B A B) as [D [HBetD HCD]].
destruct (segment_construction A' B' A' B') as [D' [HBetD' HCD']].
assert (HBD : B <> D) by (intro; treat_equalities; easy).
assert (HB'D' : B' <> D') by (intro; treat_equalities; easy).
apply (l11_13 D B C D' B' C' A A'); Between.
apply (l11_22a D B C P D' B' C' P'); split; [|split; [|split]].
- apply l9_2, l9_8_2 with A; [|exact HOS].
  apply bet__ts; [easy|apply (one_side_not_col123 _ _ _ C), HOS|easy].
- apply l9_2, l9_8_2 with A'; [|exact HOS'].
  apply bet__ts; [easy|apply (one_side_not_col123 _ _ _ C'), HOS'|easy].
- apply (l11_13 A B P A' B' P'); auto.
- exact HCong2.
Qed.

Lemma l11_22 : forall A B C P A' B' C' P',
  ((oppositeSides B P A C /\ oppositeSides B' P' A' C')\/
   (sameSide B P A C /\ sameSide B' P' A' C')) /\
  congruentAngles A B P A' B' P' /\ congruentAngles P B C  P' B' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C P A' B' C' P' [HDisj [HCong1 HCong2]].
destruct HDisj as [[HTS HTS']|[HOS HOS']].
- apply (l11_22a A B C P A' B' C' P'); tauto.
- apply (l11_22b A B C P A' B' C' P'); tauto.
Qed.

Lemma l11_24 : forall P A B C,
  insideAngle P A B C -> insideAngle P C B A.
Proof.
intros P A B C [H1 [H2 [H3 [X [HBet HDisj]]]]].
repeat split; [easy..|exists X; Between].
Qed.

Lemma col_in_angle : forall A B C P,
  A <> B -> C <> B -> P <> B ->
  onRay B A P \/ onRay B C P ->
  insideAngle P A B C.
Proof.
intros A B C P HAB HCB HPB [HOut|HOut]; repeat split; auto;
[exists A|exists C]; Between.
Qed.

Lemma out321__inangle : forall A B C P,
  C <> B -> onRay B A P ->
  insideAngle P A B C.
Proof. intros A B C P HCB HOut; assert_diffs; apply col_in_angle; auto. Qed.

Lemma inangle1123 : forall A B C,
  A <> B -> C <> B ->
  insideAngle A A B C.
Proof.
  intros A B C HAB HCB; apply out321__inangle; auto; apply out_trivial; auto.
Qed.

Lemma out341__inangle : forall A B C P,
  A <> B -> onRay B C P ->
  insideAngle P A B C.
Proof. intros A B C P HAB HOut; assert_diffs; apply col_in_angle; auto. Qed.

Lemma inangle3123 : forall A B C,
  A <> B -> C <> B ->
  insideAngle C A B C.
Proof.
intros A B C HAB HCB; apply out341__inangle; auto; apply out_trivial; auto.
Qed.

Lemma in_angle_out : forall A B C P,
  onRay B A C ->
  insideAngle P A B C ->
  onRay B A P.
Proof.
intros A B C P HOutAC [HAB [HCB [HPB [X [HBetAXC [HX|HOutXP]]]]]].
- subst X; exfalso; apply (not_bet_and_out A B C); split; easy.
- destruct HOutAC as [HOAB [HOCB [HBAC|HBCA]]].
  + destruct HOutXP as [HXB [HPB' [HBXP|HBPX]]].
    * repeat split; [assumption|assumption|left].
      apply between_exchange4 with X; [|easy].
      apply between_inner_transitivity with C; [exact HBAC|exact HBetAXC].
    * repeat split; [assumption|assumption|].
      apply l5_3 with X; [|easy].
      apply between_inner_transitivity with C; easy.
  + destruct HOutXP as [HXB [HPB' [HBXP|HBPX]]].
    * repeat split; [easy..|].
      apply l5_1 with X; [intro; treat_equalities; easy|eBetween|easy].
    * repeat split; [easy..|right; apply between_exchange4 with X; eBetween].
Qed.

Lemma col_in_angle_out : forall A B C P,
  collinear B A P ->
  ~ betweenNonStrict A B C ->
  insideAngle P A B C ->
  onRay B A P.
Proof.
intros A B C P HCol HNBet [HAB [HCB [HPB [X [HBet [HX|HOutXP]]]]]].
- subst X; exfalso; apply HNBet; exact HBet.
- destruct (eq_dec_points A X) as [HEq|HAX]; [treat_equalities; easy|].
  apply not_bet_out in HNBet; [|ColR].
  assert (HOut2 : onRay B A P /\ onRay B C P)
    by (apply (out2_bet_out A B C X P); easy).
  destruct HOut2 as [HOutAP _]; exact HOutAP.
Qed.

Lemma l11_25_aux : forall P A B C A',
  insideAngle P A B C ->
  ~ betweenNonStrict A B C ->
  onRay B A' A ->
  insideAngle P A' B C.
Proof.
intros P A B C A' [HAB [HCB [HPB [X [HBetAXC [HX|HOutXP]]]]]] HNBet HOutA'A.
- subst X; exfalso; apply HNBet; exact HBetAXC.
- unfold onRay in HOutA'A;
destruct HOutA'A as [HA'B [HAB' [HBetBA'A|HBetBAA']]];
    repeat split; try assumption.
  + destruct (inner_pasch B C A A' X HBetBA'A (between_symmetry A X C HBetAXC))
      as [T [HBetA'TC HBetXTB]].
    exists T; split; [exact HBetA'TC|right; unfold onRay; repeat split].
    * intro HTB; subst T; apply HNBet; apply between_symmetry.
      apply outer_transitivity_between with A';
        [apply between_symmetry; exact HBetA'TC|exact HBetBA'A|auto].
    * assumption.
    * unfold onRay in HOutXP;
    destruct HOutXP as [HXB' [HPB' [HBetBXP|HBetBPX]]].
      -- left; apply between_exchange4 with X;
         [apply between_symmetry; exact HBetXTB|exact HBetBXP].
      -- apply l5_3 with X;
         [apply between_symmetry; exact HBetXTB|exact HBetBPX].
  + destruct (outer_pasch A' C A B X (between_symmetry B A A' HBetBAA')
               (between_symmetry A X C HBetAXC)) as [T [HBetA'TC HBetBXT]].
    exists T; split; [exact HBetA'TC|right; unfold onRay; repeat split].
    * intro HTB; subst T; treat_equalities; apply HNBet; exact HBetAXC.
    * assumption.
    * unfold onRay in HOutXP;
    destruct HOutXP as [HXB' [HPB' [HBetBXP|HBetBPX]]].
      -- apply l5_1 with X;
      [intro H; subst; absurde|exact HBetBXT|exact HBetBXP].
      -- right; apply between_exchange4 with X; [exact HBetBPX|exact HBetBXT].
Qed.

Lemma l11_25 : forall P A B C A' C' P',
  insideAngle P A B C ->
  onRay B A' A ->
  onRay B C' C ->
  onRay B P' P ->
  insideAngle P' A' B C'.
Proof.
intros P A B C A' C' P' HIn HOutA HOutC HOutP.
destruct (bet_dec A B C) as [HBet|HNBet].
- repeat split.
  + destruct HOutA as [HA'B _]; exact HA'B.
  + destruct HOutC as [HC'B _]; exact HC'B.
  + destruct HOutP as [HP'B _]; exact HP'B.
  + exists B; split.
    * apply (bet_out_out_bet A B C A' C');
        [exact HBet|apply l6_6; exact HOutA|apply l6_6; exact HOutC].
    * left; reflexivity.
- assert (HCB : C <> B) by (unfold insideAngle in HIn; tauto).
  assert (HInA' : insideAngle P A' B C)
    by (apply (l11_25_aux P A B C A'); [exact HIn|exact HNBet|exact HOutA]).
  assert (HInA'C' : insideAngle P A' B C').
  {
    apply l11_24.
    apply (l11_25_aux P C B A' C');
      [apply l11_24; exact HInA'|
       intro HCBetA'; apply HNBet; apply between_symmetry;
       apply (bet_out_out_bet C B A' C A);
         [exact HCBetA'|apply out_trivial; exact HCB|exact HOutA]|
       exact HOutC].
  }
  assert (HP'B : P' <> B) by (unfold onRay in HOutP; tauto).
  destruct HInA'C' as [HA'B [HC'B [HPB [X [HBetA'XC' [HX|HOutBXP']]]]]];
    repeat split; try assumption.
  + subst X; exfalso; apply HNBet.
    apply (bet_out_out_bet A' B C' A C);
      [exact HBetA'XC'|exact HOutA|exact HOutC].
  + exists X; split; [exact HBetA'XC'|right].
    apply (l6_7 B X P P'); [exact HOutBXP'|apply l6_6; exact HOutP].
Qed.

Lemma inangle_distincts : forall A B C P,
  insideAngle P A B C ->
  A <> B /\ C <> B /\ P <> B.
Proof. intros A B C P [H1 [H2 [H3 _]]]; repeat split; easy. Qed.

Lemma angle_construction_3 : forall A B C A' B',
  A <> B -> C <> B -> A' <> B' ->
  exists C', congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' HAB HCB HA'B'.
destruct (not_col_exists A' B' HA'B') as [P HNCol].
destruct (eq_dec_points A C) as [HEq|HAC].
- subst C; exists A'; apply conga_trivial_1; assumption.
- assert (HBC : B <> C) by auto.
  destruct (angle_construction_2 A B C A' B' P HAB HAC HBC HA'B' HNCol)
    as [C' [HCongA _]].
  exists C'; exact HCongA.
Qed.

Lemma l11_28 : forall A B C D A' B' C',
  congruentTriangles A B C A' B' C' -> collinear A C D ->
  exists D', congruent A D A' D' /\ congruent B D B' D' /\ congruent C D C' D'.
Proof.
intros A B C D A' B' C' [HAB [HAC HBC]] HCol.
destruct (eq_dec_points A C) as [|HAC0].
- subst C; treat_equalities.
  destruct (eq_dec_points A B) as [|HAB0].
  + subst B; treat_equalities.
    destruct (segment_construction A' A' A D) as [D' [_ HD']].
    exists D'; repeat split; Cong.
  + destruct (col_dec A B D) as [HColD|HNColD].
    * destruct (l4_14 A B D A' B') as [D' [_ [HD1 HD2]]]; auto.
      exists D'; repeat split; auto.
    * destruct (not_col_exists A' B') as [X HX];
      [intro; treat_equalities; auto|].
      destruct (l10_16 A B D A' B' X) as [D' [[_ [HD1 HD2]] _]]; auto.
      exists D'; repeat split; auto.
- destruct (l4_14 A C D A' C') as [D' [HD0 [HD1 HD2]]]; auto.
  exists D'; repeat split; auto.
  apply cong_commutativity, (l4_16 A C D B A' C' D' B'); repeat split; Cong.
Qed.

Lemma bet_conga__bet : forall A B C A' B' C',
  betweenNonStrict A B C ->
  congruentAngles A B C A' B' C' ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' HBet HCongA.
unfold congruentAngles in HCongA;
  destruct HCongA as [H1 [H2 [H3 [H4 [A0 [C0 [A1 [C1 HBody]]]]]]]].
destruct HBody as [HB1 [HC1 [HB2 [HC2 [HB3 [HC3 [HB4 [HC4 HC5]]]]]]]].
assert (HBetA0BC0 : betweenNonStrict A0 B C0).
{
  apply outer_transitivity_between with C;
    [apply between_symmetry; apply outer_transitivity_between with A;
      [apply between_symmetry; exact HBet|exact HB1|auto]
    |exact HB2|auto].
}
assert (HCongA0B : congruent A0 B A1 B')
  by (apply cong_right_commutativity, l2_11 with A A';
  [Between|assumption|Cong|Cong]).
assert (HCongBC0 : congruent B C0 B' C1)
  by (apply cong_right_commutativity, l2_11 with C C';
  [assumption|Between|Cong|Cong]).
assert (HBetA1B'C1 : betweenNonStrict A1 B' C1).
{
  apply (l4_6 A0 B C0 A1 B' C1); [exact HBetA0BC0|].
  split; [exact HCongA0B|].
  split; [exact HC5|exact HCongBC0].
}
apply between_inner_transitivity with C1; [ |exact HB4].
apply between_exchange3 with A1;
[apply between_symmetry; exact HB3|exact HBetA1B'C1].
Qed.

Lemma in_angle_one_side : forall A B C P,
  ~ collinear A B C ->
  ~ collinear B A P ->
  insideAngle P A B C ->
  sameSide A B P C.
Proof.
intros A B C P HNC HNC' [HAB [HCB [HPB [X [HBet [HX|HOut]]]]]];
[subst X; exfalso; apply HNC; Col|].
assert (HXB : X <> B) by (assert_diffs; easy).
assert (HNCX : ~ collinear A B X)
  by (intro; apply HNC'; apply out_col in HOut; ColR).
assert (HXA : X <> A) by (intro; subst X; Col).
apply one_side_transitivity with X.
- apply out_one_side_1 with B; [Col|Col|apply l6_6, HOut].
- apply out_one_side_1 with A; [exact HNCX|Col|apply bet_out; assumption].
Qed.

Lemma col_conga_col : forall A B C D E F,
  collinear A B C -> congruentAngles A B C D E F -> collinear D E F.
Proof.
intros A B C D E F HCol HCongA.
destruct (or_bet_out A B C) as [HBet|[HOut|HNCol]].
- apply bet_col, (bet_conga__bet A B C); assumption.
- apply col_permutation_4, out_col, (l11_21_a A B C); assumption.
- contradiction.
Qed.

Lemma ncol_conga_ncol : forall A B C D E F,
  ~ collinear A B C -> congruentAngles A B C D E F -> ~ collinear D E F.
Proof.
intros A B C D E F HNC HCongA.
intro HCol; apply HNC.
apply (col_conga_col D E F A B C); [exact HCol|apply conga_sym; exact HCongA].
Qed.

Lemma lea_distincts : forall A B C D E F,
  lessEqualAngles A B C D E F -> A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F [X [[HDE [HEF _]] HConga]].
split; [exact (conga_diff1 _ _ _ _ _ _ HConga)|].
split; [exact (conga_diff2 _ _ _ _ _ _ HConga)|easy].
Qed.

Lemma in_angle_line : forall A B C P,
  P <> B -> A <> B -> C <> B -> betweenNonStrict A B C -> insideAngle P A B C.
Proof.
intros A B C P HPB HAB HCB HBet.
repeat split; try assumption.
exists B; split; [exact HBet|left; reflexivity].
Qed.

Lemma bet_in_angle_bet : forall A B C P,
  betweenNonStrict A B P -> insideAngle P A B C -> betweenNonStrict A B C.
Proof.
intros A B C P HBet [HAB [HCB [HPB [X [HBetAXC [HX|HOut]]]]]];
[subst X; exact HBetAXC|].
apply between_exchange4 with X; [|exact HBetAXC].
apply between_symmetry, (bet_out__bet P X A B); [Between|apply l6_6, HOut].
Qed.

Lemma conga_preserves_in_angle : forall A B C I A' B' C' I',
  congruentAngles A B C A' B' C' -> congruentAngles A B I A' B' I' ->
  insideAngle I A B C -> sameSide A' B' I' C' ->
  insideAngle I' A' B' C'.
Proof.
intros A B C I A' B' C' I' HConga1 HConga2 HIn HOS.
assert (HD : A <> B /\ C <> B /\ A' <> B' /\ C' <> B' /\ I <> B /\ I' <> B')
  by (unfold congruentAngles in *; spliter; repeat split; easy).
destruct HD as [HAB [HCB [HA'B' [HC'B' [HIB HI'B']]]]].
destruct (or_bet_out A B C) as [HBet|[HOut|HNCol]].
- apply in_angle_line; [easy..|apply bet_conga__bet with A B C; easy].
- apply out321__inangle; [easy|apply l11_21_a with A B I; [|easy]].
  apply in_angle_out with C; easy.
- destruct HIn as [_ [_ [_ [J [HJ1 [HJ2|HJ2]]]]]];
  [subst; exfalso; apply HNCol; Col|].
  assert_diffs.
  destruct (eq_dec_points J A) as [|HJA].
  + subst J; apply out321__inangle; [easy|apply l11_21_a with A B I; easy].
  + destruct (segment_construction_3 B' A' B A) as [A'' [HA1 HA2]]; auto.
    destruct (segment_construction_3 B' C' B C) as [C'' [HC1 HC2]]; auto.
    assert (HConga3 : congruentAngles A B C A'' B' C'')
      by (apply l11_10 with A C A' C'; Out).
    assert (HCong : congruent A C A'' C'')
      by (apply cong2_conga_cong with B B'; Cong).
    destruct (l4_5 A J C A'' C'' HJ1 HCong)
    as [J'' [HJ''1 [HCong1 [HCong2 HCong3]]]].
    assert (HCong4 : congruent B J B' J'')
      by (apply cong_commutativity, l4_2 with A C A'' C''; repeat split; Cong).
    assert (HJ''B' : J'' <> B') by (intro; treat_equalities; easy).
    assert (HConga4 : congruentAngles A B I A' B' J'').
      {
      apply l11_10 with A J A'' J''; Out.
      apply cong3_conga; [easy..|repeat split; Cong].
      }
    assert (HNCol' : ~ collinear A' B' J'').
      {
      apply ncol_conga_ncol with A B I; [|easy].
      intro; apply HNCol; apply out_col in HJ2; apply bet_col in HJ1; ColR.
      }
    assert (HOS2 : sameSide A' B' J'' I').
      {
      apply one_side_transitivity with C''.
      - apply out_one_side_1 with A''; [easy|apply out_col in HA1; Col|].
        apply bet_out; [intro; treat_equalities; easy|easy].
      - apply one_side_symmetry, invert_one_side, out_out_one_side with C';
        [apply invert_one_side|]; easy.
      }
    assert (HOut : onRay B' J'' I')
      by (apply conga_os__out with A'; [|easy];
          apply conga_trans with A B I; [apply conga_sym|]; easy).
    apply l11_25 with J'' A'' C''; Out.
    assert_diffs; repeat split; auto.
    exists J''; split; auto; right; Out.
Qed.

(** Theorem 11.29 (<=). *)
Lemma l11_29_b : forall A B C D E F,
  (exists Q, insideAngle C A B Q /\ congruentAngles A B Q D E F) ->
  lessEqualAngles A B C D E F.
Proof.
intros A B C D E F [Q [HIn HConga]].
assert (HD : A <> B /\ Q <> B /\ D <> E /\ F <> E)
  by (unfold congruentAngles in HConga; spliter; repeat split; auto).
destruct HD as [HAB [HQB [HDE HFE]]].
assert (HCB : C <> B) by (destruct HIn as [_ [_ [HCB _]]]; auto).
assert (HOutC : onRay B A C -> lessEqualAngles A B C D E F)
  by (intro; exists D; split; [apply inangle1123|apply l11_21_b]; Out).
destruct (or_bet_out A B Q) as [HBet|[HOut|HNCol]].
- destruct (angle_construction_3 A B C D E) as [P HP]; auto.
  exists P; split; auto.
  apply in_angle_line; auto; [unfold congruentAngles in HP; spliter; auto|].
  apply bet_conga__bet with A B Q; auto.
- apply HOutC, in_angle_out with Q; auto.
- destruct (col_dec A B C) as [HCol|HNCol'];
  [apply HOutC, col_in_angle_out with Q; Col; intro; apply HNCol; Col|].
  destruct (angle_construction_1 A B C D E F) as [P [HP HOS]]; auto;
  [apply ncol_conga_ncol with A B Q; auto|].
  exists P; split; auto.
  apply conga_preserves_in_angle with A B Q C; auto.
Qed.

(** Theorem 11.29 (=>). *)
Lemma l11_29_a : forall A B C D E F,
  lessEqualAngles A B C D E F ->
  exists Q, insideAngle C A B Q /\ congruentAngles A B Q D E F.
Proof.
intros A B C D E F [P [HIn HConga]].
assert (HD : A <> B /\ C <> B /\ D <> E /\ F <> E /\ P <> E)
  by (destruct HIn as [? [? [? _]]]; unfold congruentAngles in HConga;
      spliter; easy).
destruct HD as [HAB [HCB [HDE [HFE HPE]]]].
assert (HFlat : betweenNonStrict D E F ->
        exists Q, insideAngle C A B Q /\ congruentAngles A B Q D E F).
  {
  intro HBet; destruct (segment_construction A B A B) as [Q [HQ1 HQ2]].
  assert_diffs.
  exists Q; split; [apply in_angle_line|apply conga_line]; easy.
  }
destruct (or_bet_out A B C) as [HBet|[HOut|HNCol]].
- apply HFlat, bet_in_angle_bet with P; [|easy].
  apply bet_conga__bet with A B C; easy.
- destruct (angle_construction_3 D E F A B) as [Q HQ]; [easy..|].
  exists Q; split; [apply out321__inangle|apply conga_sym]; [|easy..].
  exact (conga_diff56 _ _ _ _ _ _ HQ).
- destruct (or_bet_out D E F) as [HBet|[HOut|HNCol']]; [apply HFlat; easy|..].
  + exfalso; apply (ncol_conga_ncol A B C D E P); [easy..|].
    assert (HOutP : onRay E D P) by (apply (in_angle_out D E F P); easy).
    apply out_col in HOutP; Col.
  + destruct (angle_construction_1 D E F A B C) as [Q [HQ HOS]]; [easy..|].
    exists Q; split; [|apply conga_sym; easy].
    apply conga_preserves_in_angle with D E F P;
    [easy|apply conga_sym; easy|easy|Side].
Qed.

Lemma l11_30 : forall A B C D E F A' B' C' D' E' F',
  lessEqualAngles A B C D E F ->
  congruentAngles A B C A' B' C' ->
  congruentAngles D E F D' E' F' ->
  lessEqualAngles A' B' C' D' E' F'.
Proof.
intros A B C D E F A' B' C' D' E' F' [P [HIn HP]] HC1 HC2.
assert (HD : D <> E /\ F <> E /\ P <> E)
  by (destruct HIn as [? [? [? _]]]; auto).
destruct HD as [HDE [HFE HPE]].
assert (HD' : A' <> B' /\ C' <> B' /\ D' <> E' /\ F' <> E')
  by (unfold congruentAngles in HC1, HC2; spliter; repeat split; auto).
destruct HD' as [HA'B' [HC'B' [HD'E' HF'E']]].
assert (HC3 : congruentAngles A' B' C' D E P)
  by (apply conga_trans with A B C; [apply conga_sym|]; auto).
destruct (col_dec D E P) as [HColP|HNColP].
- destruct (or_bet_out D E P) as [HBet|[HOut|HNCol]]; [| |contradiction].
  + exists F'; split; [apply inangle3123; auto|].
    apply conga_line; auto;
    [apply bet_conga__bet with D E P; auto; apply conga_sym; auto|].
    apply bet_conga__bet with D E F; auto; apply bet_in_angle_bet with P; auto.
  + exists D'; split; [apply inangle1123; auto|].
    apply l11_21_b; [apply l11_21_a with D E P; auto; apply conga_sym|]; Out.
- destruct (bet_dec D E F) as [HBet|HNBet].
  + destruct (angle_construction_3 D E P D' E') as [P' HP']; auto.
    exists P'; split; [|apply conga_trans with D E P; auto].
    apply in_angle_line; auto; [unfold congruentAngles in HP'; spliter; auto|].
    apply bet_conga__bet with D E F; auto.
  + assert (HNCol : ~ collinear D E F).
      {
      intro HCol; apply HNColP.
      assert (HOutP : onRay E D P)
        by (apply (in_angle_out D E F P); auto; apply not_bet_out; Col).
      apply out_col in HOutP; Col.
      }
    destruct (angle_construction_1 D E P D' E' F') as [P' [HP' HOS]]; auto;
    [apply ncol_conga_ncol with D E F; auto|].
    exists P'; split; [|apply conga_trans with D E P; auto].
    apply conga_preserves_in_angle with D E F P; auto; Side.
Qed.

Lemma l11_31_1 : forall A B C D E F,
  onRay B A C -> D <> E -> F <> E ->
  lessEqualAngles A B C D E F.
Proof.
intros A B C D E F HOut HDE HFE.
exists D; split.
- apply inangle1123; assumption.
- apply l11_21_b; [exact HOut|apply out_trivial; exact HDE].
Qed.

Lemma l11_31_2 : forall A B C D E F,
  A <> B -> C <> B -> D <> E -> F <> E ->
  betweenNonStrict D E F ->
  lessEqualAngles A B C D E F.
Proof.
intros A B C D E F HAB HCB HDE HFE HBet.
destruct (angle_construction_3 A B C D E HAB HCB HDE) as [P HCongA].
exists P; split.
- apply in_angle_line;
    [apply (conga_diff56 A B C D E P); exact HCongA|
     exact HDE|exact HFE|exact HBet].
- exact HCongA.
Qed.

Lemma lea_refl : forall A B C,
  A <> B -> C <> B -> lessEqualAngles A B C A B C.
Proof.
intros A B C HAB HCB.
exists C; split.
- apply inangle3123; assumption.
- apply conga_refl; assumption.
Qed.

Lemma conga__lea : forall A B C D E F,
  congruentAngles A B C D E F -> lessEqualAngles A B C D E F.
Proof.
intros A B C D E F HCongA.
exists F; split.
- apply inangle3123;
    [apply (conga_diff45 A B C D E F); exact HCongA|
     apply (conga_diff56 A B C D E F); exact HCongA].
- exact HCongA.
Qed.

Lemma conga__lea456123 : forall A B C D E F,
  congruentAngles A B C D E F -> lessEqualAngles D E F A B C.
Proof.
intros A B C D E F HCongA.
apply conga__lea, conga_sym; exact HCongA.
Qed.

Lemma lea_left_comm : forall A B C D E F,
  lessEqualAngles A B C D E F -> lessEqualAngles C B A D E F.
Proof.
intros A B C D E F [P [HIn HCongA]].
exists P; split; [exact HIn|apply conga_left_comm; exact HCongA].
Qed.

Lemma lea_right_comm : forall A B C D E F,
  lessEqualAngles A B C D E F -> lessEqualAngles A B C F E D.
Proof.
intros A B C D E F HLeA.
apply l11_29_b.
destruct (l11_29_a A B C D E F HLeA) as [P [HIn HCongA]].
exists P; split; [exact HIn|apply conga_right_comm; exact HCongA].
Qed.

Lemma lea_comm : forall A B C D E F,
  lessEqualAngles A B C D E F -> lessEqualAngles C B A F E D.
Proof.
intros A B C D E F HLeA.
apply lea_left_comm, lea_right_comm; exact HLeA.
Qed.

Lemma lta_left_comm : forall A B C D E F,
  lessThanAngles A B C D E F -> lessThanAngles C B A D E F.
Proof.
intros A B C D E F [HLeA HNCong].
split; [apply lea_left_comm; exact HLeA|].
intro HCong; apply HNCong, conga_left_comm; exact HCong.
Qed.

Lemma lta_right_comm : forall A B C D E F,
  lessThanAngles A B C D E F -> lessThanAngles A B C F E D.
Proof.
intros A B C D E F [HLeA HNCong].
split; [apply lea_right_comm; exact HLeA|].
intro HCong; apply HNCong, conga_right_comm; exact HCong.
Qed.

Lemma lta_comm : forall A B C D E F,
  lessThanAngles A B C D E F -> lessThanAngles C B A F E D.
Proof.
intros A B C D E F HLta.
apply lta_left_comm, lta_right_comm; exact HLta.
Qed.

Lemma lea121345 : forall A B C D E,
  A <> B -> C <> D -> D <> E -> lessEqualAngles A B A C D E.
Proof.
intros A B C D E HAB HCD HDE.
apply l11_31_1; Out.
Qed.

Lemma inangle__lea : forall A B C P,
  insideAngle P A B C -> lessEqualAngles A B P A B C.
Proof.
intros A B C P HIn.
exists P; split; [assumption|].
destruct (inangle_distincts A B C P HIn) as [HAB [_ HPB]].
apply conga_refl; auto.
Qed.

Lemma inangle__lea_1 : forall A B C P,
  insideAngle P A B C -> lessEqualAngles P B C A B C.
Proof.
intros A B C P HIn.
apply lea_comm, inangle__lea, l11_24; assumption.
Qed.

Lemma inangle__lta : forall A B C P,
  ~ collinear P B C -> insideAngle P A B C -> lessThanAngles A B P A B C.
Proof.
intros A B C P HNCol HIn.
split; [apply inangle__lea, HIn|intro HConga].
apply conga_cop__or_out_ts in HConga; [|Cop].
destruct HConga as [|HTS]; [apply HNCol; Col|].
apply (l9_9 A B P C); [assumption|].
destruct HTS as [HP [HC _]].
apply in_angle_one_side; Col.
Qed.

Lemma in_angle_trans : forall A B C D E,
  insideAngle C A B D -> insideAngle D A B E -> insideAngle C A B E.
Proof.
intros A B C D E HInC HInD.
assert (HInC' := HInC); assert (HInD' := HInD).
destruct HInC' as [HAB [HDB [HCB [CC [HBetACD [HCC|HOutCC]]]]]];
  destruct HInD' as [HAB' [HEB [HDB' [DD [HBetADE [HDD|HOutDD]]]]]].
- subst DD; apply in_angle_line;
    [exact HCB|exact HAB|exact HEB|exact HBetADE].
- subst CC; assert (HBet : betweenNonStrict A B E)
    by (apply (bet_in_angle_bet A B E D); [exact HBetACD|exact HInD]).
  apply in_angle_line; [exact HCB|exact HAB|exact HEB|exact HBet].
- subst DD; apply in_angle_line;
    [exact HCB|exact HAB|exact HEB|exact HBetADE].
- assert (HInCDD : insideAngle C A B DD).
  {
    apply (l11_25 C A B D A DD C);
      [exact HInC|apply out_trivial; exact HAB|exact HOutDD|
       apply out_trivial; exact HCB].
  }
  destruct HInCDD as [HAB'' [HDDB [HCB'' [CC' [HBetACC'DD [HCC'|HOutCC']]]]]].
  + subst CC'; assert (HBet : betweenNonStrict A B E)
      by (apply between_exchange4 with DD; [exact HBetACC'DD|exact HBetADE]).
    apply in_angle_line; [exact HCB|exact HAB|exact HEB|exact HBet].
  + repeat split; try assumption.
    exists CC'; split.
    * apply between_exchange4 with DD; [exact HBetACC'DD|exact HBetADE].
    * right; exact HOutCC'.
Qed.

Lemma lea_trans : forall A B C A1 B1 C1 A2 B2 C2,
  lessEqualAngles A B C A1 B1 C1 ->
  lessEqualAngles A1 B1 C1 A2 B2 C2 ->
  lessEqualAngles A B C A2 B2 C2.
Proof.
intros A B C A1 B1 C1 A2 B2 C2 [P1 [HIn1 HC1]] [P2 [HIn2 HC2]].
assert (HD : A1 <> B1 /\ P1 <> B1)
  by (unfold congruentAngles in HC1; spliter; auto).
destruct HD as [HA1B1 HP1B1].
destruct (l11_30 A1 B1 P1 A1 B1 C1 A1 B1 P1 A2 B2 P2) as [X [HInX HCX]];
[apply inangle__lea; auto|apply conga_refl; auto|auto|].
exists X; split; [apply in_angle_trans with P2; auto|].
apply conga_trans with A1 B1 P1; auto.
Qed.

Lemma in_angle_asym : forall A B C D,
  insideAngle D A B C -> insideAngle C A B D -> congruentAngles A B C A B D.
Proof.
intros A B C D HInD HInC.
destruct (inangle_distincts A B C D HInD) as [HAB [HCB HDB]].
assert (HFlat : betweenNonStrict A B C \/ betweenNonStrict A B D ->
        congruentAngles A B C A B D).
  {
  intros [HBet|HBet]; apply conga_line; auto;
  [apply bet_in_angle_bet with C|apply bet_in_angle_bet with D]; assumption.
  }
destruct HInC as [_ [_ [_ [CC [HBetACCD [HCC|HOutCC]]]]]];
[subst CC; apply HFlat; right; assumption|].
destruct HInD as [_ [_ [_ [DD [HBetADDC [HDD|HOutDD]]]]]];
[subst DD; apply HFlat; left; assumption|].
destruct (inner_pasch D C A CC DD (between_symmetry A CC D HBetACCD)
           (between_symmetry A DD C HBetADDC)) as [X [HBetCCXC HBetDDXD]].
assert (HOutXC : onRay B X C) by (apply (out_bet_out_2 CC X C B); assumption).
assert (HOutXD : onRay B X D) by (apply (out_bet_out_2 DD X D B); assumption).
apply out2__conga; [apply out_trivial; exact HAB|].
apply l6_6, (l6_7 B C X D); [apply l6_6|]; assumption.
Qed.

Lemma lea_asym : forall A B C D E F,
  lessEqualAngles A B C D E F -> lessEqualAngles D E F A B C ->
  congruentAngles A B C D E F.
Proof.
intros A B C D E F H H0.
destruct (col_dec A B C) as [HCol|HNColABC].
- destruct (bet_dec A B C) as [HBetABC|HNBetABC].
  + assert (HD := H0); apply lea_distincts in HD;
      destruct HD as [HDE [HFE [HAB HCB]]].
    assert (HBetDEF : betweenNonStrict D E F).
    {
      destruct H as [P [HInP HCP]].
      apply bet_in_angle_bet with P; [|exact HInP].
      apply (bet_conga__bet A B C D E P); [exact HBetABC|exact HCP].
    }
    apply conga_line;
      [auto|auto|exact HDE|auto|exact HBetABC|exact HBetDEF].
  + assert (HOut : onRay B A C)
      by (apply not_bet_out; [exact HCol|exact HNBetABC]).
    apply l11_21_b; [exact HOut|].
    destruct H0 as [P [HInP HCP]].
    apply (l11_21_a A B P); [|apply conga_sym; exact HCP].
    apply (in_angle_out A B C P); [exact HOut|exact HInP].
- destruct (l11_29_a A B C D E F H) as [Q [HInQ HCQ]].
  destruct H0 as [P [HInP HCP]].
  assert (HNColP : ~ collinear A B P).
    {
    intro HColP.
    assert (HOut : onRay B A P)
      by (apply col_in_angle_out with C; Col; intro; apply HNColABC; Col).
    assert (HOutF : onRay E D F)
      by (apply l11_21_a with A B P; auto; apply conga_sym; auto).
    assert (HOutQ : onRay B A Q)
      by (apply l11_21_a with D E F; auto; apply conga_sym; auto).
    assert (HOutC : onRay B A C) by (apply in_angle_out with Q; auto).
    apply HNColABC; apply out_col in HOutC; Col.
    }
  assert (HConga : congruentAngles A B P A B Q)
    by (apply conga_trans with D E F; [apply conga_sym|apply conga_sym]; auto).
  assert (HNColQ : ~ collinear A B Q)
    by (apply ncol_conga_ncol with A B P; auto).
  assert (HOut : onRay B P Q).
    {
    apply conga_os__out with A; auto.
    apply one_side_transitivity with C; [apply in_angle_one_side; Col|].
    apply in_angle_one_side; Col.
    }
  apply conga_trans with A B P; [|apply conga_sym; auto].
  apply in_angle_asym; auto.
  apply l11_25 with C A Q; auto; try apply out_trivial; auto;
  destruct HInQ as [? [? [? _]]]; auto.
Qed.

Lemma lea123456_lta__lta : forall A B C D E F G H I,
  lessEqualAngles A B C D E F -> lessThanAngles D E F G H I ->
  lessThanAngles A B C G H I.
Proof.
intros A B C D E F G H I HLeA [HLeA' HNConga].
split; [apply (lea_trans _ _ _ D E F); assumption|].
intro HConga; apply HNConga, lea_asym; [assumption|].
apply (l11_30 A B C D E F); auto.
apply lea_distincts in HLeA; spliter.
apply conga_refl; assumption.
Qed.

Lemma col_lta__bet : forall A B C X Y Z,
  collinear X Y Z -> lessThanAngles A B C X Y Z -> betweenNonStrict X Y Z.
Proof.
intros A B C X Y Z HCol [HLea HNCong].
assert (HD := HLea); apply lea_distincts in HD;
  destruct HD as [HAB [HCB _]].
apply not_out_bet; [exact HCol|].
intro HOut; apply HNCong.
apply lea_asym; [exact HLea|].
apply l11_31_1; [exact HOut|exact HAB|exact HCB].
Qed.

Lemma lta_distincts : forall A B C D E F,
  lessThanAngles A B C D E F -> A <> B /\ C <> B /\ D <> E /\ F <> E /\ D <> F.
Proof.
intros A B C D E F HLtA.
destruct (lea_distincts A B C D E F) as [HAB [HCB [HDE HFE]]]; [apply HLtA|].
repeat split; auto.
intro; subst F.
assert (HBet : betweenNonStrict D E D) by (apply (col_lta__bet A B C); Col).
treat_equalities; auto.
Qed.

Lemma gta_distincts : forall A B C D E F,
  greaterThanAngles A B C D E F ->
  A <> B /\ C <> B /\ D <> E /\ F <> E /\ A <> C.
Proof.
intros A B C D E F HGtA.
apply lta_distincts in HGtA; spliter; repeat split; auto.
Qed.

Lemma acute_distincts : forall A B C,
  acute A B C -> A <> B /\ C <> B.
Proof.
intros A B C [X [Y [Z [HPer HLtA]]]].
apply lta_distincts in HLtA; spliter; split; auto.
Qed.

Lemma obtuse_distincts : forall A B C,
  obtuse A B C -> A<>B /\ C<>B /\ A <> C.
Proof.
intros A B C [X [Y [Z [HPer HGtA]]]].
apply gta_distincts in HGtA; spliter; split; auto.
Qed.

Lemma two_sides_in_angle : forall A B C P P',
  B <> P' -> oppositeSides B P A C -> betweenNonStrict P B P' ->
  insideAngle P A B C \/ insideAngle P' A B C.
Proof.
intros A B C P P' HBP' [HNCA [HNCC [T [HCT HBet]]]] HPBP'.
assert_diffs.
destruct (eq_dec_points B T) as [HBT|HBT].
- subst T; left; repeat split; [auto..|].
  exists B; split; [assumption|left; reflexivity].
- destruct (or_bet_out P B T) as [HPBT|[HOut|HNC]];
  [right|left|exfalso; apply HNC; Col].
  + repeat split; [auto..|].
    exists T; split; [assumption|right].
    repeat split; [auto|auto|apply (l5_2 P); auto].
  + repeat split; [auto..|].
    exists T; split; [assumption|right; apply l6_6, HOut].
Qed.

Lemma in_angle_reverse : forall A B A' C D,
  A' <> B ->
  betweenNonStrict A B A' ->
  insideAngle C A B D ->
  insideAngle D A' B C.
Proof.
intros A B A' C D HA'B HBet HIn.
assert (HIn' := HIn).
destruct HIn' as [HAB [HDB [HCB [Y [HY1 [HYB|HY2]]]]]].
- subst Y; apply out321__inangle; [easy|repeat split; [easy..|]].
  apply l5_2 with A; easy.
- apply l11_25 with D A' Y; Out.
  destruct (inner_pasch A' D A B Y) as [X [HX1 HX2]]; Between.
  repeat split; auto; [apply out_diff1 in HY2; easy|].
  exists X; split; Between.
  destruct (eq_dec_points X B); [left|right; apply bet_out]; easy.
Qed.

Lemma l11_36 : forall A B C D E F A' D',
  A <> B -> A' <> B -> D <> E -> D' <> E ->
  betweenNonStrict A B A' -> betweenNonStrict D E D' ->
  (lessEqualAngles A B C D E F <-> lessEqualAngles D' E F A' B C).
Proof.
intros A B C D E F A' D' HAB HA'B HDE HD'E HBetABA' HBetDED'.
split.
- intro HLea.
  destruct (l11_29_a A B C D E F HLea) as [P [HInP HCongA]].
  exists P; split.
  + apply (in_angle_reverse A B A' C P);
      [exact HA'B|exact HBetABA'|exact HInP].
  + apply (l11_13 D E F A B P D' A');
      [apply conga_sym; exact HCongA|exact HBetDED'|exact HD'E|
       exact HBetABA'|exact HA'B].
- intro HLea.
  destruct HLea as [P [HInP HCongA]].
  apply (l11_29_b A B C D E F).
  exists P; split.
  + apply (in_angle_reverse A' B A P C);
      [exact HAB|apply between_symmetry; exact HBetABA'|exact HInP].
  + apply (l11_13 A' B P D' E F A D);
      [apply conga_sym; exact HCongA|apply between_symmetry; exact HBetABA'|
       exact HAB|apply between_symmetry; exact HBetDED'|exact HDE].
Qed.

Lemma l11_41_aux : forall A B C D,
  ~ collinear A B C ->
  betweenNonStrict B A D ->
  A <> D ->
  lessThanAngles A C B C A D.
Proof.
intros A B C D HNC HBet HAD.
assert (HAB : A <> B) by (assert_diffs; easy).
assert (HAC : A <> C) by (assert_diffs; easy).
assert (HBC : B <> C) by (assert_diffs; easy).
destruct (midpoint_existence A C) as [M HM].
destruct (symmetric_point_construction B M) as [P HP].
assert (HAM : A <> M) by (intro; treat_equalities; easy).
assert (HNCM : ~ collinear A B M)
  by (intro; apply HNC; apply midpoint_col in HM; ColR).
assert (HBP : B <> P) by (intro; treat_equalities; Col).
assert (HMP : M <> P) by (intro; treat_equalities; Col).
assert (HNCP : ~ collinear C A P)
  by (intro; apply HNCM; apply midpoint_col in HM; apply midpoint_col in HP;
      ColR).
assert (HPA : P <> A) by (intro; subst; Col).
assert (HConga : congruentAngles A C B C A P)
  by (apply cong3_conga; auto; repeat split; Cong; apply l7_13 with M;
      Midpoint).
destruct (inner_pasch D P B A M) as [X [HX1 HX2]]; Between.
assert (HXA : X <> A) by (intro; subst X; apply HNCM; ColR).
assert (HIn : insideAngle P C A D).
  {
  apply l11_25 with P M D; Out.
  repeat split; auto; exists X; split; auto; right; apply bet_out; auto.
  }
split.
- apply l11_30 with C A P C A D;
  [apply inangle__lea|apply conga_sym|apply conga_refl]; auto.
- intro HC.
  assert (HOut : onRay A P D).
    {
    apply conga_os__out with C;
    [apply conga_trans with A C B; [apply conga_sym|]; easy|].
    apply l9_8_1 with B; repeat split; Col.
    - exists M; split;
      [apply midpoint_col in HM; Col|apply midpoint_bet; Midpoint].
    - intro; apply HNC; ColR.
    - exists A; split; Col; Between.
    }
  apply HNCM; apply out_col in HOut; apply midpoint_col in HP; ColR.
Qed.

(** This is exterior angle theorem *)

Lemma l11_41 : forall A B C D,
  ~ collinear A B C ->
  betweenNonStrict B A D ->
  A <> D ->
  lessThanAngles A C B C A D /\ lessThanAngles A B C C A D.
Proof.
intros A B C D HNC HBet HAD.
split; [apply (l11_41_aux A B C D); [exact HNC|exact HBet|exact HAD]|].
destruct (segment_construction C A C A) as [E [HBetCAE HCAEA]].
assert (HLta : lessThanAngles A B C B A E).
{
  apply (l11_41_aux A C B E);
    [intro HCol; apply HNC; apply col_permutation_5; exact HCol
    |exact HBetCAE
    |assert_diffs; auto].
}
assert (HConga1 : congruentAngles B A C C A B).
{
  apply conga_left_comm, conga_refl; assert_diffs; auto.
}
assert (HConga2 : congruentAngles D A C E A B).
{
  apply (l11_13 B A C C A B D E); assert_diffs.
  - exact HConga1.
  - exact HBet.
  - auto.
  - exact HBetCAE.
  - auto.
}
destruct HLta as [HLea HNCong].
split.
- apply (l11_30 A B C B A E A B C C A D);
    [exact HLea|apply conga_refl; assert_diffs; auto|
     apply conga_sym, conga_comm; exact HConga2].
- intro HCong; apply HNCong.
  apply conga_trans with C A D;
    [exact HCong|apply conga_comm; exact HConga2].
Qed.

Lemma not_and_lta : forall A B C D E F,
  ~ (lessThanAngles A B C D E F /\ lessThanAngles D E F A B C).
Proof.
intros A B C D E F [[HLea1 HNC1] [HLea2 HNC2]].
assert (HCong : congruentAngles A B C D E F)
  by (apply lea_asym; [exact HLea1|exact HLea2]).
exact (HNC1 HCong).
Qed.

Lemma conga_preserves_lta : forall A B C D E F A' B' C' D' E' F',
 congruentAngles A B C A' B' C' ->
 congruentAngles D E F D' E' F' ->
 lessThanAngles A B C D E F ->
 lessThanAngles A' B' C' D' E' F'.
Proof.
intros A B C D E F A' B' C' D' E' F' HC1 HC2 [HLea HNC] .
split.
- apply (l11_30 A B C D E F A' B' C' D' E' F');
    [exact HLea|exact HC1|exact HC2].
- intro HCong; apply HNC.
  apply conga_trans with A' B' C'; [exact HC1|].
  apply conga_trans with D' E' F'; [exact HCong|apply conga_sym; exact HC2].
Qed.

Lemma lta_trans : forall A B C A1 B1 C1 A2 B2 C2,
  lessThanAngles A B C A1 B1 C1 ->
  lessThanAngles A1 B1 C1 A2 B2 C2 ->
  lessThanAngles A B C A2 B2 C2.
Proof.
intros A B C A1 B1 C1 A2 B2 C2 HH1 HH2.
assert (HLea1 : lessEqualAngles A B C A1 B1 C1)
  by (destruct HH1 as [H _]; exact H).
assert (HLea2 : lessEqualAngles A1 B1 C1 A2 B2 C2)
  by (destruct HH2 as [H _]; exact H).
split; [apply (lea_trans A B C A1 B1 C1 A2 B2 C2); [exact HLea1|exact HLea2]|].
intro HCong.
assert (HD := lea_distincts A1 B1 C1 A2 B2 C2 HLea2);
  destruct HD as [HA1B1 [HC1B1 _]].
assert (HLta : lessThanAngles A2 B2 C2 A1 B1 C1)
  by (apply (conga_preserves_lta A B C A1 B1 C1 A2 B2 C2 A1 B1 C1);
      [exact HCong|apply conga_refl; [exact HA1B1|exact HC1B1]|exact HH1]).
apply (not_and_lta A1 B1 C1 A2 B2 C2); split; [exact HH2|exact HLta].
Qed.

Lemma obtuse_sym : forall A B C,
  obtuse A B C -> obtuse C B A.
Proof.
intros A B C [A' [B' [C' [HPer HGtA]]]].
exists A', B', C'; split; [exact HPer|apply lta_right_comm; exact HGtA].
Qed.

Lemma acute_sym : forall A B C,
  acute A B C -> acute C B A.
Proof.
intros A B C [A' [B' [C' [HPer HLta]]]].
exists A', B', C'; split; [exact HPer|apply lta_left_comm; exact HLta].
Qed.

Lemma col_obtuse__bet : forall A B C,
  collinear A B C -> obtuse A B C -> betweenNonStrict A B C.
Proof.
intros A B C HCol [X [Y [Z [_ HGtA]]]].
apply (col_lta__bet X Y Z); [exact HCol|exact HGtA].
Qed.

Lemma out__acute : forall A B C,
  onRay B A C -> acute A B C.
Proof.
intros A B C HOut.
assert (HAB : A <> B) by (assert_diffs; easy).
destruct (perp_exists B A B) as [D HPerp]; auto.
exists A, B, D; split; [Perp|split].
- apply l11_31_1; [easy|easy|assert_diffs; easy].
- intro HConga.
  assert (HNCol : ~ collinear A B D)
    by (apply per_not_col; [easy|assert_diffs; easy|Perp]).
  apply HNCol, col_permutation_4, out_col, (l11_21_a A B C); easy.
Qed.

Lemma acute_lea_acute : forall A B C D E F,
  acute D E F -> lessEqualAngles A B C D E F -> acute A B C.
Proof.
intros A B C D E F [A' [B' [C' [HPer HLtA]]]] HLeA.
exists A', B', C'; split; [exact HPer|].
apply (lea123456_lta__lta _ _ _ D E F); assumption.
Qed.

Lemma l11_43_aux : forall A B C,
  A <> B -> A <> C -> (rightAngle B A C \/ obtuse B A C) -> acute A B C.
Proof.
intros A B C HAB HAC HPO.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct HPO as [HPer|HObt]; [exfalso; destruct (l8_9 B A C); Col|].
  apply out__acute, bet_out; [easy|apply col_obtuse__bet; Col].
- destruct (segment_construction B A B A) as [D [HBet HD]].
  assert_diffs.
  destruct (l11_41 A B C D) as [_ HLtA]; Col.
  destruct HPO as [HPer|[A' [B' [C' [HPer HLtA']]]]].
  + exists C, A, D; split; [|easy].
    apply per_col with B; [easy|apply l8_2; easy|Col].
  + apply acute_lea_acute with C A D; [|apply (proj1 HLtA)].
    destruct (lta_distincts A' B' C' B A C HLtA') as [HA'B' [HC'B' _]].
    destruct (segment_construction A' B' A' B') as [A'' [HBet' HA'']].
    assert (HA''B' : A'' <> B') by (intro; treat_equalities; easy).
    exists A'', B', C'.
    split; [apply l8_2, per_col with A'; [easy|apply l8_2; easy|Col]|split].
    * apply lea_left_comm, (l11_36 A' B' C' B A C A'' D); auto.
      apply (proj1 HLtA').
    * intro HConga; destruct HLtA' as [_ HNConga]; apply HNConga.
      apply l11_13 with A'' D; Between; apply conga_sym, conga_left_comm; easy.
Qed.

Lemma l11_43 : forall A B C,
  A <> B -> A <> C -> (rightAngle B A C \/ obtuse B A C) ->
  acute A B C /\ acute A C B.
Proof.
intros A B C HAB HAC [HPer|HObt].
- split;
    [apply (l11_43_aux A B C); [exact HAB|exact HAC|left; exact HPer]|
     apply (l11_43_aux A C B);
       [exact HAC|exact HAB|left; apply l8_2; exact HPer]].
- split;
    [apply (l11_43_aux A B C); [exact HAB|exact HAC|right; exact HObt]|
     apply (l11_43_aux A C B);
       [exact HAC|exact HAB|right; apply obtuse_sym; exact HObt]].
Qed.

(** In an isosceles triangle the two base angles are equal.
    This is Euclid: Book 1, Proposition 5.
 *)

Lemma l11_44_1_a : forall A B C,
  A <> B -> A <> C -> congruent B A B C -> congruentAngles B A C B C A.
Proof.
intros A B C HAB HAC HCong.
destruct (midpoint_existence A C) as [P HP].
assert_diffs.
assert (HCongA : congruentAngles B A P B C P)
  by (apply cong3_conga; auto; repeat split; Cong).
apply l11_10 with B P B P; Out.
Qed.

(** This is Euclid: Book 1, Proposition 18 *)

Lemma l11_44_2_a : forall A B C,
  ~ collinear A B C -> lessThan B A B C -> lessThanAngles B C A B A C.
Proof.
intros A B C HNC [HLe HNCong].
destruct (le_bet B C B A HLe) as [C' [HBet HCong]].
assert_diffs.
assert (HC'B : C' <> B) by (intro; treat_equalities; easy).
assert (HC'C : C' <> C) by (intro; subst; apply HNCong; Cong).
assert (HNC' : ~ collinear C' C A)
  by (intro; apply HNC; apply bet_col in HBet; ColR).
assert (HC'A : C' <> A) by (intro; subst; Col).
apply lta_trans with B A C'.
- destruct (l11_41 C' C A B) as [_ HLt]; Between.
  apply conga_preserves_lta with C' C A A C' B; auto.
  + apply out2__conga; [apply l6_6, bet_out; Between|Out].
  + apply conga_trans with B C' A; [apply conga_pseudo_refl; auto|].
    apply conga_sym, l11_44_1_a; Cong.
- apply inangle__lta; [intro; apply HNC'; Col|].
  repeat split; auto.
  exists C'; split; auto; right; Out.
Qed.

Lemma lta_not_conga : forall A B C D E F,
  lessThanAngles A B C D E F -> ~ congruentAngles A B C D E F.
Proof.
intros A B C D E F HLta HCong.
destruct HLta as [_ HNC].
exact (HNC HCong).
Qed.

Lemma lta__lea : forall A B C D E F,
  lessThanAngles A B C D E F -> lessEqualAngles A B C D E F.
Proof.
intros A B C D E F [HLea _].
exact HLea.
Qed.

Lemma lea__nlta : forall A B C D E F,
  lessEqualAngles A B C D E F -> ~ lessThanAngles D E F A B C.
Proof.
intros A B C D E F HLeA [HLeA' HNConga].
apply HNConga, lea_asym; assumption.
Qed.

(** If the base angles are equal, then the triangle is isosceles *)

Lemma l11_44_1_b : forall A B C,
  ~ collinear A B C -> congruentAngles B A C B C A -> congruent B A B C.
Proof.
intros A B C HNC HCongA.
destruct (or_lt_cong_gt B A B C) as [HLt|[HGt|HCong]].
- exfalso.
  assert (HLta : lessThanAngles B C A B A C)
    by (apply (l11_44_2_a A B C); [exact HNC|exact HLt]).
  exact ((lta_not_conga B C A B A C HLta) (conga_sym B A C B C A HCongA)).
- exfalso; unfold greaterThan in HGt.
  assert (HNCol' : ~ collinear C B A)
    by (intro HCol; apply HNC; apply col_permutation_3; exact HCol).
  assert (HLta : lessThanAngles B A C B C A)
    by (apply (l11_44_2_a C B A); [exact HNCol'|exact HGt]).
  exact ((lta_not_conga B A C B C A HLta) HCongA).
- exact HCong.
Qed.

(** This is Euclid Book I, Proposition 19 *)

Lemma l11_44_2_b : forall A B C,
  lessThanAngles B A C B C A -> lessThan B C B A.
Proof.
intros A B C HLt.
destruct (col_dec A B C) as [HCol|HNC].
- assert (HD := HLt); apply lta_distincts in HD;
    destruct HD as [HBA [HCA _]].
  assert (HBet : betweenNonStrict B C A)
    by (apply (col_lta__bet B A C B C A); [Col|exact HLt]).
  split.
  + apply bet__le1213; exact HBet.
  + intro HCong.
    apply HCA.
    apply (between_cong B A C); [exact HBet|exact HCong].
- assert_diffs.
  destruct (or_lt_cong_gt B A B C) as [HLt2|[HGt|HCong]].
  + exfalso.
    assert (HLta : lessThanAngles B C A B A C)
      by (apply (l11_44_2_a A B C); [exact HNC|exact HLt2]).
    apply (not_and_lta B A C B C A); split; [exact HLt|exact HLta].
  + unfold greaterThan in HGt; exact HGt.
  + exfalso.
    assert (HConga : congruentAngles B A C B C A)
      by (apply (l11_44_1_a A B C); assumption).
    exact ((lta_not_conga B A C B C A HLt) HConga).
Qed.

Lemma l11_44_1 : forall A B C,
  ~ collinear A B C -> (congruentAngles B A C B C A <-> congruent B A B C).
Proof.
intros A B C HNC; assert_diffs.
split; intro; auto using l11_44_1_b, l11_44_1_a.
Qed.

Lemma l11_44_2 : forall A B C,
  ~ collinear A B C -> (lessThanAngles B A C B C A <-> lessThan B C B A).
Proof.
intros A B C HNC; split; intro; auto using l11_44_2_b, l11_44_2_a with col.
Qed.

Lemma l11_44_2bis : forall A B C,
  ~ collinear A B C -> (lessEqualAngles B A C B C A <-> lessEqual B C B A).
Proof.
intros A B C HNC; split; intro HLe.
- apply nlt__le; intro HLt.
  apply (lea__nlta B A C B C A HLe); apply l11_44_2; Col.
- destruct (cong_dec B C B A).
  + apply conga__lea, l11_44_1; Cong.
  + apply lta__lea, l11_44_2; [|split]; assumption.
Qed.

Lemma acute_per__lta : forall A B C D E F,
  acute A B C -> D <> E -> E <> F -> rightAngle D E F ->
  lessThanAngles A B C D E F.
Proof.
intros A B C D E F [G [H [I [HPer2 HLtA]]]] HDE HEF HPer.
destruct (lta_distincts A B C G H I HLtA) as [HAB [HCB [HGH [HIH _]]]].
apply (conga_preserves_lta A B C G H I);
[apply conga_refl; auto|apply l11_16; auto|assumption].
Qed.

Lemma obtuse_per__lta : forall A B C D E F,
  obtuse A B C -> D <> E -> E <> F -> rightAngle D E F ->
  lessThanAngles D E F A B C.
Proof.
intros A B C D E F [G [H [I [HPer2 HLtA]]]] HDE HEF HPer.
destruct (lta_distincts G H I A B C HLtA) as [HGH [HIH [HAB [HCB _]]]].
apply (conga_preserves_lta G H I A B C);
[apply l11_16; auto|apply conga_refl; auto|assumption].
Qed.

Lemma acute_obtuse__lta : forall A B C D E F,
  acute A B C -> obtuse D E F -> lessThanAngles A B C D E F.
Proof.
intros A B C D E F [G [H [I [HPer HLtA]]]] HObt.
apply (lta_trans _ _ _ G H I); auto.
apply lta_distincts in HLtA; spliter.
apply obtuse_per__lta; auto.
Qed.

Lemma l11_46 : forall A B C,
  A <> B -> B <> C -> (rightAngle A B C \/ obtuse A B C) ->
  lessThan B A A C /\ lessThan B C A C.
Proof.
intros A B C HAB HBC HPO.
assert (HLtA : forall X Y Z, acute X Y Z -> lessThanAngles X Y Z A B C).
  {
  intros X Y Z HAc; destruct HPO as [HPer|HObt];
  [apply acute_per__lta|apply acute_obtuse__lta]; auto.
  }
destruct (l11_43 B A C) as [HAcA HAcC]; auto.
split.
- apply lt_left_comm, l11_44_2_b, HLtA, acute_sym, HAcC.
- apply lt_comm, l11_44_2_b, lta_right_comm, HLtA, acute_sym, HAcA.
Qed.

Lemma l11_47 : forall A B C H,
  rightAngle A C B -> perpendicularAt H C H A B ->
  betweenNonStrict A H B /\ A <> H /\ B <> H.
Proof.
intros A B C H HPer HPerp.
destruct HPerp as [HCH [HAB [_ [HCol HPer']]]].
assert (HNC : ~ collinear A C B).
  {
  intro HC; destruct (l8_9 A C B HPer HC); subst C;
  apply HCH, l8_8, HPer'; Col.
  }
assert (HAC : A <> C) by (intro; subst; apply HNC; Col).
assert (HBC : B <> C) by (intro; subst; apply HNC; Col).
assert (HPerA : rightAngle A H C) by (apply l8_2, HPer'; Col).
assert (HPerB : rightAngle B H C) by (apply l8_2, HPer'; Col).
assert (HAH : A <> H)
  by (intro; subst H; apply HAC, (l8_7 B); [|apply l8_2]; assumption).
assert (HBH : B <> H) by (intro; subst H; apply HBC, (l8_7 A); assumption).
destruct (l11_46 A H C) as [HLt1 _]; auto.
destruct (l11_46 A C B) as [HLt2 HLt3]; auto.
destruct (l11_46 B H C) as [HLt4 _]; auto.
split; [|split; assumption].
apply l5_12_b; [Col|apply (le_transitivity A H A C)
               |apply (le_transitivity H B B C)];
[apply le_left_comm, lt__le, HLt1|apply le_left_comm, lt__le, HLt2
|apply lt__le, HLt4|apply le_left_comm, lt__le, HLt3].
Qed.

(** This is SAS congruence. *)

Lemma l11_49 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> congruent B A B' A' ->
  congruent B C B' C' ->
  congruent A C A' C' /\
  (A <> C -> congruentAngles B A C B' A' C' /\ congruentAngles B C A B' C' A').
Proof.
intros A B C A' B' C' HConga HCA HCC.
assert (HCong : congruent A C A' C')
  by (apply (cong2_conga_cong A B C A' B' C'); Cong).
split; [assumption|intro HAC].
destruct HConga as [HAB [HCB _]].
split; apply cong3_conga; auto; repeat split; Cong.
Qed.

(** This is ASA congruence. *)

Lemma l11_50_1  : forall A B C A' B' C',
  ~ collinear A B C ->
  congruentAngles B A C B' A' C' -> congruentAngles A B C A' B' C' ->
  congruent A B A' B' ->
  congruent A C A' C' /\ congruent B C B' C' /\ congruentAngles A C B A' C' B'.
Proof.
intros A B C A' B' C' HNC HCA HCB HAB.
assert (HD : A <> B /\ C <> B /\ A' <> B' /\ C' <> B')
  by (unfold congruentAngles in HCB; spliter; repeat split; auto).
destruct HD as [HAB0 [HCB0 [HA'B' HC'B']]].
assert_diffs.
assert (HNC' : ~ collinear A' B' C')
  by (apply ncol_conga_ncol with A B C; auto).
destruct (segment_construction_3 B' C' B C) as [C'' [HOut HC'']]; auto.
assert (HCB' : congruentAngles A B C A' B' C'')
  by (apply l11_10 with A C A' C'; Out).
destruct (l11_49 A B C A' B' C'' HCB') as [HCong [HConga1 HConga2]]; Cong.
assert (HOut' : onRay A' C' C'').
  {
  apply conga_os__out with B';
  [apply conga_trans with B A C; [apply conga_sym|]; auto|].
  apply out_one_side; [left; Col|auto].
  }
assert (HCol1 : collinear A' C' C'') by (apply out_col in HOut'; Col).
assert (HCol2 : collinear B' C' C'') by (apply out_col in HOut; Col).
assert (HEq : C'' = C') by (apply l6_21 with A' C' B' C'; Col).
subst C''; split; [Cong|split; [Cong|apply conga_comm; auto]].
Qed.

(** This is AAS congruence. *)

Lemma l11_50_2  : forall A B C A' B' C',
  ~ collinear A B C ->
  congruentAngles B C A B' C' A' -> congruentAngles A B C A' B' C' ->
  congruent A B A' B' ->
  congruent A C A' C' /\ congruent B C B' C' /\ congruentAngles C A B C' A' B'.
Proof.
intros A B C A' B' C' HNC HCA HCB HAB.
assert (HD : A <> B /\ C <> B /\ A' <> B' /\ C' <> B')
  by (unfold congruentAngles in HCB; spliter; repeat split; easy).
destruct HD as [HAB0 [HCB0 [HA'B' HC'B']]].
assert_diffs.
assert (HNC' : ~ collinear A' B' C')
  by (apply ncol_conga_ncol with A B C; easy).
destruct (segment_construction_3 B' C' B C) as [C'' [HOut HC'']]; auto.
assert (HCB' : congruentAngles A B C A' B' C'')
  by (apply l11_10 with A C A' C'; Out).
destruct (l11_49 A B C A' B' C'' HCB') as [HCong [HConga1 HConga2]]; Cong.
assert (HConga3 : congruentAngles B' C' A' B' C'' A')
  by (apply conga_trans with B C A; [apply conga_sym|]; easy).
destruct (eq_dec_points C'' C') as [|HC''C'].
- subst C''; split; [Cong|split; [Cong|apply conga_comm; easy]].
- exfalso.
  assert (HNC'' : ~ collinear C' C'' A')
    by (intro; apply HNC'; apply out_col in HOut; ColR).
  assert (HC''B' : C'' <> B') by (assert_diffs; easy).
  destruct HOut as [_ [_ [HBet|HBet]]].
  + destruct (l11_41 C' C'' A' B') as [_ HLt]; Between; Col.
    apply (lta_not_conga B' C'' A' B' C' A'); [|apply conga_sym; easy].
    apply conga_preserves_lta with C' C'' A' A' C' B'; [| |easy];
    assert_diffs;
    [apply out2__conga; [apply l6_6, bet_out; Between|Out]
    |apply conga_pseudo_refl; auto].
  + destruct (l11_41 C'' C' A' B') as [_ HLt]; Between; Col.
    apply (lta_not_conga B' C' A' B' C'' A'); [|easy].
    apply conga_preserves_lta with C'' C' A' A' C'' B'; [| |easy];
    assert_diffs;
    [apply out2__conga; [apply l6_6, bet_out; Between|Out]
    |apply conga_pseudo_refl; auto].
Qed.

(** This is SSS congruence. *)

Lemma l11_51 : forall A B C A' B' C',
  A <> B -> A <> C -> B <> C ->
  congruent A B A' B' -> congruent A C A' C' -> congruent B C B' C' ->
  congruentAngles B A C B' A' C' /\ congruentAngles A B C A' B' C' /\
  congruentAngles B C A B' C' A'.
Proof.
intros A B C A' B' C' HAB HAC HBC HCAB HCAC HCBC.
split; [|split]; apply cong3_conga; auto; repeat split; Cong.
Qed.

Lemma conga_distinct : forall A B C D E F,
  congruentAngles A B C D E F ->
  congruentAngles A B C D E F /\ A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F HConga.
split; [assumption|].
unfold congruentAngles in HConga; spliter; repeat split; assumption.
Qed.

(** This is SSA congruence with a restriction *)

Lemma l11_52_aux : forall A1 A2 B C,
  betweenNonStrict B A1 A2 -> A1 <> A2 -> B <> A1 -> congruent C A1 C A2 ->
  lessThan C A1 C B.
Proof.
intros A1 A2 B C HBet HA12 HBA1 HCong.
destruct (col_dec A1 C A2) as [HCol|HNCol].
- destruct (l7_20 C A1 A2) as [|HM]; Col; [contradiction|].
  apply lt_comm, bet__lt2313; auto.
  apply between_inner_transitivity with A2; Between.
- assert (HNCol' : ~ collinear A1 B C) by (intro; apply HNCol; ColR).
  assert_diffs.
  destruct (l11_41 A1 B C A2 HNCol' HBet HA12) as [_ HLtA].
  apply cong2_lt__lt with C A2 C B; Cong.
  apply l11_44_2_b, conga_preserves_lta with A1 B C C A1 A2; auto.
  + apply conga_left_comm, out2__conga; [Out|apply l6_6, bet_out; auto].
  + apply conga_trans with C A2 A1; [apply l11_44_1_a; auto|].
    apply out2__conga; [Out|apply l6_6, bet_out; Between].
Qed.

Lemma l11_52 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> congruent A C A' C' ->
  congruent B C B' C' -> lessEqual B C A C ->
  congruent B A B' A' /\ congruentAngles B A C B' A' C' /\
  congruentAngles B C A B' C' A'.
Proof.
intros A B C A' B' C' HConga HCongAC HCongBC HLe.
destruct (conga_distinct A B C A' B' C' HConga)
as [_ [HAB [HCB [HA'B' HC'B']]]].
assert_diffs.
assert (HBA : congruent B A B' A').
  {
  destruct (segment_construction_3 B' A' B A) as [A'' [HOut HCong]]; auto.
  assert (HCong' : congruent A C A'' C')
    by (apply cong2_conga_cong with B B'; Cong;
        apply l11_10 with A C A' C'; Out).
  destruct (eq_dec_points A'' A') as [|HA''A']; [subst; Cong|exfalso].
  apply (le__nlt B C A C HLe), cong2_lt__lt with C' A' C' B'; Cong.
  destruct HOut as [_ [_ [HBet|HBet]]].
  - apply l11_52_aux with A''; auto; apply cong_transitivity with A C; Cong.
  - apply cong2_lt__lt with C' A'' C' B';
    [|apply cong_transitivity with A C|]; Cong.
    apply l11_52_aux with A'; auto; [intro; treat_equalities; auto|].
    apply cong_transitivity with A C; Cong.
  }
destruct (l11_49 A B C A' B' C' HConga HBA HCongBC) as [_ HCongA].
split; auto.
Qed.

Lemma l11_53 : forall A B C D,
  rightAngle D C B -> C <> D -> A <> B -> B <> C -> betweenNonStrict A B C ->
  lessThanAngles C A D C B D /\ lessThan B D A D.
Proof.
intros A B C D HPer HCD HAB HBC HBet.
assert (HNCol : ~ collinear A B D).
  {
  intro HCol; assert (HCol' : collinear D C B) by (apply bet_col in HBet; ColR).
  destruct (l8_9 D C B HPer HCol'); auto.
  }
split.
- destruct (l11_41 B A D C) as [_ HLt]; Col.
  apply conga_preserves_lta with B A D D B C; [| |easy]; assert_diffs;
  [apply out2__conga; [apply l6_6, bet_out|apply out_trivial]; auto
  |apply conga_pseudo_refl; auto].
- destruct (l11_43 C D B) as [_ [X [Y [Z [HPer' HLt']]]]]; auto.
  destruct (lta_distincts C B D X Y Z HLt') as [_ [_ [HXY [HZY _]]]].
  destruct (segment_construction X Y X Y) as [X' [HBet' HX']].
  assert (HX'Y : X' <> Y) by (intro; treat_equalities; easy).
  apply (l11_46 A B D); [easy|assert_diffs; easy|right].
  exists X', Y, Z; split; [|split].
  + apply l8_2, per_col with X; [easy|apply l8_2; easy|Col].
  + apply (proj1 (l11_36 C B D X Y Z A X' (not_eq_sym HBC) HAB HXY HX'Y
    (between_symmetry _ _ _ HBet) HBet')), (proj1 HLt').
  + intro HConga; apply (lta_not_conga C B D X Y Z HLt'), conga_sym.
    apply l11_13 with X' A; Between.
Qed.

Lemma symmetry_preserves_conga :
 forall A B C A' B' C' M, A <> B -> C <> B ->
  midpoint M A A' ->
  midpoint M B B' ->
  midpoint M C C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' M HAB HCB HMA HMB HMC.
apply cong3_conga; auto; repeat split; apply (l7_13 M); Midpoint.
Qed.

Lemma l11_57 : forall A B C A' B' C',
  sameSide A A' B B' -> rightAngle B A A' -> rightAngle B' A' A ->
  sameSide A A' C C' -> rightAngle C A A' -> rightAngle C' A' A ->
  congruentAngles B A C B' A' C'.
Proof.
intros A B C A' B' C' HOSB HPer1 HPer2 HOSC HPer3 HPer4.
destruct (midpoint_existence A A') as [M HM].
assert (Haux : forall X X' X'', sameSide A A' X X' -> rightAngle X A A' ->
        rightAngle X' A' A ->
                 midpoint M X X'' ->
                   ~ collinear X'' A A' /\ betweenNonStrict X'' A' X').
  {
  intros X X' X'' HOS HPer HPer' HX''.
  assert (HNColX := one_side_not_col123 A A' X X' HOS).
  assert (HNColX'' : ~ collinear X'' A A').
    {
    assert (HXM : X <> M) by (intro; subst; apply HNColX; Col).
    intro; apply HNColX; ColR.
    }
  split; [assumption|].
  assert (HCol : collinear X' X'' A').
    {
    assert_diffs; apply (cop_per2__col A); auto.
    - apply coplanar_perm_3, coplanar_trans_1 with X; [Col|Cop|].
      exists M; right; right; split; Col.
    - apply midpoint_preserves_per with X A A' M; Midpoint.
    }
  apply col_two_sides_bet with A; Col.
  apply invert_two_sides, l9_2, l9_8_2 with X; trivial.
  repeat split; Col.
  exists M; split; [Col|Between].
  }
destruct (symmetric_point_construction B M) as [B'' HB''].
destruct (symmetric_point_construction C M) as [C'' HC''].
destruct (Haux B B' B'') as [HNColB'' HBetB]; trivial.
destruct (Haux C C' C'') as [HNColC'' HBetC]; trivial.
assert (HNColB := one_side_not_col123 A A' B B' HOSB).
assert (HNColC := one_side_not_col123 A A' C C' HOSC).
apply conga_trans with B'' A' C'';
[assert_diffs; apply symmetry_preserves_conga with M; auto|].
apply one_side_not_col124 in HOSB.
apply one_side_not_col124 in HOSC.
assert_diffs; apply l11_14; auto.
Qed.

Lemma cop3_orth_at__orth_at : forall A B C D E F U V X,
  ~ collinear D E F -> Coplanar A B C D -> Coplanar A B C E ->
  Coplanar A B C F ->
  Orth_at X A B C U V ->
  Orth_at X D E F U V.
Proof.
intros A B C D E F U V X HNCol HD HE HF [HNCol1 [HUV [HX1 [HX2 HX3]]]].
assert (HCop : forall M, Coplanar A B C M -> Coplanar D E F M)
  by (intros; apply coplanar_pseudo_trans with A B C; assumption).
repeat split; auto.
intros P Q HP HQ; apply HX3; [|assumption].
apply coplanar_pseudo_trans with D E F; auto; apply HCop; Cop.
Qed.

Lemma orth_at_distincts : forall A B C U V X,
  Orth_at X A B C U V -> A <> B /\ B <> C /\ A <> C /\ U <> V.
Proof.
intros A B C U V X [HNCol [HUV _]]; assert_diffs; repeat split; auto.
Qed.

Lemma orth_distincts : forall A B C U V,
  Orth A B C U V ->
  A <> B /\ B <> C /\ A <> C /\ U <> V.
Proof.
  intros A B C U V [X HX].
  apply orth_at_distincts with X, HX.
Qed.

Lemma col_cop_orth__orth_at : forall A B C U V X,
  Orth A B C U V -> Coplanar A B C X -> collinear U V X -> Orth_at X A B C U V.
Proof.
intros A B C U V X [Y [HNCol [HUV [HY1 [HY2 HY3]]]]] HX1 HX2.
repeat split; trivial.
replace X with Y; [assumption|apply eq_sym, l8_8; auto].
Qed.

Lemma l11_60_aux : forall A B C D P Q,
  ~ collinear A B C ->
  congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  Coplanar A B C D ->
  congruent D P D Q.
Proof.
intros A B C D P Q HNCol HA HB HC HCop.
destruct HCop as [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]].
- apply l4_17 with C X; Col; [intro; subst; apply HNCol; Col|].
  apply l4_17 with A B; assert_diffs; auto.
- apply l4_17 with B X; Col; [intro; subst; apply HNCol; Col|].
  apply l4_17 with A C; assert_diffs; auto.
- apply l4_17 with A X; Col; [intro; subst; apply HNCol; Col|].
  apply l4_17 with B C; assert_diffs; auto.
Qed.

Lemma l11_60 : forall A B C D E P,
  ~ collinear A B C ->
  rightAngle A D P -> rightAngle B D P -> rightAngle C D P ->
  Coplanar A B C E ->
  rightAngle E D P.
Proof.
intros A B C D E P HNCol HPerA HPerB HPerC HCop.
destruct (eq_dec_points D P); [subst; apply l8_5|].
destruct (symmetric_point_construction P D) as [P' HP'].
exists P'; split; auto.
apply (l11_60_aux A B C); [|apply per_double_cong with D..|]; assumption.
Qed.

Lemma l11_60_bis : forall A B C D P,
  ~ collinear A B C -> D <> P ->
  Coplanar A B C D -> rightAngle A D P -> rightAngle B D P ->
  rightAngle C D P ->
  Orth_at D A B C D P.
Proof.
  intros A B C D P HNCol HDP HD HA HB HC.
  repeat split; Col.
  intros E Q HE HQ.
  apply per_col with P; auto.
  apply (l11_60 A B C); assumption.
Qed.

Lemma l11_61 : forall A B C A' B' C',
  A <> A' -> A <> B -> A <> C ->
  Coplanar A A' B B' -> rightAngle B A A' -> rightAngle B' A' A ->
  Coplanar A A' C C' -> rightAngle C A A' ->
  rightAngle B A C -> rightAngle B' A' C'.
Proof.
intros A B C A' B' C' HAA' HAB HAC HCopB HPerB HPerB' HCopC HPerC HPer.
assert (HNColC : ~ collinear C A A') by (apply per_not_col; auto).
destruct (l10_15 A A' A' C) as [C'' [HPerp HOS]]; Col.
apply l8_2, (l11_60 A' A C'');
[apply one_side_not_col124 with C; Side|Perp..|
|apply coplanar_trans_1 with C; Col; Cop].
apply l8_2.
assert (Haux : forall B0, sameSide A A' B B0 -> rightAngle B0 A' A ->
        rightAngle B0 A' C'')
  by (intros B0 HOS0 HPer0; apply (l11_17 B A C); trivial; apply l11_57; Perp).
destruct (eq_dec_points B' A') as [|HB'A']; [subst; Perp|].
assert (HNCol : ~ collinear B' A' A) by (apply per_not_col; auto).
destruct (cop__one_or_two_sides A A' B B') as [HTS|HOSB]; Col;
[apply per_not_col; auto|].
destruct (segment_construction B' A' A' B') as [B'' [HBet HCong]].
assert (HA'B'' : A' <> B'') by (intro; treat_equalities; easy).
apply l8_2, per_col with B''; Col.
apply l8_2, Haux; [|apply l8_2, per_col with B'; Perp; Col].
exists B'; split; trivial.
repeat split; Col; [intro; apply HNCol; ColR|].
exists A'; split; Col; Between.
Qed.

Lemma l11_61_bis : forall A B C D E P Q,
  Orth_at D A B C D P -> perpendicular D E E Q -> Coplanar A B C E ->
  Coplanar D E P Q ->
  Orth_at E A B C E Q.
Proof.
intros A B C D E P Q [HNCol [HDP [HD [_ HOrth]]]] HPerp HE HCop.
assert (HDE : D <> E) by (assert_diffs; easy).
assert (HEQ : E <> Q) by (assert_diffs; easy).
repeat split; Col.
assert (Haux : forall M, Coplanar A B C M -> rightAngle M E Q).
  {
  intros M HM.
  assert (HD' : exists D', perpendicular D E D' D /\ Coplanar A B C D').
    {
    destruct (ex_ncol_cop A B C D E) as [F [HF1 HF2]]; auto.
    destruct (ex_perp_cop D E D F) as [D' [HD'1 HD'2]]; auto.
    exists D'; split; auto.
    apply coplanar_pseudo_trans with D E F; trivial;
    apply coplanar_pseudo_trans with A B C; Cop.
    }
  destruct HD' as [D' [HPerp' HCop']].
  assert (HDD' : D <> D') by (assert_diffs; easy).
  apply l8_2, (l11_61 D P D'); auto;
  [apply l8_2; Col|Perp|apply coplanar_pseudo_trans with A B C; assumption
  |Perp|apply l8_2; Col].
  }
intros; apply per_col with Q; Cop.
Qed.

Lemma l11_62_unicity : forall A B C D D' P,
  Coplanar A B C D -> Coplanar A B C D' ->
  (forall E, Coplanar A B C E -> rightAngle E D P) ->
  (forall E, Coplanar A B C E -> rightAngle E D' P) ->
  D = D'.
Proof.
  intros A B C D D' P HCop HCop' HD HD'.
  apply l8_7 with P; Perp.
Qed.

Lemma l11_62_unicity_bis : forall A B C U X Y,
  Orth_at X A B C X U -> Orth_at Y A B C Y U -> X = Y.
Proof.
intros A B C U X Y [HNCol [HXU [HX1 [HX2 HX3]]]] [_ [HYU [HY1 [HY2 HY3]]]].
apply l11_62_unicity with A B C U; trivial; intros; Col.
Qed.

Lemma orth_at2__eq : forall A B C U V X Y,
  Orth_at X A B C U V -> Orth_at Y A B C U V -> X = Y.
Proof.
intros A B C U V X Y [HNCol [HUV [HX1 [HX2 HX3]]]] [_ [_ [HY1 [HY2 HY3]]]].
apply l11_62_unicity with A B C U; trivial; intros; Col.
Qed.

Lemma col_cop_orth_at__eq : forall A B C U V X Y,
  Orth_at X A B C U V -> Coplanar A B C Y -> collinear U V Y -> X = Y.
Proof.
  intros A B C U V X Y HOrth HCop HCol.
  apply (orth_at2__eq A B C U V); [assumption|].
  apply col_cop_orth__orth_at; [exists X|..]; assumption.
Qed.

Lemma l11_62_existence : forall A B C P, exists D,
  Coplanar A B C D /\ forall E, Coplanar A B C E -> rightAngle E D P.
Proof.
intros A B C P.
destruct (cop_dec A B C P) as [|HNCop];
[exists P; split; [assumption|intros; Perp]|].
assert (HNCol : ~ collinear A B C) by (apply ncop__ncol with P, HNCop).
destruct (l8_18_existence A B P) as [D0 [HCol0 HPerp0]];
[intro; apply HNCop; exists P; left; split; Col|].
assert (HCop0 : Coplanar A B C D0) by (exists D0; left; split; Col).
assert (HAB : A <> B) by (assert_diffs; easy).
destruct (ex_perp_cop A B D0 C) as [D1 [HPerp1 HCop1]]; auto.
destruct (perp_not_col2 A B D1 D0 HPerp1) as [HNCol1|]; [|exfalso; Col].
assert (Haux : forall D, collinear D0 D1 D -> Coplanar A B C D).
  {
  intros D HD.
  apply coplanar_trans_1 with D1; [Col|Cop|].
  assert_diffs; apply coplanar_perm_12, col_cop__cop with D0; Col; Cop.
  }
destruct (diff_col_ex3 A B D0 HCol0) as [A0 [HA0A [HA0B [HA0D0 HColA0]]]].
assert (HCopA : Coplanar A B C A0) by (exists A0; left; split; Col).
assert (HPerA0 : rightAngle P D0 A0) by (destruct (l8_16_1 A B P A0 D0); auto).
destruct (per_dec P D0 D1) as [|HNPer].
- exists D0; split; Col.
  intros E HE.
  apply l11_60 with A0 D1 D0; Perp; [intro; apply HNCol1; ColR|].
  apply coplanar_pseudo_trans with A B C; trivial.
- destruct (l8_18_existence D0 D1 P) as [D [HColD HPerpD]]; Col;
  [intro Habs; apply HNCop, Haux, Habs|].
  exists D; split; auto.
  intros E HE.
  assert (HDD0 : D <> D0) by (intro; subst; apply HNPer; Perp).
  assert (HPer : rightAngle D0 D P)
    by (apply perp_per_1, perp_left_comm, perp_col with D1; auto).
  assert (HPer1 : rightAngle D D0 A0)
    by (assert_diffs; apply l8_2, per_col with D1; auto;
        destruct (l8_16_1 A B D1 A0 D0); Perp).
  apply l11_60 with D0 A0 D; Perp; [apply per_not_col in HPer1; Col|..].
  + destruct (symmetric_point_construction A0 D) as [A0' HA0'].
    apply l8_2; exists A0'; split; trivial.
    destruct (symmetric_point_construction D0 D) as [D0' HD0'].
    apply l10_12 with D0 D0';
    [..|apply per_double_cong with D|apply cong_symmetry, l7_13 with D]; Perp.
    destruct (symmetric_point_construction P D) as [P' HP'].
    apply midpoint_preserves_per with P' D0 A0 D; Midpoint.
    apply l11_60 with P D D0; Perp; [|exists P'; left; split; Col].
    intro; apply HNCop, coplanar_trans_1 with D1; Col; [Cop|].
    exists D0; right; right; split; ColR.
  + apply coplanar_pseudo_trans with A B C; trivial.
    apply coplanar_trans_1 with D1; Col; [Cop|].
    exists D0; right; right; split; Col.
Qed.

Lemma l11_62_existence_bis : forall A B C P,
  ~ Coplanar A B C P ->
  exists X, Orth_at X A B C X P.
Proof.
intros A B C P HNCop.
destruct (l11_62_existence A B C P) as [X [HCop HX]].
assert (HXP : X <> P) by (intro; subst; apply (HNCop HCop)).
exists X; repeat split; Col; [apply ncop__ncol with P, HNCop|].
intros D Q HD HQ.
apply per_col with P; auto.
Qed.

Lemma l11_63_aux : forall A B C D E P,
  Coplanar A B C D -> D <> E -> Orth_at E A B C E P ->
  exists Q, sameSide D E P Q /\ Orth A B C D Q.
Proof.
intros A B C D E P HD HDE HOrth.
assert (H' := HOrth); destruct H' as [HNCol [HEP [HE1 [_ HE2]]]].
assert (HNCop : ~ Coplanar A B C P)
  by (intro; apply HEP, (col_cop_orth_at__eq A B C E P); Col).
destruct (l10_15 D E D P) as [Q [HQ1 HQ2]]; Col;
[intro; apply HNCop, col_cop2__cop with D E; auto|].
exists Q; split; [assumption|].
destruct (ex_ncol_cop A B C D E HDE) as [F [HF1 HF2]].
destruct (ex_perp_cop D E D F) as [D' [HD'1 HD'2]]; auto.
assert (HNCol' : ~ collinear D' D E) by (assert_diffs; apply per_not_col; Perp).
assert (HCopA : Coplanar D E F A)
  by (apply coplanar_pseudo_trans with A B C; Cop).
assert (HCopB : Coplanar D E F B)
  by (apply coplanar_pseudo_trans with A B C; Cop).
assert (HCopC : Coplanar D E F C)
  by (apply coplanar_pseudo_trans with A B C; Cop).
exists D.
apply (cop3_orth_at__orth_at D' D E);
[assumption|apply coplanar_pseudo_trans with D E F; Cop..|].
assert (HDQ : D <> Q) by (assert_diffs; easy).
apply l11_60_bis; Cop; [|Perp..].
destruct (ex_perp_cop D E E F) as [E' [HE'1 HE'2]]; auto.
assert (HEE' : E <> E') by (assert_diffs; easy).
apply (l11_61 E E' P); Perp.
- apply coplanar_trans_1 with F; Col; Cop.
- apply os__coplanar in HQ2; Cop.
- apply l8_2, HE2; Col.
- apply HE2; Col; apply coplanar_pseudo_trans with D E F; assumption.
Qed.

Lemma l11_63_existence : forall A B C D P,
  Coplanar A B C D -> ~ Coplanar A B C P ->
  exists Q, Orth A B C D Q.
Proof.
intros A B C D P HCop HNCop.
destruct (l11_62_existence_bis A B C P HNCop) as [E HE].
destruct (eq_dec_points D E); [exists P, D; subst; assumption|].
destruct (l11_63_aux A B C D E P) as [Q [_ HQ]]; auto.
exists Q; assumption.
Qed.

Lemma ts2__inangle : forall A B C P,
  oppositeSides A C B P -> oppositeSides B P A C ->
  insideAngle P A B C.
Proof.
intros A B C P HTS1 HTS2.
destruct (ts2__ex_bet2 A B C P) as [X [HBet1 HBet2]]; trivial.
destruct (ts_distincts B P A C HTS2) as [HBP [HBA [HBC [HPA [HPC HAC]]]]].
repeat split; auto.
exists X; split; trivial.
right; apply bet_out; auto.
intro; subst X; apply (two_sides_not_col A C B P HTS1); Col.
Qed.

Lemma os_ts__inangle : forall A B C P,
  oppositeSides B P A C -> sameSide B A C P -> insideAngle P A B C.
Proof.
intros A B C P HTS HOS.
assert (HNCol : ~ collinear A B P) by (destruct HTS as [HNC _]; Col).
assert (HNCol' : ~ collinear B A C)
  by (apply (one_side_not_col123 _ _ _ P); auto).
destruct (symmetric_point_construction P B) as [P' HP'].
assert (HBP' : B <> P') by (assert_diffs; easy).
assert (HNCol'' : ~ collinear B A P') by (intro; apply HNCol; ColR).
destruct (two_sides_in_angle A B C P P') as [|HIn]; Between.
exfalso.
apply in_angle_one_side in HIn; Col.
apply l9_9_bis in HIn.
apply HIn, invert_two_sides, l9_2, (l9_8_2 _ _ P); Side.
repeat split; Col; exists B; split; Col; Between.
Qed.

Lemma os2__inangle : forall A B C P,
  sameSide B A C P -> sameSide B C A P -> insideAngle P A B C.
Proof.
intros A B C P HOS1 HOS2.
apply os_ts__inangle; [apply l9_31; Side|assumption].
Qed.

Lemma lea_total : forall A B C D E F,
  A <> B -> B <> C -> D <> E -> E <> F ->
  lessEqualAngles A B C D E F \/ lessEqualAngles D E F A B C.
Proof.
intros A B C D E F HAB HBC HDE HEF.
destruct (col_dec A B C) as [HC|HNC].
- destruct (out_dec B A C) as [HO|HNO].
  + left; apply l11_31_1; [exact HO|exact HDE|auto].
  + right; apply l11_31_2; [exact HDE|auto|exact HAB|auto|].
    apply not_out_bet; assumption.
- destruct (col_dec D E F) as [HC'|HNC'].
  + destruct (out_dec E D F) as [HO|HNO].
    * right; apply l11_31_1; [exact HO|exact HAB|auto].
    * left; apply l11_31_2; [exact HAB|auto|exact HDE|auto|].
      apply not_out_bet; assumption.
  + destruct (angle_construction_1 D E F A B C HNC' HNC)
      as [P [HCA HOS]].
    destruct (col_dec B C P) as [HCP|HNCP].
    * assert (HO : onRay B C P)
        by (apply (col_one_side_out B A C P HCP), invert_one_side,
                  one_side_symmetry, HOS).
      right; apply conga__lea, (l11_10 D E F A B P);
      [exact HCA|apply out_trivial; auto|apply out_trivial; auto
      |apply out_trivial; auto|exact HO].
    * assert (HCop : Coplanar B C A P)
        by (apply os__coplanar in HOS; Cop).
      destruct (cop__one_or_two_sides B C A P HCop) as [HTS|HOS'];
      [Col|Col| |].
      -- left; apply l11_29_b; exists P; split; [|apply conga_sym, HCA].
         apply os_ts__inangle; [exact HTS|apply invert_one_side, HOS].
      -- right; exists P; split; [|exact HCA].
         apply os2__inangle; [|exact HOS'].
         apply invert_one_side, one_side_symmetry, HOS.
Qed.

Lemma suppa_distincts : forall A B C D E F,
  supplementary A B C D E F ->
  A <> B /\ B <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F [HAB [A' [HBet HConga]]].
apply conga_distinct in HConga; spliter.
repeat split; auto.
Qed.

(** * Congruence and similarity of triangles

    The cases of congruence of triangles, stated with [congruentTriangles]
    (the three sides are congruent) and [similarTriangles] (the three angles
    are congruent). *)

Lemma similar_refl : forall A B C, A <> B -> B <> C -> A <> C ->
  similarTriangles A B C A B C.
Proof. intros A B C HAB HBC HAC; split; [|split]; apply conga_refl; auto. Qed.

Lemma similar_sym : forall A B C A' B' C',
  similarTriangles A B C A' B' C' -> similarTriangles A' B' C' A B C.
Proof.
intros A B C A' B' C' [H1 [H2 H3]]; split; [|split];
apply conga_sym; assumption.
Qed.

Lemma similar_trans : forall A B C A' B' C' A'' B'' C'',
  similarTriangles A B C A' B' C' -> similarTriangles A' B' C' A'' B'' C'' ->
  similarTriangles A B C A'' B'' C''.
Proof.
intros A B C A' B' C' A'' B'' C'' [H1 [H2 H3]] [H1' [H2' H3']].
split; [|split];
[apply conga_trans with A' B' C'|apply conga_trans with B' C' A'|
               apply conga_trans with C' A' B']; assumption.
Qed.

Lemma similar_perm_231 : forall A B C A' B' C',
  similarTriangles A B C A' B' C' -> similarTriangles B C A B' C' A'.
Proof. intros A B C A' B' C' [H1 [H2 H3]]; split; [|split]; assumption. Qed.

Lemma similar_perm_132 : forall A B C A' B' C',
  similarTriangles A B C A' B' C' -> similarTriangles A C B A' C' B'.
Proof.
intros A B C A' B' C' [H1 [H2 H3]]; split; [|split];
apply conga_comm; assumption.
Qed.

(** SSS: triangles with congruent sides have congruent angles. *)

Lemma cong3__similar : forall A B C A' B' C', A <> B -> A <> C -> B <> C ->
  congruentTriangles A B C A' B' C' -> similarTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HAB HAC HBC [HCong1 [HCong2 HCong3]].
destruct (l11_51 A B C A' B' C') as [HConga1 [HConga2 HConga3]]; auto.
split; [|split]; [..|apply conga_comm]; assumption.
Qed.

(** SAS *)

Lemma conga_cong2__cong3 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' -> congruent B A B' A' ->
  congruent B C B' C' ->
  congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HConga HCong1 HCong2.
destruct (l11_49 A B C A' B' C') as [HCong3 _]; auto.
repeat split; Cong.
Qed.

(** ASA *)

Lemma conga2_cong__cong3 : forall A B C A' B' C', ~ collinear A B C ->
  congruentAngles B A C B' A' C' -> congruentAngles A B C A' B' C' ->
  congruent A B A' B' ->
  congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNCol HConga1 HConga2 HCong.
destruct (l11_50_1 A B C A' B' C') as [HCong1 [HCong2 _]]; auto.
repeat split; assumption.
Qed.

(** AAS *)

Lemma conga2_cong__cong3_bis : forall A B C A' B' C', ~ collinear A B C ->
  congruentAngles B C A B' C' A' -> congruentAngles A B C A' B' C' ->
  congruent A B A' B' ->
  congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNCol HConga1 HConga2 HCong.
destruct (l11_50_2 A B C A' B' C') as [HCong1 [HCong2 _]]; auto.
repeat split; assumption.
Qed.

(** Similar triangles with a pair of congruent corresponding sides are
    congruent. *)

Lemma cong_conga3_cong3 :
 forall A B C A' B' C',
 ~ collinear A B C ->
 congruent A B A' B' ->
 similarTriangles A B C A' B' C' ->
 congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNCol HCong [HConga1 [HConga2 _]].
apply conga2_cong__cong3_bis; assumption.
Qed.

End T11.

Ltac not_exist_hyp4 A B C D E F G H :=
  first [not_exist_hyp_comm A B|not_exist_hyp_comm C D
        |not_exist_hyp_comm E F|not_exist_hyp_comm G H].

Ltac not_exist_hyp5 A B C D E F G H I J :=
  first [not_exist_hyp_comm A B|not_exist_hyp_comm C D
        |not_exist_hyp_comm E F|not_exist_hyp_comm G H
        |not_exist_hyp_comm I J].

Ltac not_exist_hyp6 A B C D E F G H I J K L :=
  first [not_exist_hyp_comm A B|not_exist_hyp_comm C D
        |not_exist_hyp_comm E F|not_exist_hyp_comm G H
        |not_exist_hyp_comm I J|not_exist_hyp_comm K L].

Ltac assert_diffs_new_ch11 :=
  match goal with
  | H : greaterThanAngles ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp5 A B C B D E F E A C;
      assert (T := gta_distincts A B C D E F H);
      decompose [and] T; clear T
  | H : oppositeSides ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp6 A B A C A D B C B D C D;
      assert (T := ts_distincts A B C D H);
      decompose [and] T; clear T
  | H : sameSide ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp5 A B A C A D B C B D;
      assert (T := os_distincts A B C D H);
      decompose [and] T; clear T
  | H : ~ Coplanar ?A ?B ?C ?D |- _ =>
      let T := fresh in
      not_exist_hyp6 A B A C A D B C B D C D;
      assert (T := ncop_distincts A B C D H);
      decompose [and] T; clear T
  | H : congruentAngles ?A ?B ?C ?A' ?B' ?C' |- _ =>
      let T := fresh in
      not_exist_hyp_comm A B;
      assert (T := conga_diff1 A B C A' B' C' H)
  | H : congruentAngles ?A ?B ?C ?A' ?B' ?C' |- _ =>
      let T := fresh in
      not_exist_hyp_comm B C;
      assert (T := conga_diff2 A B C A' B' C' H)
  | H : congruentAngles ?A ?B ?C ?A' ?B' ?C' |- _ =>
      let T := fresh in
      not_exist_hyp_comm A' B';
      assert (T := conga_diff45 A B C A' B' C' H)
  | H : congruentAngles ?A ?B ?C ?A' ?B' ?C' |- _ =>
      let T := fresh in
      not_exist_hyp_comm B' C';
      assert (T := conga_diff56 A B C A' B' C' H)
  | H : insideAngle ?P ?A ?B ?C |- _ =>
      let T := fresh in
      not_exist_hyp3 A B C B P B;
      assert (T := inangle_distincts A B C P H);
      decompose [and] T; clear T
  | H : lessEqualAngles ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp4 A B B C D E E F;
      assert (T := lea_distincts A B C D E F H);
      decompose [and] T; clear T
  | H : lessThanAngles ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp4 A B B C D E E F;
      assert (T := lta_distincts A B C D E F H);
      decompose [and] T; clear T
  | H : acute ?A ?B ?C |- _ =>
      let T := fresh in
      not_exist_hyp2 A B B C;
      assert (T := acute_distincts A B C H);
      decompose [and] T; clear T
  | H : obtuse ?A ?B ?C |- _ =>
      let T := fresh in
      not_exist_hyp2 A B B C;
      assert (T := obtuse_distincts A B C H);
      decompose [and] T; clear T
  | H : supplementary ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp4 A B B C D E E F;
      assert (T := suppa_distincts A B C D E F H);
      decompose [and] T; clear T
  | H : Orth_at ?X ?A ?B ?C ?U ?V |- _ =>
      let T := fresh in
      not_exist_hyp4 A B A C B C U V;
      assert (T := orth_at_distincts A B C U V X H);
      decompose [and] T; clear T
  | H : Orth ?A ?B ?C ?U ?V |- _ =>
      let T := fresh in
      not_exist_hyp4 A B A C B C U V;
      assert (T := orth_distincts A B C U V H);
      decompose [and] T; clear T
  end.

Ltac assert_diffs_step_ch11 :=
  first [assert_diffs_step_ch09|assert_diffs_new_ch11].

Ltac assert_diffs :=
  try (assert_diffs_step_ch11; clean_reap_hyps;
       repeat (assert_diffs_step_ch11; clean_new_diffs)).

Ltac ColR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
   treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.

#[global]
Hint Resolve conga_refl conga_sym cong3_conga conga_pseudo_refl conga_trivial_1
             conga_right_comm conga_left_comm conga_comm conga_line l11_16
             : conga.

Ltac CongA := auto 3 with conga.

#[global]
Hint Resolve l11_31_1 l11_31_2 lta__lea lea_comm lea_right_comm lea_left_comm
             lta_comm lta_right_comm lta_left_comm lea_asym lea121345
             inangle__lea inangle__lea_1 conga__lea conga__lea456123 lea_refl
             acute_per__lta obtuse_per__lta acute_obtuse__lta acute_sym
             obtuse_sym : lea.

Ltac Lea := auto 3 with lea.

#[global]
Hint Resolve l11_24 out321__inangle out341__inangle inangle1123 inangle3123
             in_angle_line ts2__inangle os_ts__inangle os2__inangle : side.