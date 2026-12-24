Require Export GeoCoq.Main.Annexes.out_lines.
Require Export GeoCoq.Main.Tactics.ColR.

Section T7.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l7_2 : forall M A B,
  midpoint M A B -> midpoint M B A.
Proof. intros M A B [HB HC]; split; Between; Cong. Qed.

Lemma l7_3 : forall M A,
  midpoint M A A -> M = A.
Proof. intros M A [HB HC]; treat_equalities; reflexivity. Qed.

Lemma l7_3_2 : forall A,
  midpoint A A A.
Proof. intro A; split; Between; Cong. Qed.

(** This corresponds to l7_8 in Tarski's book. *)

Lemma symmetric_point_construction : forall P A,
  exists P', midpoint A P P'.
Proof.
intros P A; destruct (segment_construction P A P A) as [E [HB HC]].
exists E; split; Cong.
Qed.

Lemma symmetric_point_uniqueness : forall A P P1 P2,
  midpoint P A P1 -> midpoint P A P2 -> P1 = P2.
Proof.
intros A P P1 P2 [HB1 HC1] [HB2 HC2].
destruct (eq_dec_points A P) as [|HAP]; [treat_equalities; reflexivity|].
apply (construction_uniqueness A P A P); Cong.
Qed.

Lemma l7_9 : forall P Q A X,
  midpoint A P X -> midpoint A Q X -> P = Q.
Proof.
intros P Q A X [HB1 HC1] [HB2 HC2].
destruct (eq_dec_points A X) as [|HAX]; [treat_equalities; reflexivity|].
apply (construction_uniqueness X A X A); Cong; Between.
Qed.

Lemma l7_13 : forall A P Q P' Q',
  midpoint A P' P -> midpoint A Q' Q -> congruent P Q P' Q'.
Proof.
intros A P Q P' Q' [HB1 HC1] [HB2 HC2].
destruct (eq_dec_points P A) as [|HPA]; [treat_equalities; Cong|].
destruct (segment_construction P' P Q A) as [X [HB3 HC3]].
destruct (segment_construction X P' Q A) as [X' [HB4 HC4]].
destruct (segment_construction Q' Q P A) as [Y [HB5 HC5]].
destruct (segment_construction Y Q' P A) as [Y' [HB6 HC6]].
assert (HB7 : betweenNonStrict X P A) by eBetween.
assert (HB8 : betweenNonStrict X A X') by eBetween.
assert (HB9 : betweenNonStrict X' P' A) by eBetween.
assert (HB10 : betweenNonStrict Y Q A) by eBetween.
assert (HB11 : betweenNonStrict Y A Y') by eBetween.
assert (HB12 : betweenNonStrict Y' Q' A) by eBetween.
assert (HC7 : congruent A X Y A)
  by (apply (l2_11 A P X Y Q A); eBetween; eCong).
assert (HC8 : congruent A Y A Y')
  by (apply (l2_11 A Q Y A Q' Y'); eBetween; eCong).
assert (HC9 : congruent A Y' X' A)
  by (apply (l2_11 A Q' Y' X' P' A); eBetween; eCong).
assert (HC10 : congruent X' Y' Y X).
  {
  apply (five_segment_with_def X A X' Y' Y' A Y X);
  [|intro; treat_equalities; auto].
  repeat split; eBetween; eCong.
  }
assert (HC11 : congruent Q X Q' X')
  by (apply (l4_2 Y Q A X Y' Q' A X'); repeat split; Between; eCong).
apply (l4_2 X P A Q X' P' A Q'); repeat split; Between; eCong.
Qed.

Lemma l7_15 : forall P Q R P' Q' R' A,
  midpoint A P P' -> midpoint A Q Q' -> midpoint A R R' ->
  betweenNonStrict P Q R -> betweenNonStrict P' Q' R'.
Proof.
intros P Q R P' Q' R' A HM1 HM2 HM3 HB.
apply (l4_6 P Q R); [exact HB|].
repeat split; apply (l7_13 A); apply l7_2; assumption.
Qed.

Lemma l7_16 : forall P Q R S P' Q' R' S' A,
  midpoint A P P' -> midpoint A Q Q' ->
  midpoint A R R' -> midpoint A S S' ->
  congruent P Q R S -> congruent P' Q' R' S'.
Proof.
intros P Q R S P' Q' R' S' A HM1 HM2 HM3 HM4 HC.
apply (cong_transitivity P' Q' P Q).
- apply cong_symmetry, (l7_13 A); apply l7_2; assumption.
- apply (cong_transitivity P Q R S); [assumption|].
  apply (l7_13 A); apply l7_2; assumption.
Qed.

Lemma symmetry_preserves_midpoint : forall A B C D E F Z,
  midpoint Z A D -> midpoint Z B E -> midpoint Z C F ->
  midpoint B A C -> midpoint E D F.
Proof.
intros A B C D E F Z HM1 HM2 HM3 [HB HC]; split;
[apply (l7_15 A B C D E F Z)|apply (l7_16 A B B C D E E F Z)]; assumption.
Qed.

Lemma l7_17 : forall P P' A B,
  midpoint A P P' -> midpoint B P P' -> A = B.
Proof.
intros P P' A B HM1 [HB HC].
destruct (symmetric_point_construction B A) as [B' HM2].
assert (HC1 : congruent P' B P B')
  by (apply (l7_13 A); [|apply l7_2]; assumption).
assert (HC2 : congruent P B P' B') by (apply (l7_13 A); apply l7_2; assumption).
assert (B = B'); [|subst B'; apply l7_3; assumption].
apply (l4_19 P P' B B'); [assumption|eCong|eCong].
Qed.

Lemma l7_17_bis : forall P P' A B,
  midpoint A P P' -> midpoint B P' P -> A = B.
Proof.
intros P P' A B HM1 HM2; apply (l7_17 P P'); [exact HM1|apply l7_2, HM2].
Qed.

Lemma l7_20 : forall M A B,
  collinear A M B -> congruent M A M B -> A = B \/ midpoint M A B.
Proof.
intros M A B [HB|[HB|HB]] HC; [right; split; Cong|left..].
- assert (congruent A B B B) by (apply (l4_3 A B M B B M); Between; Cong).
  treat_equalities; reflexivity.
- assert (congruent B A A A) by (apply (l4_3 B A M A A M); Between; Cong).
  treat_equalities; reflexivity.
Qed.

Lemma l7_20_bis : forall M A B,
  A <> B -> collinear A M B -> congruent M A M B -> midpoint M A B.
Proof.
intros M A B HAB HC1 HC2.
destruct (l7_20 M A B HC1 HC2); [contradiction|assumption].
Qed.

Lemma l7_21 : forall A B C D P,
  ~ collinear A B C -> B <> D ->
  congruent A B C D -> congruent B C D A ->
  collinear A P C -> collinear B P D ->
  midpoint P A C /\ midpoint P B D.
Proof.
intros A B C D P HNC HBD HC1 HC2 HC3 HC4.
destruct (not_col_distincts A B C HNC) as [_ [_ [_ HAC]]].
destruct (l4_14 B D P D B) as [P' HC5]; [Col|Cong|].
assert (HC6 : collinear D B P') by (apply (l4_13 B D P); Col).
destruct HC5 as [HC7 [HC8 HC9]].
assert (HC10 : congruent P A P' C)
  by (apply (l4_16 B D P A D B P' C); [repeat split; Cong; Col|auto]).
assert (HC11 : congruent P C P' A)
  by (apply (l4_16 B D P C D B P' A); [repeat split; Cong; Col|auto]).
assert (HC12 : collinear C P' A)
  by (apply (l4_13 A P C); [|repeat split]; Cong).
assert (P = P'); [apply (l6_21 A C B D); Col|subst P'].
split; apply l7_20_bis; Col; Cong.
Qed.

Lemma l7_22_aux : forall A1 A2 B1 B2 C M1 M2,
  betweenNonStrict A1 C A2 -> betweenNonStrict B1 C B2 ->
  congruent C A1 C B1 -> congruent C A2 C B2 ->
  midpoint M1 A1 B1 -> midpoint M2 A2 B2 ->
  lessEqual C A1 C A2 ->
  betweenNonStrict M1 C M2.
Proof.
intros A1 A2 B1 B2 C M1 M2 HB1 HB2 HC1 HC2 HM1 HM2 HL.
destruct (eq_dec_points A2 C) as [|HA2C].
- subst A2; apply le_zero in HL; subst A1; treat_equalities.
  apply l7_3 in HM1; apply l7_3 in HM2; subst; Between.
- destruct (symmetric_point_construction A2 C) as [A HM3].
  destruct (symmetric_point_construction B2 C) as [B HM4].
  destruct (symmetric_point_construction M2 C) as [M HM5].
  assert (HM6 : midpoint M A B)
    by (apply (symmetry_preserves_midpoint A2 M2 B2 A M B C); assumption).
  assert (HB3 : betweenNonStrict C A1 A).
    {
    destruct (eq_dec_points A1 C) as [|HA1C]; [subst; Between|].
    destruct HM3 as [HB3 HC3].
    apply l6_13_1; [|apply (l5_6 C A1 C A2); Cong].
    apply (l6_2 A1 A A2 C); Between; intro; treat_equalities; auto.
    }
  assert (HB4 : betweenNonStrict C B1 B).
    {
    destruct (eq_dec_points B1 C) as [|HB1C]; [subst; Between|].
    destruct HM4 as [HB4 HC4].
    apply l6_13_1; [|apply (l5_6 C A1 C A2); eCong].
    apply (l6_2 B1 B B2 C); Between; intro; treat_equalities; auto.
    }
  destruct (l3_17 A A1 C B B1 M) as [Q [HB5 HB6]];
  [Between|Between|destruct HM6; assumption|].
  assert (HC3 : congruent A1 M B1 M).
    {
    destruct HM3 as [_ HC3]; destruct HM4 as [_ HC4]; destruct HM6 as [_ HC5].
    apply (l4_2 A A1 C M B B1 C M); repeat split; Between; Cong.
    apply (cong_transitivity A C C A2); [Cong|].
    apply (cong_transitivity C A2 C B2); Cong.
    }
  assert (HC4 : congruent Q A1 Q B1).
    {
    destruct (eq_dec_points M C) as [|HMC]; [treat_equalities; Cong|].
    apply (l4_17 M C); [assumption|right; left; Between|Cong..].
    }
  assert (Q = M1); [apply (l7_17 A1 B1); [split; Cong|assumption]|subst Q].
  destruct HM5; eBetween.
Qed.

(** This is Krippen lemma, proved by Gupta in his PhD in 1965 as Theorem 3.45 *)

Lemma l7_22 : forall A1 A2 B1 B2 C M1 M2,
  betweenNonStrict A1 C A2 -> betweenNonStrict B1 C B2 ->
  congruent C A1 C B1 -> congruent C A2 C B2 ->
  midpoint M1 A1 B1 -> midpoint M2 A2 B2 ->
  betweenNonStrict M1 C M2.
Proof.
intros A1 A2 B1 B2 C M1 M2 HB1 HB2 HC1 HC2 HM1 HM2.
destruct (le_cases C A1 C A2) as [HL|HL];
[apply (l7_22_aux A1 A2 B1 B2)
|apply between_symmetry, (l7_22_aux A2 A1 B2 B1 C M2 M1)]; Between.
Qed.

Lemma l7_25 : forall A B C,
  congruent C A C B ->
  exists X, midpoint X A B.
Proof.
intros A B C HC.
destruct (col_dec A B C) as [HCol|HNC].
- destruct (l7_20 C A B) as [|HM]; [Col|assumption| |exists C; exact HM].
  subst B; exists A; apply l7_3_2.
- destruct (point_construction_different C A) as [P [HB1 HAP]].
  destruct (segment_construction C B A P) as [Q [HB2 HC1]].
  destruct (inner_pasch P Q C A B) as [R [HB3 HB4]]; [Between..|].
  destruct (inner_pasch C B P A R HB1 HB4) as [X [HB5 HB6]].
  exists X; split; [exact HB5|].
  cut (congruent R A R B).
  + intro HC2; destruct (eq_dec_points R C) as [|HRC];
    [treat_equalities; Cong|].
    apply cong_left_commutativity, (l4_17 R C); Cong.
    right; left; Between.
  + assert (HC2 : congruent P B Q A).
      {
      apply (five_segment_with_def C A P B C B Q A); [repeat split; Cong|].
      intro H; subst; apply HNC; Col.
      }
    destruct (l4_5 B R P A Q HB4) as [R' [HB7 [HC3 [HC4 HC5]]]]; [Cong|].
    assert (HC6 : congruent R A R' B)
      by (apply (l4_2 B R P A A R' Q B); repeat split; Cong).
    assert (HC7 : congruent R Q R' P)
      by (apply (l4_2 B R P Q A R' Q P); repeat split; Cong).
    assert (HC8 : collinear B R' P)
      by (apply (l4_13 A R Q); [Col|repeat split; Cong]).
    assert (HBQ : B <> Q) by (intro; treat_equalities; auto).
    assert (R = R'); [|subst R'; exact HC6].
    apply (l6_21 A Q B P);
    [|intro; subst P; apply HNC; Col|Col..].
    intro HCol; apply HNC, col_permutation_4, (col_transitivity_2 Q B);
    [intro HQB; apply HBQ, eq_sym, HQB|Col|Col].
Qed.

Lemma midpoint_distinct_1 : forall I A B,
  A <> B -> midpoint I A B -> I <> A /\ I <> B.
Proof. intros I A B HAB [HB HC]; split; intro; treat_equalities; auto. Qed.

Lemma midpoint_bet : forall A B C,
  midpoint B A C -> betweenNonStrict A B C.
Proof. intros A B C [HB _]; exact HB. Qed.

Lemma midpoint_col : forall A M B,
  midpoint M A B -> collinear M A B.
Proof. intros A M B [HB _]; right; right; Between. Qed.

Lemma midpoint_cong : forall A B C,
  midpoint B A C -> congruent A B B C.
Proof. intros A B C [_ HC]; exact HC. Qed.

Lemma midpoint_out : forall A B C,
  A <> C -> midpoint B A C -> onRay A B C.
Proof.
intros A B C HAC HM; apply bet_out; [|apply midpoint_bet, HM].
apply (midpoint_distinct_1 B A C HAC HM).
Qed.

Lemma midpoint_out_1 : forall A B C,
  A <> C -> midpoint B A C -> onRay C A B.
Proof.
intros A B C HAC HM; apply l6_6, midpoint_out;
[intro HCA; apply HAC, eq_sym, HCA|apply l7_2, HM].
Qed.

End T7.

#[global]
Hint Resolve l7_13 : cong.
#[global]
Hint Resolve l7_2 l7_3_2 : midpoint.
#[global]
Hint Resolve midpoint_bet : between.
#[global]
Hint Resolve midpoint_col : col.
#[global]
Hint Resolve midpoint_cong : cong.
#[global]
Hint Resolve midpoint_out midpoint_out_1 : out.

Ltac not_exist_hyp_comm A B := not_exist_hyp (A <> B); not_exist_hyp (B <> A).

Ltac not_exist_hyp2 A B C D :=
  first [not_exist_hyp_comm A B | not_exist_hyp_comm C D].
Ltac not_exist_hyp3 A B C D E F :=
  first [not_exist_hyp_comm A B | not_exist_hyp_comm C D |
         not_exist_hyp_comm E F].

Ltac assert_diffs_step_ch07 :=
  match goal with
  | H : (~ collinear ?X1 ?X2 ?X3)             |- _ =>
      let h := fresh in
      not_exist_hyp3 X1 X2 X1 X3 X2 X3;
      assert (h := not_col_distincts X1 X2 X3 H);
      decompose [and] h; clear h
  | H : (~ betweenNonStrict ?X1 ?X2 ?X3)             |- _ =>
      let h := fresh in
      not_exist_hyp2 X1 X2 X2 X3;
      assert (h := not_bet_distincts X1 X2 X3 H);
      decompose [and] h; clear h
  | H : betweenNonStrict ?A ?B ?C, H2 : ?A <> ?B     |- _ =>
      let T := fresh in
      not_exist_hyp_comm A C; assert (T := bet_neq12__neq A B C H H2)
  | H : betweenNonStrict ?A ?B ?C, H2 : ?B <> ?A     |- _ =>
      let T := fresh in
      not_exist_hyp_comm A C; assert (T := bet_neq21__neq A B C H H2)
  | H : betweenNonStrict ?A ?B ?C, H2 : ?B <> ?C     |- _ =>
      let T := fresh in
      not_exist_hyp_comm A C; assert (T := bet_neq23__neq A B C H H2)
  | H : betweenNonStrict ?A ?B ?C, H2 : ?C <> ?B     |- _ =>
      let T := fresh in
      not_exist_hyp_comm A C; assert (T := bet_neq32__neq A B C H H2)
  | H : congruent ?A ?B ?C ?D, H2 : ?A <> ?B         |- _ =>
      let T := fresh in
      not_exist_hyp_comm C D; assert (T := cong_diff A B C D H2 H)
  | H : congruent ?A ?B ?C ?D, H2 : ?B <> ?A         |- _ =>
      let T := fresh in
      not_exist_hyp_comm C D; assert (T := cong_diff_2 A B C D H2 H)
  | H : congruent ?A ?B ?C ?D, H2 : ?C <> ?D         |- _ =>
      let T := fresh in
      not_exist_hyp_comm A B; assert (T := cong_diff_3 A B C D H2 H)
  | H : congruent ?A ?B ?C ?D, H2 : ?D <> ?C         |- _ =>
      let T := fresh in
      not_exist_hyp_comm A B; assert (T := cong_diff_4 A B C D H2 H)
  | H : lessEqual ?A ?B ?C ?D, H2 : ?A <> ?B         |- _ =>
      let T := fresh in
      not_exist_hyp_comm C D; assert (T := le_diff A B C D H2 H)
  | H : lessThan ?A ?B ?C ?D                         |- _ =>
      let T := fresh in
      not_exist_hyp_comm C D; assert (T := lt_diff A B C D H)
  | H : onRay ?A ?B ?C                               |- _ =>
      let T := fresh in
      not_exist_hyp2 A B A C; assert (T := out_distinct A B C H);
      decompose [and] T; clear T
  end.

Ltac clean_new_diffs :=
  repeat match goal with
  | H : ?A <> ?B, H' : ?A <> ?B                         |- _ => clear H'
  | H : ~ collinear ?A ?B ?C, H' : ~ collinear ?A ?B ?C |- _ => clear H'
  | H : parallelogramNdg ?A ?B ?C ?D,
    H' : parallelogramNdg ?A ?B ?C ?D                   |- _ => clear H'
  end;
  repeat match goal with H : ?A <> ?B, H2 : ?B <> ?A    |- _ => clear H2 end.

Ltac assert_diffs :=
  try (assert_diffs_step_ch07; clean_reap_hyps;
       repeat (assert_diffs_step_ch07; clean_new_diffs)).

Ltac colr :=
  let tpoint := constr:(Tpoint) in
  let col := constr:(collinear) in
    Col_refl tpoint col.

Ltac ColR := treat_equalities; assert_cols; Col; assert_diffs; colr.

Ltac Midpoint := auto with midpoint.