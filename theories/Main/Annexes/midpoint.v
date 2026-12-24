Require Export GeoCoq.Main.Tarski_dev.Ch07_midpoint.

(** Results about midpoints that are not in chapter 7 of SST. *)

Section T7.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma midpoint_dec : forall I A B,
  midpoint I A B \/ ~ midpoint I A B.
Proof.
intros I A B; unfold midpoint.
destruct (bet_dec A I B), (cong_dec A I I B); tauto.
Qed.

Lemma is_midpoint_id : forall A B,
  midpoint A A B -> A = B.
Proof. intros A B [HB HC]; treat_equalities; reflexivity. Qed.

Lemma is_midpoint_id_2 : forall A B,
  midpoint A B A -> A = B.
Proof. intros A B [_ HC]; symmetry; exact (cong_identity B A A HC). Qed.

Lemma l7_9_bis : forall P Q A X,
  midpoint A P X -> midpoint A X Q -> P = Q.
Proof.
intros P Q A X HM1 HM2; apply (l7_9 P Q A X); [|apply l7_2]; assumption.
Qed.

Lemma Mid_cases : forall A B C,
  midpoint A B C \/ midpoint A C B -> midpoint A B C.
Proof. intros A B C [HM|HM]; Midpoint. Qed.

Lemma Mid_perm : forall A B C,
  midpoint A B C -> midpoint A B C /\ midpoint A C B.
Proof. intros A B C HM; split; Midpoint. Qed.

Lemma cong_col_mid : forall A B C,
  A <> C -> collinear A B C -> congruent A B B C -> midpoint B A C.
Proof. intros A B C HAC HC1 HC2; apply l7_20_bis; Cong. Qed.

(* Unused in GeoCoq. *)
Lemma bet_col1 : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict A C D -> collinear A B C.
Proof.
intros A B C D HB1 HB2.
destruct (l5_3 A B C D HB1 HB2); [left|right; left]; Between.
Qed.

Lemma midpoint_distinct_2 : forall I A B,
  I <> A -> midpoint I A B -> A <> B /\ I <> B.
Proof.
intros I A B HIA HM.
assert (HAB : A <> B) by (intro; subst B; apply HIA, l7_3, HM).
split; [exact HAB|apply (midpoint_distinct_1 I A B HAB HM)].
Qed.

Lemma midpoint_distinct_3 : forall I A B,
  I <> B -> midpoint I A B -> A <> B /\ I <> A.
Proof.
intros I A B HIB HM.
assert (HAB : A <> B) by (intro; subst B; apply HIB, l7_3, HM).
split; [exact HAB|apply (midpoint_distinct_1 I A B HAB HM)].
Qed.

(* Unused in GeoCoq. *)
Lemma midpoint_def : forall A B C,
  betweenNonStrict A B C -> congruent A B B C -> midpoint B A C.
Proof. intros A B C HB HC; split; assumption. Qed.

Lemma midpoint_not_midpoint : forall I A B,
  A <> B -> midpoint I A B -> ~ midpoint B A I.
Proof.
intros I A B HAB HM1 HM2.
destruct (midpoint_distinct_1 I A B HAB HM1) as [_ HIB].
apply HIB, (between_equality I B A);
apply between_symmetry, midpoint_bet; assumption.
Qed.

Lemma swap_diff : forall (A B : Tpoint),
  A <> B -> B <> A.
Proof. auto. Qed.

Lemma cong_cong_half_1 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  congruent A B A' B' -> congruent A M A' M'.
Proof.
intros A M B A' M' B' [HB1 HC1] HM2 HC2.
destruct (l4_5 A M B A' B' HB1 HC2) as [M'' [HB2 [HC3 [HC4 HC5]]]].
assert (M' = M''); [|subst M''; exact HC3].
apply (l7_17 A' B'); [exact HM2|split; eCong].
Qed.

Lemma cong_cong_half_2 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  congruent A B A' B' -> congruent B M B' M'.
Proof.
intros A M B A' M' B' HM1 HM2 HC.
apply (cong_cong_half_1 B M A B' M' A'); Midpoint; Cong.
Qed.

Lemma cong_mid2__cong : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  congruent A M A' M' -> congruent A B A' B'.
Proof.
intros A M B A' M' B' [HB1 HC1] [HB2 HC2] HC3.
apply (l2_11 A M B A' M' B'); eCong.
Qed.

Lemma mid__lt : forall A M B,
  A <> B -> midpoint M A B -> lessThan A M A B.
Proof.
intros A M B HAB HM; destruct (midpoint_distinct_1 M A B HAB HM).
apply bet__lt1213; [assumption|apply midpoint_bet, HM].
Qed.

Lemma le_mid2__le13 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  lessEqual A M A' M' -> lessEqual A B A' B'.
Proof.
intros A M B A' M' B' [HB1 HC1] [HB2 HC2] HL.
apply (bet2_le2__le1346 A M B A' M' B'); [assumption..|].
apply (l5_6 A M A' M'); Cong.
Qed.

Lemma le_mid2__le12 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  lessEqual A B A' B' -> lessEqual A M A' M'.
Proof.
intros A M B A' M' B' HM1 HM2 HL1.
destruct (le_cases A M A' M') as [|HL2]; [assumption|].
apply cong__le, (cong_cong_half_1 A M B A' M' B' HM1 HM2), le_anti_symmetry;
[assumption|apply (le_mid2__le13 A' M' B' A M B); assumption].
Qed.

Lemma lt_mid2__lt13 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  lessThan A M A' M' -> lessThan A B A' B'.
Proof.
intros A M B A' M' B' HM1 HM2 [HL HNC].
split; [apply (le_mid2__le13 A M B A' M' B'); assumption|].
intro HC; apply HNC, (cong_cong_half_1 A M B A' M' B'); assumption.
Qed.

Lemma lt_mid2__lt12 : forall A M B A' M' B',
  midpoint M A B -> midpoint M' A' B' ->
  lessThan A B A' B' -> lessThan A M A' M'.
Proof.
intros A M B A' M' B' HM1 HM2 [HL HNC].
split; [apply (le_mid2__le12 A M B A' M' B'); assumption|].
intro HC; apply HNC, (cong_mid2__cong A M B A' M' B'); assumption.
Qed.

Lemma midpoint_preserves_out : forall A B C A' B' C' M,
  onRay A B C ->
  midpoint M A A' -> midpoint M B B' -> midpoint M C C' ->
  onRay A' B' C'.
Proof.
intros A B C A' B' C' M [HBA [HCA HB]] HM1 HM2 HM3; repeat split.
- intro H; subst B'; apply HBA, (symmetric_point_uniqueness A' M);
  apply l7_2; assumption.
- intro H; subst C'; apply HCA, (symmetric_point_uniqueness A' M);
  apply l7_2; assumption.
- destruct HB; [left; apply (l7_15 A B C A' B' C' M)
               |right; apply (l7_15 A C B A' C' B' M)]; assumption.
Qed.

Lemma col_cong_bet : forall A B C D,
  collinear A B D -> congruent A B C D -> betweenNonStrict A C B ->
  betweenNonStrict C A D \/ betweenNonStrict C B D.
Proof.
intros A B C D HC1 HC2 HB1.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; left; Between|].
destruct (eq_dec_points A C) as [|HAC]; [subst C; left; Between|].
assert (HC3 : collinear A C D) by ColR.
destruct (bet_dec A C D) as [HB2|HNB].
- right; destruct (eq_dec_points C B) as [|HCB]; [subst; Between|].
  apply l6_13_1; [|apply (l5_6 C B A B); [apply (bet__le2313 A)|..]; Cong].
  apply (l6_2 B D A C); Between; intro; treat_equalities; auto.
- left; apply l6_13_1; [apply not_bet_out; assumption|].
  apply (l5_6 A C A B); [apply bet__le1213|..]; Cong.
Qed.

Lemma col_cong2_bet1 : forall A B C D,
  collinear A B D -> betweenNonStrict A C B ->
  congruent A B C D -> congruent A C B D ->
  betweenNonStrict C B D.
Proof.
intros A B C D HC1 HB HC2 HC3.
destruct (eq_dec_points A C) as [|HAC]; [treat_equalities; Between|].
destruct (col_cong_bet A B C D HC1 HC2 HB) as [HB'|HB']; [|assumption].
destruct (bet_cong_eq D A C B) as [HE1 HE2]; [Between|eBetween|Cong|].
subst; Between.
Qed.

Lemma col_cong2_bet2 : forall A B C D,
  collinear A B D -> betweenNonStrict A C B ->
  congruent A B C D -> congruent A D B C ->
  betweenNonStrict C A D.
Proof.
intros A B C D HC1 HB HC2 HC3.
destruct (eq_dec_points B C) as [|HBC]; [treat_equalities; Between|].
destruct (col_cong_bet A B C D HC1 HC2 HB) as [HB'|HB']; [assumption|].
destruct (bet_cong_eq D B C A) as [HE1 HE2]; [Between|eBetween|Cong|].
subst; Between.
Qed.

(* Unused in GeoCoq. *)
Lemma col_cong2_bet3 : forall A B C D,
  collinear A B D -> betweenNonStrict A B C ->
  congruent A B C D -> congruent A C B D ->
  betweenNonStrict B C D.
Proof.
intros A B C D HC1 HB HC2 HC3.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Between|].
apply (col_cong2_bet2 C A B D); [ColR|Between|Cong|Cong].
Qed.

(* Unused in GeoCoq. *)
Lemma col_cong2_bet4 : forall A B C D,
  collinear A B C -> betweenNonStrict A B D ->
  congruent A B C D -> congruent A D B C ->
  betweenNonStrict B D C.
Proof.
intros A B C D HC1 HB HC2 HC3.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; Between|].
apply (col_cong2_bet1 A D B C); [ColR|assumption|Cong|Cong].
Qed.

(* Unused in GeoCoq. *)
Lemma col_bet2_cong1 : forall A B C D,
  collinear A B D -> betweenNonStrict A C B ->
  congruent A B C D -> betweenNonStrict C B D ->
  congruent A C D B.
Proof.
intros A B C D HC1 HB1 HC2 HB2; apply (l4_3 A C B D B C); Between; Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma col_bet2_cong2 : forall A B C D,
  collinear A B D -> betweenNonStrict A C B ->
  congruent A B C D -> betweenNonStrict C A D ->
  congruent D A B C.
Proof.
intros A B C D HC1 HB1 HC2 HB2; apply (l4_3 D A C B C A); Between; Cong.
Qed.

Lemma bet2_lt2__lt : forall O o A B a b : Tpoint,
  betweenNonStrict a o b -> betweenNonStrict A O B ->
  lessThan o a O A -> lessThan o b O B ->
  lessThan a b A B.
Proof.
intros O o A B a b HB1 HB2 [HL1 HNC1] [HL2 HNC2].
split; [apply (bet2_le2__le O o A B a b); assumption|intro HC].
destruct HL1 as [a' [HB3 HC1]]; destruct HL2 as [b' [HB4 HC2]].
assert (HB5 : betweenNonStrict a' O b') by eBetween.
assert (HC3 : congruent a b a' b') by (apply (l2_11 a o b a' O b'); Cong).
assert (A = a'); [|subst a'; apply HNC1, HC1].
assert (HB6 : betweenNonStrict a' O B)
  by (apply (between_exchange3 A a' O B); Between).
apply (bet_le_eq A a' B); [apply (between_exchange4 A a' O B); Between|].
apply (l5_6 a' b' a' B); [|apply (cong_transitivity a' b' a b)|]; Cong.
apply bet__le1213, (between_exchange2 a' O b' B); assumption.
Qed.

Lemma bet2_lt_le__lt : forall O o A B a b,
  betweenNonStrict a o b -> betweenNonStrict A O B ->
  congruent o a O A -> lessThan o b O B ->
  lessThan a b A B.
Proof.
intros O o A B a b HB1 HB2 HC1 HLt.
assert (HLe1 : lessEqual o a O A) by (exists A; Between).
split; [apply (bet2_le2__le O o A B a b HB1 HB2 HLe1); Le|].
intro HC2; destruct (segment_construction A O o b) as [b' [HB3 HC3]].
destruct HLt as [HLe2 HF]; apply HF.
apply (l4_3_1 a o b A O B HB1 HB2); Cong.
Qed.

End T7.

(** We choose to use ColR as it is faster than CoincR. *)
Require Export GeoCoq.Coinc.ColR.

Ltac not_exist_hyp_perm_ncol A B C :=
  not_exist_hyp (~ collinear A B C); not_exist_hyp (~ collinear A C B);
  not_exist_hyp (~ collinear B A C); not_exist_hyp (~ collinear B C A);
  not_exist_hyp (~ collinear C A B); not_exist_hyp (~ collinear C B A).

Ltac assert_cols :=
repeat
  match goal with
  | H : betweenNonStrict ?X1 ?X2 ?X3      |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      assert (collinear X1 X2 X3) by (apply bet_col; apply H)
  | H : midpoint ?X1 ?X2 ?X3              |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      let N := fresh in assert (N := midpoint_col X2 X1 X3 H)
  | H : onRay ?X1 ?X2 ?X3                 |- _ =>
      not_exist_hyp_perm_col X1 X2 X3;
      let N := fresh in assert (N := out_col X1 X2 X3 H)
  end.

Ltac assert_bets :=
repeat
  match goal with
  | H : midpoint ?B ?A ?C |- _ =>
      let T := fresh in
      not_exist_hyp (betweenNonStrict A B C); assert (T := midpoint_bet A B C H)
  end.

Ltac clean_reap_hyps_new_mid :=
  match goal with
  | H : midpoint ?A ?B ?C, H2 : midpoint ?A ?C ?B |- _ => clear H2
  end.

Ltac clean_reap_hyps_step_mid :=
  first [clean_reap_hyps_step_ch03|clean_reap_hyps_new_mid].

Ltac clean_reap_hyps :=
  clean_duplicated_hyps; repeat clean_reap_hyps_step_mid.

Ltac assert_diffs_new_mid :=
  match goal with
  | H : midpoint ?I ?A ?B, H2 : ?A <> ?B |- _ =>
      let T := fresh in
      not_exist_hyp2 I B I A;
      assert (T := midpoint_distinct_1 I A B H2 H);
      decompose [and] T; clear T
  | H : midpoint ?I ?A ?B, H2 : ?B <> ?A |- _ =>
      let T := fresh in
      not_exist_hyp2 I B I A;
      assert (T := midpoint_distinct_1 I A B (swap_diff B A H2) H);
      decompose [and] T; clear T
  | H : midpoint ?I ?A ?B, H2 : ?I <> ?A |- _ =>
      let T := fresh in
      not_exist_hyp2 I B A B;
      assert (T := midpoint_distinct_2 I A B H2 H);
      decompose [and] T; clear T
  | H : midpoint ?I ?A ?B, H2 : ?A <> ?I |- _ =>
      let T := fresh in
      not_exist_hyp2 I B A B;
      assert (T := midpoint_distinct_2 I A B (swap_diff A I H2) H);
      decompose [and] T; clear T
  | H : midpoint ?I ?A ?B, H2 : ?I <> ?B |- _ =>
      let T := fresh in
      not_exist_hyp2 I A A B;
      assert (T := midpoint_distinct_3 I A B H2 H);
      decompose [and] T; clear T
  | H : midpoint ?I ?A ?B, H2 : ?B <> ?I |- _ =>
      let T := fresh in
      not_exist_hyp2 I A A B;
      assert (T := midpoint_distinct_3 I A B (swap_diff B I H2) H);
      decompose [and] T; clear T
  end.

Ltac assert_diffs_step_mid :=
  first [assert_diffs_step_ch07 | assert_diffs_new_mid].

Ltac assert_diffs :=
  try (assert_diffs_step_mid; clean_reap_hyps;
       repeat (assert_diffs_step_mid; clean_new_diffs)).

Ltac clean_trivial_hyps :=
  repeat
  match goal with
  | H : (congruent ?X1 ?X1 ?X2 ?X2)         |- _ => clear H
  | H : (congruent ?X1 ?X2 ?X2 ?X1)         |- _ => clear H
  | H : (congruent ?X1 ?X2 ?X1 ?X2)         |- _ => clear H
  | H : (betweenNonStrict ?X1 ?X1 ?X2)      |- _ => clear H
  | H : (betweenNonStrict ?X2 ?X1 ?X1)      |- _ => clear H
  | H : (collinear ?X1 ?X1 ?X2)             |- _ => clear H
  | H : (collinear ?X2 ?X1 ?X1)             |- _ => clear H
  | H : (collinear ?X1 ?X2 ?X1)             |- _ => clear H
  | H : (midpoint ?X1 ?X1 ?X1)              |- _ => clear H
  end.

Ltac clean := clean_trivial_hyps; clean_reap_hyps.

Ltac treat_equalities_new_mid :=
  match goal with
  | H : lessEqual ?X1 ?X2 ?X3 ?X3                   |- _ =>
      apply le_zero in H;
      subst X2
  | H : midpoint ?X ?Y ?Y                           |- _ =>
      apply l7_3 in H; subst Y
  | H : midpoint ?A ?B ?A                           |- _ =>
      apply is_midpoint_id_2 in H; subst A
  | H : midpoint ?A ?A ?B                           |- _ =>
      apply is_midpoint_id in H; subst A
  | H : midpoint ?P ?A ?P1, H2 : midpoint ?P ?A ?P2 |- _ =>
      let T := fresh in
      assert (T := symmetric_point_uniqueness A P P1 P2 H H2);
      subst P1
  | H : midpoint ?A ?P ?X, H2 : midpoint ?A ?Q ?X   |- _ =>
      let T := fresh in
      assert (T := l7_9 P Q A X H H2);
      subst P
  | H : midpoint ?A ?P ?X, H2 : midpoint ?A ?X ?Q   |- _ =>
      let T := fresh in
      assert (T := l7_9_bis P Q A X H H2);
      subst P
  | H : midpoint ?A ?P ?P', H2 : midpoint ?B ?P ?P' |- _ =>
      let T := fresh in
      assert (T := l7_17 P P' A B H H2);
      subst A
  | H : midpoint ?A ?P ?P', H2 : midpoint ?B ?P' ?P |- _ =>
      let T := fresh in
      assert (T := l7_17_bis P P' A B H H2);
      subst A
  end.

Ltac treat_equalities_step_mid :=
  first [treat_equalities_step_ch03|treat_equalities_new_mid].

Ltac treat_equalities :=
  repeat (first [treat_equalities_eq|treat_equalities_step_mid]; clean).

Ltac CongR :=
  let tpoint := constr:(Tpoint) in
  let cong := constr:(congruent) in
    treat_equalities; unfold midpoint in *; spliter; Cong;
    Cong_refl tpoint cong.

Ltac ColR :=
  let tpoint := constr:(Tpoint) in
  let col := constr:(collinear) in
    treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.

Ltac show_distinct X Y := assert (X <> Y); [intro; treat_equalities|idtac].

Ltac assert_diffs_by_cases :=
  repeat match goal with
  | A : Tpoint, B : Tpoint |- _ =>
      not_exist_hyp_comm A B; induction (eq_dec_points A B);
      [treat_equalities; solve [finish|trivial]|idtac]
  end.

Ltac show_distinct'' X Y :=
  assert (X <> Y); [intro; treat_equalities; solve [finish]|idtac].

Ltac assert_all_diffs_by_contradiction :=
  assert_diffs;
  repeat match goal with
  | A : Tpoint, B : Tpoint |- _ => not_exist_hyp_comm A B; show_distinct'' A B
  end.

Ltac search_contradiction :=
  match goal with
  | H : ~ ?P |- _ => exfalso; apply H; finish; ColR
  end.

Ltac show_distinct' X Y :=
  assert (X <> Y);
  [intro; treat_equalities; solve [search_contradiction]|idtac].

Ltac assert_all_diffs_by_contradiction' :=
  repeat match goal with
  | A : Tpoint, B : Tpoint |- _ => not_exist_hyp_comm A B; show_distinct' A B
  end.