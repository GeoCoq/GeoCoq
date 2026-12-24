Require Export GeoCoq.Main.Tarski_dev.Ch06_out_lines.

(** Results about rays and lines that are not in chapter 6 of SST. *)

Section T6.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma out_dec : forall P A B,
  onRay P A B \/ ~ onRay P A B.
Proof.
intros P A B; unfold onRay.
destruct (bet_dec P A B), (bet_dec P B A),
         (eq_dec_points A P), (eq_dec_points B P); tauto.
Qed.

Lemma out_diff1 : forall A B C,
  onRay A B C -> B <> A.
Proof. intros A B C [HBA _]; exact HBA. Qed.

Lemma out_diff2 : forall A B C,
  onRay A B C -> C <> A.
Proof. intros A B C [_ [HCA _]]; exact HCA. Qed.

Lemma bet_out_out_bet : forall A B C A' C',
  betweenNonStrict A B C -> onRay B A A' -> onRay B C C' ->
  betweenNonStrict A' B C'.
Proof.
intros A B C A' C' HB HO1 HO2.
apply between_symmetry, (bet_out__bet C C' A' B); [|exact HO2].
apply between_symmetry, (bet_out__bet A A' C B); assumption.
Qed.

Lemma out_bet_out_1 : forall A B C P,
  onRay P A C -> betweenNonStrict A B C -> onRay P A B.
Proof.
intros A B C P [HAP [HCP [HB1|HB1]]] HB2.
- apply bet_out; eBetween.
- apply l6_6, bet_out; [intro; treat_equalities; auto|eBetween].
Qed.

Lemma out_bet_out_2 : forall A B C P,
  onRay P A C -> betweenNonStrict A B C -> onRay P B C.
Proof.
intros A B C P HO HB.
apply l6_6, (out_bet_out_1 C B A P); [apply l6_6; assumption|Between].
Qed.

Lemma out2_bet_out : forall A B C X P,
  onRay B A C -> onRay B X P -> betweenNonStrict A X C ->
  onRay B A P /\ onRay B C P.
Proof.
intros A B C X P HO1 HO2 HB.
assert (HO3 : onRay B A P)
  by (apply (l6_7 B A X P), HO2; apply (out_bet_out_1 A X C); assumption).
split; [exact HO3|apply (l6_7 B C A P); [apply l6_6|]; assumption].
Qed.

Lemma segment_construction_3 : forall A B X Y,
  A <> B -> X <> Y ->
  exists C, onRay A B C /\ congruent A C X Y.
Proof.
intros A B X Y HAB HXY.
destruct (l6_11_existence A X Y B) as [C [HO HC]]; auto.
exists C; split; [apply l6_6|]; assumption.
Qed.

Lemma col2__eq : forall A B X Y,
  collinear A X Y -> collinear B X Y -> ~ collinear A X B ->
  X = Y.
Proof.
intros A B X Y HC1 HC2 HNC.
apply (l6_21 A X B X); Col; intro; subst; Col.
Qed.

Lemma colx : forall A B C X Y,
  A <> B -> collinear X Y A -> collinear X Y B -> collinear A B C ->
  collinear X Y C.
Proof.
intros A B C X Y HAB HC1 HC2 HC3.
destruct (eq_dec_points X Y) as [|HXY]; [subst; Col|].
apply (col3 A B); auto; apply col_permutation_1;
[apply (col_transitivity_1 X Y)|apply (col_transitivity_2 X Y)]; Col.
Qed.

Lemma out2__bet : forall A B C,
  onRay A B C -> onRay C A B -> betweenNonStrict A B C.
Proof.
intros A B C HO1 HO2; destruct (l6_4_1 A B C HO2) as [_ HNB].
destruct HO1 as [_ [_ [HB|HB]]]; [assumption|contradiction].
Qed.

Lemma bet2_le2__le1346 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual A B A' B' -> lessEqual B C B' C' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HB1 HB2 HL1 HL2.
destruct (le_comm A B A' B' HL1) as [A0 [HB3 HC1]].
destruct HL2 as [C0 [HB4 HC2]].
apply (l5_6 A0 C0 A' C'); [|apply (l2_11 A0 B' C0 A B C); eBetween|]; Cong.
apply (le_transitivity A0 C0 A0 C');
[apply bet__le1213|apply (bet__le2313 A')]; eBetween.
Qed.

Lemma bet2_le2__le2356 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual A B A' B' -> lessEqual A' C' A C ->
  lessEqual B' C' B C.
Proof.
intros A B C A' B' C' HB1 HB2 HL1 HL2.
destruct (eq_dec_points A B) as [|HAB].
- subst B; apply (le_transitivity B' C' A' C'); [apply (bet__le2313 A')|];
  assumption.
- assert (HA'B' : A' <> B') by (apply (le_diff A B); assumption).
  destruct HL2 as [C0 [HB3 HC1]].
  destruct (l4_5 A' B' C' A C0 HB2 HC1) as [B0 [HB4 [HC2 [HC3 HC4]]]].
  assert (HB0A : B0 <> A) by (intro; treat_equalities; auto).
  assert (HB5 : betweenNonStrict A B B0).
    {
    apply l6_13_1; [|apply (l5_6 A B A' B'); Cong].
    apply (l6_7 A B C B0); [apply bet_out; auto|].
    apply l6_6, bet_out; [assumption|eBetween].
    }
  apply (l5_6 B0 C0 B C); Cong.
  apply (le_transitivity B0 C0 B C0); [apply bet__le2313|apply bet__le1213];
  eBetween.
Qed.

Lemma bet2_le2__le1245 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  lessEqual B C B' C' -> lessEqual A' C' A C ->
  lessEqual A' B' A B.
Proof.
intros A B C A' B' C' HB1 HB2 HL1 HL2.
apply le_comm, (bet2_le2__le2356 C B A C' B' A'); Le; Between.
Qed.

Lemma cong_preserves_bet : forall B A' A0 E D' D0,
  betweenNonStrict B A' A0 -> congruent B A' E D' -> congruent B A0 E D0 ->
  onRay E D' D0 ->
  betweenNonStrict E D' D0.
Proof.
intros B A' A0 E D' D0 HB HC1 HC2 HO; apply l6_13_1; [exact HO|].
apply (l5_6 B A' B A0); [apply bet__le1213|..]; assumption.
Qed.

Lemma out_cong_cong : forall B A A0 E D D0,
  onRay B A A0 -> onRay E D D0 ->
  congruent B A E D -> congruent B A0 E D0 ->
  congruent A A0 D D0.
Proof.
intros B A A0 E D D0 [HAB [HA0B [HB|HB]]] HO HC1 HC2.
- apply (l4_3_1 B A A0 E D D0); [assumption| |assumption..].
  apply (cong_preserves_bet B A A0); assumption.
- apply cong_commutativity, (l4_3_1 B A0 A E D0 D); [assumption| |assumption..].
  apply (cong_preserves_bet B A0 A); [..|apply l6_6]; assumption.
Qed.

Lemma not_out_bet : forall A B C,
  collinear A B C -> ~ onRay B A C -> betweenNonStrict A B C.
Proof.
intros A B C HC HNO; destruct (bet_dec A B C) as [|HNB]; [assumption|].
exfalso; apply HNO, l6_4_2; split; Col.
Qed.

Lemma or_bet_out : forall A B C,
  betweenNonStrict A B C \/ onRay B A C \/ ~ collinear A B C.
Proof.
intros A B C; destruct (col_dec A B C) as [HC|]; [|auto].
destruct (out_dec B A C) as [|HNO]; [auto|left; apply not_out_bet; assumption].
Qed.

Lemma not_bet_out : forall A B C,
  collinear A B C -> ~ betweenNonStrict A B C -> onRay B A C.
Proof. intros A B C HC HNB; apply l6_4_2; split; Col. Qed.

Lemma not_bet_and_out : forall A B C,
  ~ (betweenNonStrict A B C /\ onRay B A C).
Proof.
intros A B C [HB HO]; destruct (l6_4_1 A C B HO) as [_ HNB]; contradiction.
Qed.

(* Unused in GeoCoq. *)
Lemma out_to_bet : forall A B C A' B' C',
  collinear A' B' C' ->
  (onRay B A C <-> onRay B' A' C') ->
  betweenNonStrict A B C ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' HC [_ HO] HB; apply not_out_bet; [assumption|].
intro HO'; apply (not_bet_and_out A B C); split; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma col_out2_col : forall A B C AA CC,
  collinear A B C -> onRay B A AA -> onRay B C CC -> collinear AA B CC.
Proof.
intros A B C AA CC HC HO1 HO2; destruct (bet_dec A B C) as [HB|HNB].
- apply bet_col, (bet_out_out_bet A B C); assumption.
- apply col_permutation_4, out_col, (l6_7 B AA A CC); [apply l6_6, HO1|].
  apply (l6_7 B A C CC); [apply not_bet_out|]; assumption.
Qed.

Lemma bet2_out_out : forall A B C B' C',
  B <> A -> B' <> A -> onRay A C C' ->
  betweenNonStrict A B C -> betweenNonStrict A B' C' ->
  onRay A B B'.
Proof.
intros A B C B' C' HBA HB'A HO HB1 HB2.
apply (l6_7 A B C B'); [apply bet_out; assumption|].
apply (l6_7 A C C' B'); [assumption|apply l6_6, bet_out; assumption].
Qed.

Lemma bet2__out : forall A B C B',
  A <> B -> A <> B' -> betweenNonStrict A B C -> betweenNonStrict A B' C ->
  onRay A B B'.
Proof.
intros A B C B' HAB HAB' HB1 HB2; apply (bet2_out_out A B C B' C); auto.
apply out_trivial; intro; treat_equalities; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma out_bet__out : forall A B P Q,
  betweenNonStrict P Q A -> onRay Q A B -> onRay P A B.
Proof.
intros A B P Q HB [HAQ [HBQ [HB'|HB']]]; [|apply l6_6];
apply bet_out; eBetween; intro; treat_equalities; auto.
Qed.

Lemma segment_reverse : forall A B C,
  betweenNonStrict A B C ->
  exists B', betweenNonStrict A B' C /\ congruent C B' A B.
Proof.
intros A B C HB.
destruct (eq_dec_points A B) as [|HAB];
[subst; exists C; split; Between; Cong|].
destruct (segment_construction_3 C A A B) as [B' [HO HC]];
[intro; treat_equalities; auto|auto|].
exists B'; split; [|exact HC].
apply between_symmetry, (cong_preserves_bet A B C);
[assumption|Cong|Cong|apply l6_6; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma diff_col_ex : forall A B,
  exists C, A <> C /\ B <> C /\ collinear A B C.
Proof.
intros A B; destruct (point_construction_different A B) as [C [HB HBC]].
exists C; repeat split; [intro; treat_equalities; auto|assumption|].
apply bet_col, HB.
Qed.

Lemma diff_bet_ex3 : forall A B C,
  betweenNonStrict A B C ->
  exists D, A <> D /\ B <> D /\ C <> D /\ collinear A B D.
Proof.
intros A B C HB1; destruct (point_construction_different A C) as [D [HB2 HCD]].
exists D; repeat split; [intro; treat_equalities; auto..|].
apply bet_col; eBetween.
Qed.

Lemma diff_col_ex3 : forall A B C,
  collinear A B C ->
  exists D, A <> D /\ B <> D /\ C <> D /\ collinear A B D.
Proof.
intros A B C [HB1|[HB1|HB1]]; [apply diff_bet_ex3; assumption| |].
- destruct (point_construction_different A B) as [D [HB2 HBD]].
  exists D; repeat split; [intro; treat_equalities; auto..|apply bet_col, HB2].
- destruct (point_construction_different C B) as [D [HB2 HBD]].
  exists D; repeat split; [intro; treat_equalities; auto..|].
  apply bet_col; eBetween.
Qed.

(* Unused in GeoCoq. *)
Lemma Out_cases : forall A B C,
  onRay A B C \/ onRay A C B -> onRay A B C.
Proof. intros A B C [HO|HO]; [|apply l6_6]; assumption. Qed.

End T6.