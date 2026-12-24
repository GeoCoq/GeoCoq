Require Export GeoCoq.Main.Annexes.col.

Section T5.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l5_1 : forall A B C D,
  A <> B -> betweenNonStrict A B C -> betweenNonStrict A B D ->
  betweenNonStrict A C D \/ betweenNonStrict A D C.
Proof.
intros A B C D HAB HB1 HB2.
destruct (segment_construction A D C D) as [C' [HB3 HC1]].
destruct (segment_construction A C C D) as [D' [HB4 HC2]].
cut (C = C' \/ D = D');
[intros [HE|HE]; [subst C'; right|subst D'; left]; assumption|].
destruct (segment_construction A C' C B) as [B' [HB5 HC3]].
destruct (segment_construction A D' D B) as [B'' [HB6 HC4]].
assert (HB7 : betweenNonStrict B C D') by eBetween.
assert (HB8 : betweenNonStrict B D' B'') by eBetween.
assert (HB9 : betweenNonStrict B D C') by eBetween.
assert (HB10 : betweenNonStrict B C' B') by eBetween.
assert (HC5 : congruent B C' B'' C)
  by (apply (l2_11 B D C' B'' D' C); eBetween; eCong).
assert (HC6 : congruent B B' B'' B)
  by (apply (l2_11 B C' B' B'' C B); eBetween; Cong).
assert (B'' = B')
  by (apply (construction_uniqueness A B B B''); eBetween; Cong).
subst B''.
assert (HC7 : congruent D' C' D C).
  {
  destruct (eq_dec_points B C) as [|HBC]; [treat_equalities; Cong|].
  apply (five_segment_with_def B C D' C' B' C' D C); [|exact HBC].
  repeat split; eBetween; eCong.
  }
destruct (inner_pasch D' C' A C D) as [E [HB11 HB12]]; [Between..|].
assert (HC8 : congruent E C E C')
  by (apply (l4_2 D E D' C D E D' C'); repeat split; Cong; eCong).
assert (HC9 : congruent E D E D')
  by (apply (l4_2 C E C' D C E C' D'); repeat split; Cong; eCong).
destruct (eq_dec_points C C') as [|HCC']; [left; assumption|right].
assert (HCD' : C <> D') by (intro; treat_equalities; auto).
destruct (segment_construction C' C C D') as [P [HB13 HC10]].
destruct (segment_construction D' C C E) as [R [HB14 HC11]].
destruct (segment_construction P R R P) as [Q [HB15 HC12]].
assert (HC13 : congruent R P E D').
  {
  apply (five_segment_with_def D' C R P P C E D'); [|intro; apply HCD'; auto].
  repeat split; eBetween; Cong.
  }
assert (HC14 : congruent D' D P Q)
  by (apply (l2_11 D' E D P R Q); Between; eCong).
assert (HC15 : congruent C Q C D).
  {
  destruct (eq_dec_points D' E) as [|HD'E]; [treat_equalities; Cong|].
  apply cong_4321, (five_segment_with_def D' E D C P R Q C); [|exact HD'E].
  repeat split; eBetween; eCong.
  }
assert (HC16 : congruent C P C Q) by eCong.
assert (HC17 : congruent D' P D' Q)
  by (apply (l4_17 R C); [intro; treat_equalities; auto|Col|Cong..]).
assert (HC18 : congruent B P B Q)
  by (apply (l4_17 C D'); [auto|right; right; exact HB7|Cong..]).
assert (HC19 : congruent B' P B' Q)
  by (apply (l4_17 C D'); [auto|left; eBetween|Cong..]).
assert (HC20 : congruent C' P C' Q)
  by (apply (l4_17 B B'); [intro; treat_equalities; auto|Col|Cong..]).
assert (HC21 : congruent P P P Q) by (apply (l4_17 C C'); Col).
treat_equalities; reflexivity.
Qed.

Lemma l5_2 : forall A B C D,
  A <> B -> betweenNonStrict A B C -> betweenNonStrict A B D ->
  betweenNonStrict B C D \/ betweenNonStrict B D C.
Proof.
intros A B C D HAB HB1 HB2.
destruct (l5_1 A B C D HAB HB1 HB2); [left|right]; eBetween.
Qed.

Lemma segment_construction_2 : forall A Q B C,
  A <> Q ->
  exists X, (betweenNonStrict Q A X \/ betweenNonStrict Q X A) /\
            congruent Q X B C.
Proof.
intros A Q B C HAQ.
destruct (segment_construction A Q A Q) as [A' [HB1 HC1]].
destruct (segment_construction A' Q B C) as [X [HB2 HC2]].
exists X; split; [|exact HC2].
apply (l5_2 A' Q); [intro; treat_equalities; auto|Between..].
Qed.

Lemma l5_3 : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict A C D ->
  betweenNonStrict A B C \/ betweenNonStrict A C B.
Proof.
intros A B C D HB1 HB2.
destruct (point_construction_different D A) as [P [HB3 HAP]].
apply (l5_2 P A B C); [auto|eBetween..].
Qed.

Lemma l5_5_1 : forall A B C D,
  lessEqual A B C D -> exists X, betweenNonStrict A B X /\ congruent A X C D.
Proof.
intros A B C D [Y [HB1 HC1]].
destruct (l4_14 C Y D A B) as [X HCong3];
[apply bet_col, HB1|apply cong_symmetry, HC1|].
exists X; split; [apply (l4_6 C Y D A B X); assumption|].
destruct HCong3 as [_ [HC2 _]]; apply cong_symmetry, HC2.
Qed.

Lemma l5_5_2 : forall A B C D,
  (exists X, betweenNonStrict A B X /\ congruent A X C D) -> lessEqual A B C D.
Proof.
intros A B C D [X [HB1 HC1]].
destruct (l4_14 A X B C D) as [Y HCong3];
[apply col_permutation_5, bet_col, HB1|exact HC1|].
apply cong_3_swap_2 in HCong3.
exists Y; split; [apply (l4_6 A B X C Y D); assumption|].
destruct HCong3 as [HC2 _]; exact HC2.
Qed.

Lemma l5_6 : forall A B C D A' B' C' D',
  lessEqual A B C D -> congruent A B A' B' -> congruent C D C' D' ->
  lessEqual A' B' C' D'.
Proof.
intros A B C D A' B' C' D' [Y [HB1 HC1]] HC2 HC3.
destruct (l4_5 C Y D C' D' HB1 HC3) as [Z [HB2 [HC4 [HC5 HC6]]]].
exists Z; split; [exact HB2|eCong].
Qed.

Lemma le_reflexivity : forall A B,
  lessEqual A B A B.
Proof. intros A B; exists B; split; [Between|Cong]. Qed.

Lemma le_transitivity : forall A B C D E F,
  lessEqual A B C D -> lessEqual C D E F -> lessEqual A B E F.
Proof.
intros A B C D E F [Y [HB1 HC1]] [Z [HB2 HC2]].
destruct (l4_5 C Y D E Z HB1 HC2) as [P [HB3 [HC3 [HC4 HC5]]]].
exists P; split; [eBetween|eCong].
Qed.

Lemma between_cong : forall A B C,
  betweenNonStrict A C B -> congruent A C A B -> C = B.
Proof.
intros A B C HB1 HC.
assert (HB2 : betweenNonStrict A B C)
  by (apply (l4_6 A C B); repeat split; Cong).
apply (between_equality C B A); Between.
Qed.

Lemma le_anti_symmetry : forall A B C D,
  lessEqual A B C D -> lessEqual C D A B -> congruent A B C D.
Proof.
intros A B C D [Y [HB1 HC1]] HL.
destruct (l5_5_1 C D A B HL) as [T [HB2 HC2]].
assert (HE : Y = T) by (apply (between_cong C T Y); [eBetween|eCong]).
subst Y; assert (HE : T = D) by (eapply between_equality; eBetween).
subst T; Cong.
Qed.

Lemma le_trivial : forall A C D,
  lessEqual A A C D.
Proof. intros A C D; exists C; split; [Between|Cong]. Qed.

Lemma le_cases : forall A B C D,
  lessEqual A B C D \/ lessEqual C D A B.
Proof.
intros A B C D.
destruct (eq_dec_points B A) as [|HBA]; [subst B; left; apply le_trivial|].
destruct (segment_construction_2 B A C D HBA) as [X [[HB|HB] HC]].
- left; apply l5_5_2; exists X; split; assumption.
- right; exists X; split; Cong.
Qed.

Lemma le_zero : forall A B C,
  lessEqual A B C C -> A = B.
Proof.
intros A B C HL.
assert (HC : congruent A B C C)
  by (apply le_anti_symmetry; [|apply le_trivial]; auto).
treat_equalities; reflexivity.
Qed.

Lemma cong__le : forall A B C D,
  congruent A B C D -> lessEqual A B C D.
Proof. intros A B C D HC; exists D; split; [Between|Cong]. Qed.

Lemma cong__le3412 : forall A B C D,
  congruent A B C D -> lessEqual C D A B.
Proof. intros A B C D HC; apply cong__le; Cong. Qed.

Lemma le1221 : forall A B,
  lessEqual A B B A.
Proof. intros A B; apply cong__le; Cong. Qed.

Lemma le_left_comm : forall A B C D,
  lessEqual A B C D -> lessEqual B A C D.
Proof.
intros A B C D HL; apply (le_transitivity B A A B C D); [apply le1221|exact HL].
Qed.

Lemma le_right_comm : forall A B C D,
  lessEqual A B C D -> lessEqual A B D C.
Proof.
intros A B C D HL; apply (le_transitivity A B C D D C); [exact HL|apply le1221].
Qed.

Lemma le_comm : forall A B C D,
  lessEqual A B C D -> lessEqual B A D C.
Proof. intros A B C D HL; apply le_left_comm, le_right_comm; exact HL. Qed.

Lemma ge_left_comm : forall A B C D,
  greaterEqual A B C D -> greaterEqual B A C D.
Proof. intros A B C D HG; apply le_right_comm; exact HG. Qed.

Lemma ge_right_comm : forall A B C D,
  greaterEqual A B C D -> greaterEqual A B D C.
Proof. intros A B C D HG; apply le_left_comm; exact HG. Qed.

Lemma ge_comm : forall A B C D,
  greaterEqual A B C D -> greaterEqual B A D C.
Proof. intros A B C D HG; apply ge_left_comm, ge_right_comm; exact HG. Qed.

Lemma lt_right_comm : forall A B C D,
  lessThan A B C D -> lessThan A B D C.
Proof.
intros A B C D [HL HNC].
split; [apply le_right_comm; exact HL|intro HC; apply HNC; Cong].
Qed.

Lemma lt_left_comm : forall A B C D,
  lessThan A B C D -> lessThan B A C D.
Proof.
intros A B C D [HL HNC].
split; [apply le_left_comm; exact HL|intro HC; apply HNC; Cong].
Qed.

Lemma lt_comm : forall A B C D,
  lessThan A B C D -> lessThan B A D C.
Proof. intros A B C D HL; apply lt_left_comm, lt_right_comm; exact HL. Qed.

Lemma gt_left_comm : forall A B C D,
  greaterThan A B C D -> greaterThan B A C D.
Proof. intros A B C D HG; apply lt_right_comm; exact HG. Qed.

Lemma gt_right_comm : forall A B C D,
  greaterThan A B C D -> greaterThan A B D C.
Proof. intros A B C D HG; apply lt_left_comm; exact HG. Qed.

Lemma gt_comm : forall A B C D,
  greaterThan A B C D -> greaterThan B A D C.
Proof. intros A B C D HG; apply gt_left_comm, gt_right_comm; exact HG. Qed.

Lemma l5_12_a : forall A B C,
  betweenNonStrict A B C -> lessEqual A B A C /\ lessEqual B C A C.
Proof.
intros A B C HB; split; [exists B; split; [exact HB|Cong]|].
apply le_comm; exists B; split; [Between|Cong].
Qed.

Lemma bet__le1213 : forall A B C,
  betweenNonStrict A B C -> lessEqual A B A C.
Proof. intros A B C HB; exact (proj1 (l5_12_a A B C HB)). Qed.

Lemma bet__le2313 : forall A B C,
  betweenNonStrict A B C -> lessEqual B C A C.
Proof. intros A B C HB; exact (proj2 (l5_12_a A B C HB)). Qed.

Lemma bet__lt1213 : forall A B C,
  B <> C -> betweenNonStrict A B C -> lessThan A B A C.
Proof.
intros A B C HBC HB; split; [apply bet__le1213, HB|].
intro HC; apply HBC, (between_cong A); assumption.
Qed.

Lemma bet__lt2313 : forall A B C,
  A <> B -> betweenNonStrict A B C -> lessThan B C A C.
Proof. intros A B C H H0; apply lt_comm, bet__lt1213; Between. Qed.

Lemma l5_12_b : forall A B C,
  collinear A B C -> lessEqual A B A C -> lessEqual B C A C ->
  betweenNonStrict A B C.
Proof.
intros A B C [HB|[HB|HB]] HL1 HL2; [exact HB| |].
- assert (HC : congruent A B A C)
    by (apply (le_anti_symmetry A B A C HL1), le_comm, (bet__le2313 B C A HB)).
  assert (C = B) by (apply (between_cong A B C); Between; Cong).
  subst C; Between.
- assert (HC : congruent B C A C)
    by (apply le_anti_symmetry; [exact HL2|apply (bet__le2313 B A C); Between]).
  assert (A = B) by (apply (between_cong C B A); Cong).
  subst A; Between.
Qed.

Lemma lt__le : forall A B C D,
  lessThan A B C D -> lessEqual A B C D.
Proof. intros A B C D [HL _]; exact HL. Qed.

Lemma lt1123 : forall A B C,
  B <> C -> lessThan A A B C.
Proof.
intros A B C HBC; split; [apply le_trivial|intro HC; treat_equalities; auto].
Qed.

End T5.

#[global]
Hint Resolve le_reflexivity le_anti_symmetry le_trivial le_zero cong__le
             cong__le3412 le1221 le_left_comm le_right_comm le_comm lt__le
             bet__le1213 bet__le2313 lt_left_comm lt_right_comm lt_comm
             bet__lt1213 bet__lt2313 lt1123 ge_left_comm ge_right_comm ge_comm
             gt_left_comm gt_right_comm gt_comm : le.

Ltac Le := auto with le.