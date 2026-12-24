Require Export GeoCoq.Main.Tarski_dev.Ch05_bet_le.

(** Results about betweenness and the comparison of segments that are not in
    chapter 5 of SST. *)

Section T5.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma bet3__bet : forall A B C D E,
  betweenNonStrict A B E -> betweenNonStrict A D E -> betweenNonStrict B C D ->
  betweenNonStrict A C E.
Proof.
intros A B C D E HB1 HB2 HB3.
destruct (l5_3 A B D E HB1 HB2); eBetween.
Qed.

Lemma le_bet : forall A B C D,
  lessEqual C D A B -> exists X, betweenNonStrict A X B /\ congruent A X C D.
Proof. intros A B C D [X [HB HC]]; exists X; split; Cong. Qed.

Lemma between_cong_2 : forall A B D E,
  betweenNonStrict A D B -> betweenNonStrict A E B -> congruent A D A E ->
  D = E.
Proof.
intros A B D E HB1 HB2 HC.
apply (cong3_bet_eq A E B D); repeat split; Cong.
apply (l4_2 B E A B B D A B); repeat split; Cong; Between.
Qed.

Lemma between_cong_3 : forall A B D E,
  A <> B -> betweenNonStrict A B D -> betweenNonStrict A B E ->
  congruent B D B E ->
  D = E.
Proof.
intros A B D E HAB HB1 HB2 HC.
destruct (l5_2 A B D E HAB HB1 HB2) as [HB3|HB3];
[apply (between_cong B)|symmetry; apply (between_cong B)]; Cong.
Qed.

Lemma cong_dec : forall A B C D,
  congruent A B C D \/ ~ congruent A B C D.
Proof.
intros A B C D.
destruct (eq_dec_points B A) as [|HBA]; [subst B|].
- destruct (eq_dec_points C D) as [|HCD]; [subst D; left; Cong|].
  right; intro HC; apply HCD, (cong_reverse_identity A C D HC).
- destruct (segment_construction_2 B A C D HBA) as [D' [HB HC1]].
  destruct (eq_dec_points B D') as [|HBD']; [subst D'; left; exact HC1|].
  right; intro HC2; apply HBD'.
  assert (HC3 : congruent A D' A B) by eCong.
  destruct HB as [HB|HB]; [|symmetry]; apply (between_cong A); Cong.
Qed.

Lemma bet_dec : forall A B C,
  betweenNonStrict A B C \/ ~ betweenNonStrict A B C.
Proof.
intros A B C.
destruct (segment_construction A B B C) as [C' [HB HC]].
destruct (eq_dec_points C C') as [|HCC']; [subst C'; left; exact HB|].
destruct (eq_dec_points A B) as [|HAB]; [subst B; left; Between|].
right; intro HB'; apply HCC', (between_cong_3 A B); Cong.
Qed.

Lemma col_dec : forall A B C,
  collinear A B C \/ ~ collinear A B C.
Proof.
intros A B C; unfold collinear.
destruct (bet_dec A B C), (bet_dec B C A), (bet_dec C A B); tauto.
Qed.

Lemma le_diff : forall A B C D,
  A <> B -> lessEqual A B C D -> C <> D.
Proof. intros A B C D HAB HL HCD; subst D; apply HAB, (le_zero A B C HL). Qed.

Lemma lt_diff : forall A B C D,
  lessThan A B C D -> C <> D.
Proof.
intros A B C D [HL HNC] HCD; subst D.
assert (A = B) by (apply (le_zero A B C HL)); subst B; apply HNC; Cong.
Qed.

Lemma bet_cong_eq : forall A B C D,
  betweenNonStrict A B C -> betweenNonStrict A C D -> congruent B C A D ->
  C = D /\ A = B.
Proof.
intros A B C D HB1 HB2 HC.
assert (HCD : C = D).
  {
  assert (HL1 : lessEqual A C A D) by (apply l5_5_2; exists D; split; Cong).
  assert (HL2 : lessEqual C B C A)
    by (apply l5_5_2; exists A; split; Between; Cong).
  apply (between_cong A D C HB2), le_anti_symmetry; [assumption|].
  apply (l5_6 C B C A); Cong.
  }
subst D; split; [reflexivity|symmetry].
apply (between_cong C A B); Between; Cong.
Qed.

Lemma cong2_lt__lt : forall A B C D A' B' C' D',
  lessThan A B C D -> congruent A B A' B' -> congruent C D C' D' ->
  lessThan A' B' C' D'.
Proof.
intros A B C D A' B' C' D' [HL HNC] HC1 HC2.
split; [apply (l5_6 A B C D); auto|intro HC3; apply HNC].
apply (cong_transitivity A B A' B'); [Cong|].
apply (cong_transitivity A' B' C' D'); Cong.
Qed.

Lemma fourth_point : forall A B C P,
  collinear A B P -> betweenNonStrict A B C ->
  betweenNonStrict P A B \/ betweenNonStrict A P B \/
  betweenNonStrict B P C \/ betweenNonStrict B C P.
Proof.
intros A B C P Hnd2 Hnd3.
destruct (eq_dec_points A B) as [HndD0|HndD0]; [treat_equalities; finish|].
destruct (eq_dec_points B C) as [HndD1|HndD1]; [treat_equalities; finish|].
revert A B C P HndD0 HndD1 Hnd2 Hnd3.

intros A B C P HAB HBC [HB1|[HB1|HB1]] HB2.
- destruct (l5_2 A B C P HAB HB2 HB1); [right; right; right|right; right; left];
  assumption.
- right; left; Between.
- left; exact HB1.
Qed.

Lemma third_point : forall A B P,
  collinear A B P ->
  betweenNonStrict P A B \/ betweenNonStrict A P B \/ betweenNonStrict A B P.
Proof. intros A B P [HB|[HB|HB]]; [right; right|right; left|left]; Between. Qed.

Lemma bet_le_eq : forall A B C,
  betweenNonStrict A B C -> lessEqual A C B C -> A = B.
Proof.
intros A B C HB HL.
symmetry; apply (between_cong C A B); Between.
apply cong_4321, le_anti_symmetry; [exact HL|].
apply le_comm, l5_5_2; exists A; split; [Between|Cong].
Qed.

Lemma or_lt_cong_gt : forall A B C D,
  lessThan A B C D \/ greaterThan A B C D \/ congruent A B C D.
Proof.
intros A B C D.
destruct (cong_dec A B C D) as [|HNC]; [right; right; assumption|].
destruct (le_cases A B C D) as [HL|HL]; [left; split; assumption|].
right; left; split; [assumption|intro; apply HNC; Cong].
Qed.

Lemma le1234_lt__lt : forall A B C D E F,
  lessEqual A B C D -> lessThan C D E F -> lessThan A B E F.
Proof.
intros A B C D E F HL1 [HL2 HNC].
split; [apply (le_transitivity A B C D); assumption|].
intro HC; apply HNC, le_anti_symmetry; [exact HL2|apply (l5_6 A B C D); Cong].
Qed.

Lemma le3456_lt__lt : forall A B C D E F,
  lessThan A B C D -> lessEqual C D E F -> lessThan A B E F.
Proof.
intros A B C D E F [HL1 HNC] HL2.
split; [apply (le_transitivity A B C D); assumption|].
intro HC; apply HNC, le_anti_symmetry; [exact HL1|apply (l5_6 C D E F); Cong].
Qed.

Lemma lt_transitivity : forall A B C D E F,
  lessThan A B C D -> lessThan C D E F -> lessThan A B E F.
Proof.
intros A B C D E F HL1 HL2.
apply (le1234_lt__lt A B C D); [apply lt__le|]; assumption.
Qed.

Lemma not_and_lt : forall A B C D,
  ~ (lessThan A B C D /\ lessThan C D A B).
Proof.
intros A B C D [[HL1 HNC] [HL2 _]]; apply HNC, le_anti_symmetry; assumption.
Qed.

Lemma nlt : forall A B,
  ~ lessThan A B A B.
Proof. intros A B HL; apply (not_and_lt A B A B); split; assumption. Qed.

Lemma le__nlt : forall A B C D,
  lessEqual A B C D -> ~ lessThan C D A B.
Proof.
intros A B C D HL1 [HL2 HNC]; apply HNC, le_anti_symmetry; assumption.
Qed.

Lemma cong__nlt : forall A B C D,
  congruent A B C D -> ~ lessThan A B C D.
Proof. intros A B C D HC; apply le__nlt, cong__le; Cong. Qed.

Lemma nlt__le : forall A B C D,
  ~ lessThan A B C D -> lessEqual C D A B.
Proof.
intros A B C D HNL.
destruct (le_cases A B C D) as [HL|HL]; [|exact HL].
destruct (cong_dec C D A B) as [HC|HNC]; [apply cong__le; exact HC|].
exfalso; apply HNL; split; Cong.
Qed.

Lemma lt__nle : forall A B C D,
  lessThan A B C D -> ~ lessEqual C D A B.
Proof. intros A B C D HL1 HL2; exact (le__nlt C D A B HL2 HL1). Qed.

Lemma nle__lt : forall A B C D,
  ~ lessEqual A B C D -> lessThan C D A B.
Proof.
intros A B C D HNL.
destruct (le_cases A B C D) as [HL|HL]; [contradiction|].
split; [exact HL|intro HC; apply HNL, cong__le; Cong].
Qed.

Lemma bet2_le2__le : forall O o A B a b,
  betweenNonStrict a o b -> betweenNonStrict A O B ->
  lessEqual o a O A -> lessEqual o b O B ->
  lessEqual a b A B.
Proof.
intros O o A B a b HB1 HB2 HL1 HL2.
destruct (eq_dec_points A O) as [|HAO].
- subst A; assert (o = a) by (apply (le_zero o a O HL1)); subst; auto.
- destruct (eq_dec_points B O) as [|HBO].
  + subst B; assert (o = b) by (apply (le_zero o b O HL2)); subst.
    apply le_comm; exact HL1.
  + destruct (segment_construction A O b o) as [b' [HB3 HC1]].
    destruct (segment_construction B O a o) as [a' [HB4 HC2]].
    destruct HL1 as [a'' [HB5 HC3]].
    assert (a' = a'')
      by (apply (construction_uniqueness B O a o a' a'' HBO); eBetween; Cong).
    subst a''; destruct HL2 as [b'' [HB6 HC4]].
    assert (b' = b'')
      by (apply (construction_uniqueness A O b o b' b'' HAO); eBetween; Cong).
    subst b''; apply (l5_6 a' b' A B a b A B);
    [|apply (l2_11 a' O b' a o b); eBetween|]; Cong.
    apply (le_transitivity a' b' a' B A B);
    [exists b'|apply le_comm; exists a']; split; [|Cong| |Cong]; eBetween.
Qed.

End T5.