Require Export GeoCoq.Main.Annexes.bet.
Require Export GeoCoq.Main.Tactics.CongR.

Section T3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l4_2 : forall A B C D A' B' C' D',
  IFSC A B C D A' B' C' D' -> congruent B D B' D'.
Proof.
intros A B C D A' B' C' D' [HB1 [HB2 [HC1 [HC2 [HC3 HC4]]]]].
destruct (eq_dec_points A C) as [|HAC]; [treat_equalities; assumption|].
destruct (point_construction_different A C) as [E [HB3 HCE]].
destruct (segment_construction A' C' C E) as [E' [HB4 HC5]].
apply (five_segment_with_def E C B D E' C' B' D'); [|auto].
split; [|split]; [eBetween..|].
split; [|split; [|split]]; Cong.
apply (five_segment_with_def A C E D A' C' E' D'); [|auto].
repeat split; Cong.
Qed.

Lemma l4_3 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent A C A' C' -> congruent B C B' C' ->
  congruent A B A' B'.
Proof.
intros A B C A' B' C' HB1 HB2 HC1 HC2.
apply cong_commutativity, (l4_2 A B C A A' B' C' A').
repeat split; Cong.
Qed.

Lemma l4_5 : forall A B C A' C',
  betweenNonStrict A B C -> congruent A C A' C' ->
  exists B', betweenNonStrict A' B' C' /\ congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' C' HB1 HC1.
destruct (point_construction_different C' A') as [D' [HB2 HA'D']].
destruct (segment_construction D' A' A B) as [B'  [HB3 HC2]].
destruct (segment_construction D' B' B C) as [C'' [HB4 HC3]].
cut (C'' = C'); [intro; subst C''; exists B'; split; [eBetween|split; Cong]|].
apply (construction_uniqueness D' A' A C); auto; [eBetween| |eBetween|Cong].
now apply (l2_11 A' B' C'' A B C); eBetween.
Qed.

Lemma l4_6 : forall A B C A' B' C',
  betweenNonStrict A B C -> congruentTriangles A B C A' B' C' ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' HB1 [HC1 [HC2 HC3]].
destruct (l4_5 A B C A' C' HB1 HC2) as [B'' [HB2 [HC4 [HC5 HC6]]]].
cut (congruent B'' B'' B'' B'); [intro; treat_equalities; Between|].
apply (l4_2 A' B'' C' B'' A' B'' C' B').
split; [|split]; [Between..|split; [|split]; [Cong..|split; eCong]].
Qed.

End T3.

Ltac congr :=
  let tpoint := constr:(Tpoint) in
  let cong := constr:(congruent) in
    Cong_refl tpoint cong.

Ltac CongR := treat_equalities; unfold midpoint in *; spliter; Cong; congr.