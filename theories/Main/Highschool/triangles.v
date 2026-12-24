Require Export GeoCoq.Main.Annexes.parallel.
Require Export GeoCoq.Main.Annexes.perp_bisect.

Section Triangles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Section ABC.

Variable A B C : Tpoint.

Definition isosceles A B C := congruent A B B C.

(* Unused in GeoCoq. *)
Lemma isosceles_sym :
  isosceles A B C -> isosceles C B A.
Proof.
intro HIso; unfold isosceles in *; Cong.
Qed.

Lemma isosceles_conga :
  A <> C -> A <> B -> isosceles A B C ->
  congruentAngles C A B A C B.
Proof.
intros HAC HAB HIso.
apply cong3_conga; [auto|auto|repeat split; unfold isosceles in *; Cong].
Qed.

Lemma conga_isosceles :
  ~ collinear A B C -> congruentAngles C A B A C B ->
  isosceles A B C.
Proof.
intros HNCol HConga.
assert (HCong : congruent B A B C) by (apply l11_44_1_b; [Col|CongA]).
unfold isosceles; Cong.
Qed.

(** In a triangle isosceles in A the altitude wrt. A, is also the bisector and
    median. *)

Lemma isosceles_foot__midpoint_conga : forall H,
  isosceles A B C -> collinear H A C -> perpendicular H B A C ->
  ~ collinear A B C /\ A <> H /\ C <> H /\ midpoint H A C /\
  congruentAngles H B A H B C.
Proof.
intros H HIso HCol HPerp.
destruct (perp_distinct H B A C HPerp) as [HHB HAC].
assert (HNCol : ~ collinear A B C).
  {
  intro HColB.
  destruct (perp_not_col2 H B A C HPerp) as [HN|HN]; apply HN; ColR.
  }
assert (HAH : A <> H).
  {
  intro; subst H.
  destruct (l11_46 B A C) as [HLt _];
  [auto|auto|left; apply perp_per_2; Perp|].
  apply (cong__nlt A B B C); assumption.
  }
assert (HCH : C <> H).
  {
  intro; subst H.
  destruct (l11_46 B C A) as [HLt _];
  [auto|auto|left; apply perp_per_2; Perp|].
  apply (cong__nlt C B B A); [Cong|assumption].
  }
assert (HPerpAt : perpendicularAt H A C B H)
  by (apply l8_14_2_1b_bis; Col; Perp).
assert (HPer1 : rightAngle A H B) by (apply perp_in_per_1 with C H; assumption).
assert (HPer2 : rightAngle C H B) by (apply perp_in_per_3 with A H; assumption).
destruct (cong2_per2__cong_conga2 A H B C H B) as [HCong [_ HConga]];
[auto|auto|assumption|assumption|unfold isosceles in *; Cong|Cong|].
do 3 (split; [assumption|]); split; [|assumption].
apply l7_20_bis; [auto|Col|Cong].
Qed.

Definition equilateral A B C :=
  congruent A B B C /\ congruent B C C A.

Definition equilateralNdg A B C :=
  equilateral A B C /\ A <> B.

Lemma equilateral_strict_equilateral :
  equilateralNdg A B C -> equilateral A B C.
Proof.
intros [HEq _]; assumption.
Qed.

Lemma equilateral_cong :
  equilateral A B C ->
  congruent A B B C /\ congruent B C C A /\ congruent C A A B.
Proof.
intros [HCong1 HCong2].
split; [assumption|split; [assumption|]].
apply cong_transitivity with B C; Cong.
Qed.

Lemma equilateral_rot :
  equilateral A B C -> equilateral B C A.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; Cong.
Qed.

Lemma equilateral_swap :
  equilateral A B C -> equilateral B A C.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; Cong.
Qed.

Lemma equilateral_rot_2 :
  equilateral A B C -> equilateral C B A.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; Cong.
Qed.

Lemma equilateral_swap_2 :
  equilateral A B C -> equilateral A C B.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; Cong.
Qed.

Lemma equilateral_swap_rot :
  equilateral A B C -> equilateral C A B.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; Cong.
Qed.

Hint Resolve equilateral_swap equilateral_swap_2
     equilateral_swap_rot equilateral_rot equilateral_rot_2 : equilateral.

Lemma equilateral_isosceles_1 :
  equilateral A B C -> isosceles A B C.
Proof.
intros [HCong _]; assumption.
Qed.

Lemma equilateral_isosceles_2 :
  equilateral A B C -> isosceles B C A.
Proof.
intros [_ HCong]; assumption.
Qed.

Lemma equilateral_isosceles_3 :
  equilateral A B C -> isosceles C A B.
Proof.
intro HEq; destruct (equilateral_cong HEq) as [_ [_ HCong]]; assumption.
Qed.

Hint Resolve equilateral_isosceles_1 equilateral_isosceles_2
     equilateral_isosceles_3 : equilateral.

Lemma equilateral_strict_neq :
  equilateralNdg A B C ->
  A <> B /\ B <> C /\ A <> C.
Proof.
intros [HEq HAB].
destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
split; [assumption|split; intro; treat_equalities; auto].
Qed.

Hint Resolve equilateral_strict_neq : equilateral.

Lemma equilateral_strict_swap_1 :
  equilateralNdg A B C -> equilateralNdg A C B.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _]; split; auto with equilateral.
Qed.

Lemma equilateral_strict_swap_2 :
  equilateralNdg A B C -> equilateralNdg B A C.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _]; split; auto with equilateral.
Qed.

Lemma equilateral_strict_swap_3 :
  equilateralNdg A B C -> equilateralNdg B C A.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _]; split; auto with equilateral.
Qed.

Lemma equilateral_strict_swap_4 :
  equilateralNdg A B C -> equilateralNdg C A B.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _]; split; auto with equilateral.
Qed.

Lemma equilateral_strict_swap_5 :
  equilateralNdg A B C -> equilateralNdg C B A.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _]; split; auto with equilateral.
Qed.

Hint Resolve equilateral_strict_swap_1 equilateral_strict_swap_2
     equilateral_strict_swap_3 equilateral_strict_swap_4
     equilateral_strict_swap_5 : equilateral.

(* Unused in GeoCoq. *)
Lemma equilateral_strict__not_col :
  equilateralNdg A B C -> ~ collinear A B C.
Proof.
intros HEq HCol.
destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
destruct HEq as [HEq _].
destruct (equilateral_cong HEq) as [HCong1 [HCong2 HCong3]].
apply midpoint_not_midpoint with C A B; [auto|..];
apply l7_20_bis; Col; Cong.
Qed.

Lemma equilateral_strict_conga_1 :
  equilateralNdg A B C -> congruentAngles C A B A C B.
Proof.
intro HEq; destruct (equilateral_strict_neq HEq) as [HAB [HBC HAC]].
apply isosceles_conga; [assumption|assumption|].
apply equilateral_isosceles_1, equilateral_strict_equilateral, HEq.
Qed.

End ABC.

(* Unused in GeoCoq. *)
Lemma equilateral_strict_conga_2 : forall A B C,
  equilateralNdg A B C -> congruentAngles B A C A B C.
Proof.
intros A B C HEq.
apply equilateral_strict_conga_1, equilateral_strict_swap_1, HEq.
Qed.

(* Unused in GeoCoq. *)
Lemma equilateral_strict_conga_3 : forall A B C,
  equilateralNdg A B C -> congruentAngles C B A B C A.
Proof.
intros A B C HEq.
apply equilateral_strict_conga_1, equilateral_strict_swap_2, HEq.
Qed.

(* Unused in GeoCoq. *)
Lemma conga3_equilateral : forall A B C,
  ~ collinear A B C ->
  congruentAngles B A C A B C -> congruentAngles A B C B C A ->
  equilateral A B C.
Proof.
intros A B C HNCol HConga1 HConga2.
assert (HIso1 : isosceles B C A) by (apply conga_isosceles; CongA; Col).
assert (HIso2 : isosceles C A B) by (apply conga_isosceles; CongA; Col).
unfold isosceles in *; split; Cong.
apply cong_transitivity with C A; Cong.
Qed.

End Triangles.