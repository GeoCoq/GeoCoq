(** * Full angles: the synthetic definition and the coordinates

    [equalLineAngles] (defined in [line_angles_ratios.v] with a reflection) is
    equivalent to the characterization [FA] in coordinates of
    [full_angles_coordinates.v], for any orthonormal grid.  Hence the properties of
    full angles proved for [FA] hold for [equalLineAngles]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section Full_angles_GeoCoq_grid.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing'' : ringF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation vx := (vx SS U1 U2 og).
Local Notation vy := (vy SS U1 U2 og).
Local Notation cx := (cx SS U1 U2 og).
Local Notation cy := (cy SS U1 U2 og).
Local Notation FA := (FA SS U1 U2 og).

Lemma neq_sqnF : forall A B, A <> B -> ~ sqnF (vx A B) (vy A B) =F= 0.
Proof. intros A B HAB; apply (neq_sqn SS U1 U2 og A B), HAB. Qed.

Lemma parallel_crossF : forall A B C D,
  parallel A B C D -> crossF (vx A B) (vy A B) (vx C D) (vy C D) =F= 0.
Proof.
intros A B C D HPar; apply (parallel_fcross SS U1 U2 og) in HPar.
destruct HPar as [_ [_ HC]]; exact HC.
Qed.

Lemma crossF_parallel : forall A B C D, A <> B -> C <> D ->
  crossF (vx A B) (vy A B) (vx C D) (vy C D) =F= 0 -> parallel A B C D.
Proof.
intros A B C D HAB HCD HC; apply (parallel_fcross SS U1 U2 og).
split; [assumption|split; [assumption|exact HC]].
Qed.

(** The vector A'B' is the image of the vector AB by the linear part of the
    reflection about MN. *)
Lemma reflection_reflF : forall M N A B A' B', M <> N ->
  reflection A' A M N -> reflection B' B M N ->
  reflF (vx M N) (vy M N) (vx A B) (vy A B) (vx A' B') (vy A' B').
Proof.
intros M N A B A' B' HMN HA HB.
destruct (reflection_coords SS U1 U2 og M N A A' HMN HA) as [HA1 HA2].
destruct (reflection_coords SS U1 U2 og M N B B' HMN HB) as [HB1 HB2].
revert HA1 HA2 HB1 HB2; unfold reflF, full_angles_coordinates.vx, full_angles_coordinates.vy,
  dotF, crossF; intros; split; nsatz.
Qed.

Lemma equalLineAngles__FA : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> FA A B C D E F G H.
Proof.
intros A B C D E F G H
  [HAB [HCD [HEF [HGH [M [N [A' [B' [C' [D' [HMN [HA [HB [HC [HD [HP1 HP2]]]]]]]]]]]]]]]].
split; [assumption|split; [assumption|split; [assumption|split; [assumption|]]]].
apply (reflF_FAeqF (vx M N) (vy M N) _ _ (vx A' B') (vy A' B') _ _ (vx C' D') (vy C' D'));
  [apply neq_sqnF, HMN|apply reflection_reflF; assumption
  |apply reflection_reflF; assumption|apply parallel_crossF, HP1
  |apply parallel_crossF, HP2].
Qed.

(** If the reflection about MN maps the line AB to a line parallel to GH,
    and if the full angle from AB to CD is the full angle from EF to GH,
    then it maps the line CD to a line parallel to EF. *)
Lemma FA_reflection_parallel : forall A B C D E F G H M N A' B' C' D',
  FA A B C D E F G H -> M <> N ->
  reflection A' A M N -> reflection B' B M N ->
  reflection C' C M N -> reflection D' D M N ->
  parallel A' B' G H -> parallel C' D' E F.
Proof.
intros A B C D E F G H M N A' B' C' D' [HAB [HCD [HEF [HGH HFA]]]] HMN
       HA HB HC HD HPar.
assert (HC'D' : C' <> D').
  {
  intro; subst D'; apply HCD, cong_reverse_identity with C'.
  apply cong_symmetry, (l10_10 M N); assumption.
  }
apply crossF_parallel; [assumption|assumption|].
apply (FAeqF_reflF (vx M N) (vy M N) (vx A B) (vy A B) (vx A' B') (vy A' B')
                   (vx C D) (vy C D) (vx C' D') (vy C' D') (vx E F) (vy E F)
                   (vx G H) (vy G H));
  [apply neq_sqnF, HMN|apply neq_sqnF, HAB|apply neq_sqnF, HGH
  |apply reflection_reflF; assumption|apply reflection_reflF; assumption
  |apply parallel_crossF, HPar|exact HFA].
Qed.

(** The reflection about the bisector AN of the angle BAQ, with AB = AQ, maps
    the line AB to a line parallel to AQ. *)
Lemma reflection_isosceles : forall A B Q N A' B',
  A <> N -> midpoint N B Q -> congruent A B A Q ->
  reflection A' A A N -> reflection B' B A N ->
  crossF (vx A' B') (vy A' B') (vx A Q) (vy A Q) =F= 0.
Proof.
intros A B Q N A' B' HAN HN HCong HA HB.
destruct (reflection_coords SS U1 U2 og A N A A' HAN HA) as [HA1 HA2].
destruct (reflection_coords SS U1 U2 og A N B B' HAN HB) as [HB1 HB2].
destruct (midpoint_coords SS U1 U2 og N B Q HN) as [HN1 HN2].
assert (HC : sqnF (vx A B) (vy A B) =F= sqnF (vx A Q) (vy A Q)).
  {
  rewrite (characterization_of_congruence_F SS U1 U2 og A B A Q) in HCong.
  revert HCong; unfold sqnF, full_angles_coordinates.vx, full_angles_coordinates.vy,
    full_angles_coordinates.cx, full_angles_coordinates.cy.
  destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HAc].
  destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HBc].
  destruct (coordinates_of_point_F SS U1 U2 og Q) as [[Qx Qy] HQc].
  simpl; intro; nsatz.
  }
assert (H := reflF_isosceles (vx A N) (vy A N) (vx A A') (vy A A')
                             (vx A B) (vy A B) (vx A B') (vy A B')
                             (vx A Q) (vy A Q) (neq_sqnF A N HAN)).
revert H HA1 HA2 HB1 HB2 HN1 HN2 HC;
  unfold full_angles_coordinates.vx, full_angles_coordinates.vy, dotF, crossF, sqnF, TwoF.
intros H HA1 HA2 HB1 HB2 HN1 HN2 HC.
assert (NU := neq20).
setoid_replace ((cx B' - cx A') * (cy Q - cy A) - (cy B' - cy A') * (cx Q - cx A))
  with ((cx B' - cx A - (cx A' - cx A)) * (cy Q - cy A) -
        (cy B' - cy A - (cy A' - cy A)) * (cx Q - cx A)) by ring.
apply H.
- nsatz.
- nsatz.
- nsatz.
- nsatz.
- nsatz.
- nsatz.
- rewrite <- HB2; ring.
Qed.

Lemma FA__equalLineAngles : forall A B C D E F G H,
  FA A B C D E F G H -> equalLineAngles A B C D E F G H.
Proof.
intros A B C D E F G H HFA.
assert (HFA' := HFA); destruct HFA' as [HAB [HCD [HEF [HGH _]]]].
split; [assumption|split; [assumption|split; [assumption|split; [assumption|]]]].
destruct (parallel_existence1 G H A HGH) as [Q HPQ].
assert (HAQ : A <> Q) by (intro; subst Q; apply (par_neq2 G H A A HPQ); reflexivity).
destruct (segment_construction_3 A Q A B HAQ HAB) as [Q1 [HOut HCong]].
assert (HAQ1 : A <> Q1) by (intro; subst Q1; apply HAB, cong_reverse_identity with A; Cong).
assert (HPQ1 : parallel A Q1 G H).
  {
  apply par_symmetry, par_col_par with Q; [auto|assumption|].
  apply out_col in HOut; Col.
  }
destruct (col_dec A B Q1) as [HCol|HNCol].
- (* The line AB is parallel to GH: the reflection about AB. *)
  destruct (l10_2_existence A B A) as [A' HA].
  destruct (l10_2_existence A B B) as [B' HB].
  destruct (l10_2_existence A B C) as [C' HC].
  destruct (l10_2_existence A B D) as [D' HD].
  assert (HA'B' : A' <> B').
    {
    intro; subst B'; apply HAB, cong_reverse_identity with A'.
    apply cong_symmetry, (l10_10 A B); assumption.
    }
  assert (HPar : parallel A' B' G H).
    {
    apply par_trans with A B; [|apply par_symmetry, par_col_par with Q1; Col; Par].
    apply crossF_parallel; [assumption|assumption|].
    assert (HCB : congruent A B A B) by Cong.
    assert (HMid : midpoint B B B) by apply l7_3_2.
    apply (reflection_isosceles A B B B A' B'); assumption.
    }
  exists A, B, A', B', C', D'; repeat split; try assumption.
  apply (FA_reflection_parallel A B C D E F G H A B A' B' C' D'); assumption.
- (* The reflection about the bisector of the angle B A Q1. *)
  destruct (midpoint_existence B Q1) as [N HN].
  assert (HAN : A <> N).
    {
    intro; subst N; apply HNCol.
    apply midpoint_col in HN; Col.
    }
  destruct (l10_2_existence A N A) as [A' HA].
  destruct (l10_2_existence A N B) as [B' HB].
  destruct (l10_2_existence A N C) as [C' HC].
  destruct (l10_2_existence A N D) as [D' HD].
  assert (HA'B' : A' <> B').
    {
    intro; subst B'; apply HAB, cong_reverse_identity with A'.
    apply cong_symmetry, (l10_10 A N); assumption.
    }
  assert (HPar : parallel A' B' G H).
    {
    apply par_trans with A Q1; [|assumption].
    apply crossF_parallel; [assumption|assumption|].
    apply (reflection_isosceles A B Q1 N A' B'); try assumption; Cong.
    }
  exists A, N, A', B', C', D'; repeat split; try assumption.
  apply (FA_reflection_parallel A B C D E F G H A N A' B' C' D'); assumption.
Qed.

Lemma equalLineAngles_FA : forall A B C D E F G H,
  equalLineAngles A B C D E F G H <-> FA A B C D E F G H.
Proof.
intros; split; [apply equalLineAngles__FA|apply FA__equalLineAngles].
Qed.

End Full_angles_GeoCoq_grid.

Section Full_angles_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** Choose an orthonormal grid and translate [equalLineAngles] into [FA]. *)
Ltac to_FA :=
  destruct exists_grid_spec as [SS [U1 [U2 og]]];
  repeat match goal with
    | H : equalLineAngles _ _ _ _ _ _ _ _ |- _ =>
        apply (equalLineAngles_FA SS U1 U2 og) in H
  end;
  try (apply (equalLineAngles_FA SS U1 U2 og)).

(** ** Properties of full angles *)

Lemma equalLineAngles_refl : forall A B C D,
  A <> B -> C <> D -> equalLineAngles A B C D A B C D.
Proof. intros; to_FA; apply FA_refl; assumption. Qed.

Lemma equalLineAngles_sym : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles E F G H A B C D.
Proof. intros; to_FA; apply FA_sym; assumption. Qed.

Lemma equalLineAngles_trans : forall A B C D E F G H I J K L,
  equalLineAngles A B C D E F G H -> equalLineAngles E F G H I J K L ->
  equalLineAngles A B C D I J K L.
Proof. intros; to_FA; apply FA_trans with E F G H; assumption. Qed.

Lemma equalLineAngles_parallel : forall A B C D E F,
  parallel A B E F -> C <> D -> equalLineAngles A B C D E F C D.
Proof. intros; to_FA; apply FA_parallel; assumption. Qed.

Lemma equalLineAngles_antisym : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles C D A B G H E F.
Proof. intros; to_FA; apply FA_antisym; assumption. Qed.

Lemma equalLineAngles_self : forall A B C D,
  A <> B -> C <> D -> equalLineAngles A B A B C D C D.
Proof. intros; to_FA; apply FA_self; assumption. Qed.

Lemma equalLineAngles_perpendicular : forall A B C D E F G H,
  perpendicular A B C D -> perpendicular E F G H -> equalLineAngles A B C D E F G H.
Proof. intros; to_FA; apply FA_perpendicular; assumption. Qed.

Lemma equalLineAngles_perpendicular_perpendicular : forall A B C D A' B' C' D',
  perpendicular A B A' B' -> perpendicular C D C' D' ->
  equalLineAngles A B C D A' B' C' D'.
Proof. intros; to_FA; apply FA_perpendicular_perpendicular; assumption. Qed.

Lemma equalLineAngles_add : forall A B C D E F M N P Q R U,
  equalLineAngles A B C D M N P Q -> equalLineAngles C D E F P Q R U ->
  equalLineAngles A B E F M N R U.
Proof. intros; to_FA; apply FA_add with C D P Q; assumption. Qed.

Lemma equalLineAngles_zero : forall A B C D E F,
  equalLineAngles A B C D E F E F -> parallel A B C D.
Proof. intros; to_FA; apply (FA_zero SS U1 U2 og) with E F; assumption. Qed.

Lemma equalLineAngles_right : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> perpendicular E F G H -> perpendicular A B C D.
Proof. intros; to_FA; apply (FA_right SS U1 U2 og) with E F G H; assumption. Qed.

Lemma equalLineAngles_swap_means : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles A B E F C D G H.
Proof. intros; to_FA; apply FA_swap_means; assumption. Qed.

Lemma sum_of_angles_exchanged : forall A B C D E F G H I J K L,
  equalLineAngles A B C D E F G H -> equalLineAngles C D I J K L E F ->
  equalLineAngles A B I J K L G H.
Proof. intros; to_FA; apply FA_exchange with C D E F; assumption. Qed.

Lemma para_of_double_angle : forall A B C D,
  equalLineAngles A B C D C D A B -> ~ perpendicular A B C D ->
  A <> B -> C <> D -> parallel A B C D.
Proof. intros; to_FA; apply (FA_double_parallel SS U1 U2 og); assumption. Qed.

Lemma perp_of_double_angle : forall A B C D,
  equalLineAngles A B C D C D A B -> ~ parallel A B C D ->
  A <> B -> C <> D -> perpendicular A B C D.
Proof. intros; to_FA; apply (FA_double_perpendicular SS U1 U2 og); assumption. Qed.

End Full_angles_GeoCoq.
