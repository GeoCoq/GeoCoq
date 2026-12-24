(** * Orientation and sides in coordinates

    With the order [PosF] of the field F ([ordered_field_coordinates.v]), betweenness,
    the two sides of a line and the orientation of a triangle are
    characterized in coordinates.  The orientation of ABP is the sign of
    [crossP A B P] = (B - A) x (P - A). *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section Orientation_coordinates.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing6 : ringF.
Add Field GeometricField6 : fieldF.

(** ** Signs *)

Lemma posF_cancel : forall x s, PosF (x * s) -> PosF s -> PosF x.
Proof.
intros x s H Hs; destruct (posF_mul_cases x s H) as [[Hx _]|[_ Hs']]; [exact Hx|].
exfalso; apply (posF_asym s); assumption.
Qed.

Lemma opp_signs : forall a b u v, PosF a -> PosF b -> a * u + b * v =F= 0 ->
  ~ u =F= 0 -> PosF (- (u * v)).
Proof.
intros a b u v Ha Hb H Hu.
destruct (posF_trichotomy u) as [Hu0|[Hu'|Hu']]; [contradiction| |].
- assert (Hbv : PosF (- (b * v))).
    { setoid_replace (- (b * v)) with (a * u) by nsatz.
      apply posF_mul; assumption. }
  setoid_replace (- (b * v)) with (b * - v) in Hbv by ring.
  destruct (posF_mul_cases b (- v) Hbv) as [[_ Hv]|[Hb' _]];
    [|exfalso; apply (posF_asym b); assumption].
  setoid_replace (- (u * v)) with (u * - v) by ring; apply posF_mul; assumption.
- assert (Hbv : PosF (b * v)).
    { setoid_replace (b * v) with (a * - u) by nsatz.
      apply posF_mul; assumption. }
  destruct (posF_mul_cases b v Hbv) as [[_ Hv]|[Hb' _]];
    [|exfalso; apply (posF_asym b); assumption].
  setoid_replace (- (u * v)) with (- u * v) by ring; apply posF_mul; assumption.
Qed.

Lemma nonnegF_cases : forall x, NonnegF x -> NonnegF (1 - x) ->
  x =F= 0 \/ 1 - x =F= 0 \/ (PosF x /\ PosF (1 - x)).
Proof. intros x [H1|H1] [H2|H2]; auto. Qed.

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

(** The orientation of ABP. *)
Definition crossP A B P :=
  crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og P - cx SS U1 U2 og A) (cy SS U1 U2 og P - cy SS U1 U2 og A).

Ltac unf := unfold crossP, d2, FAeqF, dotF, crossF, sqnF in *.

Lemma col_crossP : forall A B P, collinear A B P <-> crossP A B P =F= 0.
Proof.
intros A B P; split; intro H.
- apply (col_crossF SS U1 U2 og), H.
- apply (collinear_fcross SS U1 U2 og); exact H.
Qed.

Lemma crossP_perm : forall A B P, crossP P A B =F= crossP A B P.
Proof. intros; unf; ring. Qed.

Lemma ncol_crossP : forall A B P, ~ collinear P A B -> ~ crossP A B P =F= 0.
Proof.
intros A B P HNC H; apply HNC; apply col_crossP; rewrite crossP_perm; exact H.
Qed.

(** ** Betweenness *)

Lemma bet_coords : forall A B C, betweenNonStrict A B C ->
  exists t, NonnegF t /\ NonnegF (1 - t) /\
    t * (cx SS U1 U2 og C - cx SS U1 U2 og A) =F= cx SS U1 U2 og B - cx SS U1 U2 og A /\ t * (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= cy SS U1 U2 og B - cy SS U1 U2 og A.
Proof.
intros A B C HBet.
rewrite (characterization_of_betweenness_F SS U1 U2 og A B C) in HBet.
revert HBet; unfold full_angles_coordinates.cx, full_angles_coordinates.cy.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HAc].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HBc].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[Cx Cy] HCc].
simpl; intros [T [H0 [H1 [Hx Hy]]]].
exists T; split; [|split; [|split; assumption]].
- apply leF_posF in H0; destruct H0 as [H0|H0]; [left; symmetry; exact H0|right].
  setoid_replace T with (T - 0) by ring; exact H0.
- apply leF_posF in H1; destruct H1 as [H1|H1]; [left; rewrite H1; ring|right; exact H1].
Qed.

Lemma coords_bet : forall A B C t, NonnegF t -> NonnegF (1 - t) ->
  t * (cx SS U1 U2 og C - cx SS U1 U2 og A) =F= cx SS U1 U2 og B - cx SS U1 U2 og A -> t * (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= cy SS U1 U2 og B - cy SS U1 U2 og A ->
  betweenNonStrict A B C.
Proof.
intros A B C t H0 H1 Hx Hy.
rewrite (characterization_of_betweenness_F SS U1 U2 og A B C).
revert Hx Hy; unfold full_angles_coordinates.cx, full_angles_coordinates.cy.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HAc].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HBc].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[Cx Cy] HCc].
simpl; intros Hx Hy.
exists t; split; [|split; [|split; assumption]]; apply leF_posF.
- destruct H0 as [H0|H0]; [left; symmetry; exact H0|right].
  setoid_replace (t - 0) with t by ring; exact H0.
- destruct H1 as [H1|H1]; [left|right; exact H1].
  apply subF__eq0; nsatz.
Qed.

(** ** The two sides of a line *)

Lemma os__crossP : forall A B P Q, oppositeSides A B P Q ->
  PosF (- (crossP A B P * crossP A B Q)).
Proof.
intros A B P Q [HNP [HNQ [T [HCol HBet]]]].
assert (HP := ncol_crossP A B P HNP).
assert (HQ := ncol_crossP A B Q HNQ).
assert (HT : crossP A B T =F= 0) by (apply col_crossP; Col).
destruct (bet_coords P T Q HBet) as [t [H0 [H1 [Hx Hy]]]].
assert (HE : (1 - t) * crossP A B P + t * crossP A B Q =F= 0)
  by (revert HT Hx Hy; unf; intros; nsatz).
destruct (nonnegF_cases t H0 H1) as [Ht|[Ht|[Ht Ht']]].
- exfalso; apply HP; nsatz.
- exfalso; apply HQ; nsatz.
- apply (opp_signs (1 - t) t); assumption.
Qed.

Lemma ss__crossP : forall A B P Q, sameSide A B P Q ->
  PosF (crossP A B P * crossP A B Q).
Proof.
intros A B P Q [R [HPR HQR]].
assert (HR : ~ crossP A B R =F= 0) by (destruct HPR as [_ [HNR _]]; apply ncol_crossP, HNR).
assert (H := posF_neg_neg _ _ (os__crossP A B P R HPR) (os__crossP A B Q R HQR)).
apply (posF_cancel _ (crossP A B R * crossP A B R)); [|apply posF_square, HR].
setoid_replace (crossP A B P * crossP A B Q * (crossP A B R * crossP A B R))
  with (crossP A B P * crossP A B R * (crossP A B Q * crossP A B R)) by ring.
exact H.
Qed.

Lemma os_crossP : forall A B P Q,
  oppositeSides A B P Q <-> PosF (- (crossP A B P * crossP A B Q)).
Proof.
intros A B P Q; split; [apply os__crossP|intro H].
assert (HP : ~ collinear P A B).
  { intro HC; apply col_crossP in HC; rewrite crossP_perm in HC.
    apply (posF_neq0 _ H); rewrite HC; ring. }
assert (HQ : ~ collinear Q A B).
  { intro HC; apply col_crossP in HC; rewrite crossP_perm in HC.
    apply (posF_neq0 _ H); rewrite HC; ring. }
destruct (cop__one_or_two_sides A B P Q (all_coplanar A B P Q) HP HQ) as [HOS|HSS];
  [exact HOS|exfalso].
apply (posF_asym _ (ss__crossP A B P Q HSS) H).
Qed.

Lemma ss_crossP : forall A B P Q,
  sameSide A B P Q <-> PosF (crossP A B P * crossP A B Q).
Proof.
intros A B P Q; split; [apply ss__crossP|intro H].
assert (HP : ~ collinear P A B).
  { intro HC; apply col_crossP in HC; rewrite crossP_perm in HC.
    apply (posF_neq0 _ H); rewrite HC; ring. }
assert (HQ : ~ collinear Q A B).
  { intro HC; apply col_crossP in HC; rewrite crossP_perm in HC.
    apply (posF_neq0 _ H); rewrite HC; ring. }
destruct (cop__one_or_two_sides A B P Q (all_coplanar A B P Q) HP HQ) as [HOS|HSS];
  [exfalso|exact HSS].
apply (posF_asym _ H (os__crossP A B P Q HOS)).
Qed.

(** ** Points, right angles and rays in coordinates *)

Lemma point_of_F : forall x y, exists P, cx SS U1 U2 og P =F= x /\ cy SS U1 U2 og P =F= y.
Proof.
intros x y.
destruct (valF_ex x) as [X [HX HvX]]; destruct (valF_ex y) as [Y [HY HvY]].
destruct (point_of_coordinates O coordinates_with_functions.E SS U1 U2 X Y og HX HY)
  as [P HCd].
exists P.
assert (HP : CdF SS U1 U2 P x y) by (exists X, Y; split; [|split]; assumption).
unfold full_angles_coordinates.cx, full_angles_coordinates.cy.
destruct (coordinates_of_point_F SS U1 U2 og P) as [[Px Py] HP']; simpl.
destruct (Cd_Cd_EqF SS U1 U2 P _ _ _ _ HP' HP) as [Hx Hy]; split; assumption.
Qed.

Lemma per_coords : forall A B C, rightAngle A B C <->
  dotF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) =F= 0.
Proof.
intros A B C; rewrite (characterization_of_right_triangle_F SS U1 U2 og A B C).
unfold dotF, full_angles_coordinates.cx, full_angles_coordinates.cy.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HAc].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HBc].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[Cx Cy] HCc].
simpl; split; intro; nsatz.
Qed.

Lemma d2_pos : forall A B, A <> B -> PosF (d2 SS U1 U2 og A B).
Proof. intros A B HAB; apply sum_squares_pos, (d2_neq SS U1 U2 og A B HAB). Qed.

Lemma neq_of_d2 : forall A B, ~ d2 SS U1 U2 og A B =F= 0 -> A <> B.
Proof. intros A B H HAB; subst B; apply H; unf; ring. Qed.

Lemma out_coords : forall A B C, onRay A B C ->
  crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= 0 /\
  PosF (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A)).
Proof.
intros A B C [HBA [HCA [HBet|HBet]]].
- destruct (bet_coords A B C HBet) as [t [H0 [H1 [Hx Hy]]]].
  assert (Ht : PosF t).
    { destruct H0 as [H0|H0]; [exfalso|exact H0].
      apply (d2_neq SS U1 U2 og A B (not_eq_sym HBA)); revert Hx Hy; rewrite H0; unf; intros; nsatz. }
  split; [revert Hx Hy; unf; intros; nsatz|].
  setoid_replace (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A))
    with (t * d2 SS U1 U2 og A C) by (revert Hx Hy; unf; intros; nsatz).
  apply posF_mul; [exact Ht|apply d2_pos; auto].
- destruct (bet_coords A C B HBet) as [t [H0 [H1 [Hx Hy]]]].
  assert (Ht : PosF t).
    { destruct H0 as [H0|H0]; [exfalso|exact H0].
      apply (d2_neq SS U1 U2 og A C (not_eq_sym HCA)); revert Hx Hy; rewrite H0; unf; intros; nsatz. }
  split; [revert Hx Hy; unf; intros; nsatz|].
  setoid_replace (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A))
    with (t * d2 SS U1 U2 og A B) by (revert Hx Hy; unf; intros; nsatz).
  apply posF_mul; [exact Ht|apply d2_pos; auto].
Qed.

(** ** Orientation *)

(** The projection C of P on the perpendicular to AB at A is on the side of
    P: (B - A) x (C - A) has the sign of (B - A) x (P - A). *)
Lemma proj_sign : forall A B P C,
  perpendicular A B C A -> rightAngle P C A ->
  PosF (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) * crossP A B P).
Proof.
intros A B P C HPerp HPer.
destruct (perp_distinct A B C A HPerp) as [HAB HCA].
assert (H1 := perpendicular_dotF SS U1 U2 og A B C A HPerp).
apply per_coords in HPer.
setoid_replace (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) * crossP A B P)
  with (d2 SS U1 U2 og A B * d2 SS U1 U2 og A C)
  by (revert H1 HPer; unf; intros; nsatz).
apply posF_mul; apply d2_pos; auto.
Qed.

Lemma two_pos : PosF (1 + 1).
Proof. apply posF_add; apply posF_one. Qed.


(** Vectors: u = AB, c = AC, v = A1B1, d = A1C1, w = A1B2, k = AK, e = AC'. *)

Lemma eqo_coords : forall A B A1 C1 B2 M B' C' K,
  midpoint M A A1 -> midpoint M B2 B' -> midpoint M C1 C' -> midpoint K B B' ->
  (1 + 1) * (cx SS U1 U2 og K - cx SS U1 U2 og A) =F= (cx SS U1 U2 og B - cx SS U1 U2 og A) - (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) /\
  (1 + 1) * (cy SS U1 U2 og K - cy SS U1 U2 og A) =F= (cy SS U1 U2 og B - cy SS U1 U2 og A) - (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) /\
  cx SS U1 U2 og C' - cx SS U1 U2 og A =F= 0 - (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) /\ cy SS U1 U2 og C' - cy SS U1 U2 og A =F= 0 - (cy SS U1 U2 og C1 - cy SS U1 U2 og A1).
Proof.
intros A B A1 C1 B2 M B' C' K HM HM2 HM3 HK.
apply (midpoint_coords SS U1 U2 og) in HM; apply (midpoint_coords SS U1 U2 og) in HM2;
apply (midpoint_coords SS U1 U2 og) in HM3; apply (midpoint_coords SS U1 U2 og) in HK.
destruct HM as [HM HM']; destruct HM2 as [HM2 HM2']; destruct HM3 as [HM3 HM3'];
destruct HK as [HK HK'].
revert HM HM' HM2 HM2' HM3 HM3' HK HK'; unfold TwoF; intros.
split; [nsatz|split; [nsatz|split; nsatz]].
Qed.

Lemma perp_dot : forall A B C, perpendicular A B C A ->
  dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= 0.
Proof.
intros A B C HP; assert (H := perpendicular_dotF SS U1 U2 og A B C A HP).
revert H; unf; intro; nsatz.
Qed.

Lemma eqo_crossP : forall A B P A1 B1 P1,
  eqo A B P A1 B1 P1 <-> PosF (crossP A B P * crossP A1 B1 P1).
Proof.
intros A B P A1 B1 P1; split.
- (* eqo gives the same orientation. *)
  intros [HNC1 [HNC2 HEq]].
  assert (HAB : A <> B) by (intro; subst; Col).
  assert (HA1B1 : A1 <> B1) by (intro; subst; Col).
  assert (HcP : ~ crossP A B P =F= 0) by (intro H; apply HNC1, col_crossP, H).
  assert (HcP1 : ~ crossP A1 B1 P1 =F= 0) by (intro H; apply HNC2, col_crossP, H).
  assert (Hu := d2_neq SS U1 U2 og A B HAB).
  assert (Hv := d2_neq SS U1 U2 og A1 B1 HA1B1).
  destruct (point_of_F (cx SS U1 U2 og A - crossP A B P / d2 SS U1 U2 og A B * (cy SS U1 U2 og B - cy SS U1 U2 og A))
                       (cy SS U1 U2 og A + crossP A B P / d2 SS U1 U2 og A B * (cx SS U1 U2 og B - cx SS U1 U2 og A)))
    as [C [HCx HCy]].
  destruct (point_of_F (cx SS U1 U2 og A1 - crossP A1 B1 P1 / d2 SS U1 U2 og A1 B1 * (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
                       (cy SS U1 U2 og A1 + crossP A1 B1 P1 / d2 SS U1 U2 og A1 B1 * (cx SS U1 U2 og B1 - cx SS U1 U2 og A1)))
    as [C1 [HC1x HC1y]].
  assert (Hl : crossP A B P / d2 SS U1 U2 og A B * d2 SS U1 U2 og A B =F= crossP A B P)
    by (field; exact Hu).
  assert (Hl1 : crossP A1 B1 P1 / d2 SS U1 U2 og A1 B1 * d2 SS U1 U2 og A1 B1
                =F= crossP A1 B1 P1) by (field; exact Hv).
  set (l := crossP A B P / d2 SS U1 U2 og A B) in *.
  set (l1 := crossP A1 B1 P1 / d2 SS U1 U2 og A1 B1) in *.
  assert (Hl0 : ~ l =F= 0) by (intro H; apply HcP; rewrite <- Hl, H; ring).
  assert (Hl10 : ~ l1 =F= 0) by (intro H; apply HcP1; rewrite <- Hl1, H; ring).
  assert (HCA : C <> A).
    { apply not_eq_sym, neq_of_d2; intro H.
      apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Hl0 Hl0) Hu).
      revert H HCx HCy; unf; intros; nsatz. }
  assert (HC1A1 : C1 <> A1).
    { apply not_eq_sym, neq_of_d2; intro H.
      apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Hl10 Hl10) Hv).
      revert H HC1x HC1y; unf; intros; nsatz. }
  assert (HPerp1 : perpendicular A B C A).
    { apply (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
      revert HCx HCy; unfold fdot, full_angles_coordinates.vx, full_angles_coordinates.vy; unf; intros; nsatz. }
  assert (HPerp2 : perpendicular A1 B1 C1 A1).
    { apply (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
      revert HC1x HC1y; unfold fdot, full_angles_coordinates.vx, full_angles_coordinates.vy; unf; intros; nsatz. }
  assert (HPer1 : rightAngle P C A) by (apply per_coords; revert HCx HCy Hl; unf; intros; nsatz).
  assert (HPer2 : rightAngle P1 C1 A1) by (apply per_coords; revert HC1x HC1y Hl1; unf; intros; nsatz).
  assert (Hs : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= crossP A B P)
    by (revert HCx HCy Hl; unf; intros; nsatz).
  assert (Hs1 : crossF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1)
                =F= crossP A1 B1 P1)
    by (revert HC1x HC1y Hl1; unf; intros; nsatz).
  destruct (segment_construction_3 A1 B1 A B HA1B1 HAB) as [B2 [HOut HCong]].
  assert (HCong' : congruent A B A1 B2) by Cong.
  destruct (midpoint_existence A A1) as [M HM].
  destruct (symmetric_point_construction B2 M) as [B' HM2].
  destruct (symmetric_point_construction C1 M) as [C' HM3].
  destruct (midpoint_existence B B') as [K HK].
  destruct (eqo_coords A B A1 C1 B2 M B' C' K HM HM2 HM3 HK) as [Hk [Hk' [He He']]].
  destruct (out_coords A1 B1 B2 HOut) as [HW1 HW2].
  apply (cong_d2 SS U1 U2 og) in HCong'.
  assert (Hd1 := perp_dot A B C HPerp1).
  assert (Hd2 := perp_dot A1 B1 C1 HPerp2).
  assert (HW1' : crossF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) =F= 0)
    by (revert HW1; unf; intro; nsatz).
  assert (HW : sqnF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) =F= sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A))
    by (revert HCong'; unf; intro; nsatz).
  assert (HW2' : PosF (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
    by (setoid_replace (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
          with (dotF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1))
          by (unf; ring); exact HW2).
  destruct (HEq C C1 B2 M B' C' K HPerp1 HPer1 HPerp2 HPer2 HOut ltac:(Cong) HM HM2 HM3 HK)
    as [[HKA HBet]|HSS].
  + (* K = A and C, A, C' are in this order. *)
    subst K.
    assert (Huv : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) =F= 0)
      by (revert Hk Hk' HW1'; unf; intros; nsatz).
    assert (H1 := alg_eqo_bet1 _ _ _ _ _ _ _ _ Hd1 Hd2 Huv).
    destruct (bet_coords C A C' HBet) as [t [H0 [H1' [Hx Hy]]]].
    assert (Hct : (1 - t) * (cx SS U1 U2 og C - cx SS U1 U2 og A) =F= t * (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) /\
                  (1 - t) * (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= t * (cy SS U1 U2 og C1 - cy SS U1 U2 og A1))
      by (revert Hx Hy He He'; intros; split; nsatz).
    destruct Hct as [Hct Hct'].
    destruct (nonnegF_cases t H0 H1') as [Ht|[Ht|[Ht Ht']]].
    * exfalso; apply (d2_neq SS U1 U2 og A C (not_eq_sym HCA)).
      revert Hct Hct' Ht; unf; intros; nsatz.
    * exfalso; apply (d2_neq SS U1 U2 og A1 C1 (not_eq_sym HC1A1)).
      revert Hct Hct' Ht; unf; intros; nsatz.
    * assert (Hdd : PosF (dotF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1))).
        { apply (posF_cancel _ t); [|exact Ht].
          setoid_replace (dotF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1) * t)
            with ((1 - t) * d2 SS U1 U2 og A C) by (revert Hct Hct'; unf; intros; nsatz).
          apply posF_mul; [exact Ht'|apply d2_pos; auto]. }
      assert (Huv' : PosF (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
        by (setoid_replace (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
              with (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
              by (revert Hk Hk'; unf; intros; nsatz); exact HW2').
      rewrite <- Hs, <- Hs1.
      apply (posF_cancel _ (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)));
        [|exact Huv'].
      rewrite <- H1.
      apply posF_mul; [apply posF_mul; [exact Hdd|]|]; apply sum_squares_pos; assumption.
  + (* C and C' are on the same side of AK. *)
    assert (HAK : A <> K) by (intro; subst K; apply (one_side_not_col123 A A C C' HSS); Col).
    apply ss_crossP in HSS.
    assert (H1 := alg_eqo_ss _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd1 Hd2 HW1' HW Hk Hk' He He').
    assert (HQ := alg_eqo_ss_neq _ _ _ _ _ _ HW Hk Hk').
    assert (HQ0 : ~ sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
                    dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) =F= 0).
      { intro H; apply (d2_neq SS U1 U2 og A K HAK).
        apply (cancelF (1 + 1)); [apply neq20|].
        apply (cancelF (1 + 1)); [apply neq20|].
        unfold d2; rewrite HQ, H; ring. }
    rewrite <- Hs, <- Hs1.
    apply (posF_cancel _ (sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
           ((sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
             dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1)) *
            (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
             dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1)))));
      [|apply posF_mul; [apply sum_squares_pos, Hv|apply posF_square, HQ0]].
    setoid_replace
      (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) *
       crossF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1) *
       (sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
        ((sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
          dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1)) *
         (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
          dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1)))))
      with (crossP A K C * crossP A K C' * ((1 + 1) * (1 + 1)) *
            sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
            dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
      by (rewrite H1; unfold crossP; ring).
    apply posF_mul; [apply posF_mul; [apply posF_mul; [apply posF_mul; [exact HSS|]|]|]|];
      [apply posF_mul; apply two_pos|apply sum_squares_pos, Hu|apply sum_squares_pos, Hv|exact HW2'].
- (* The same orientation gives eqo. *)
  intro Hpos.
  assert (HcP : ~ crossP A B P =F= 0) by (intro H; apply (posF_neq0 _ Hpos); rewrite H; ring).
  assert (HcP1 : ~ crossP A1 B1 P1 =F= 0) by (intro H; apply (posF_neq0 _ Hpos); rewrite H; ring).
  split; [intro H; apply HcP, col_crossP, H|split; [intro H; apply HcP1, col_crossP, H|]].
  intros C C1 B2 M B' C' K HPerp1 HPer1 HPerp2 HPer2 HOut HCong HM HM2 HM3 HK.
  destruct (perp_distinct A B C A HPerp1) as [HAB HCA].
  destruct (perp_distinct A1 B1 C1 A1 HPerp2) as [HA1B1 HC1A1].
  assert (Hu := d2_neq SS U1 U2 og A B HAB).
  assert (Hv := d2_neq SS U1 U2 og A1 B1 HA1B1).
  assert (Hs := proj_sign A B P C HPerp1 HPer1).
  assert (Hs1 := proj_sign A1 B1 P1 C1 HPerp2 HPer2).
  set (s := crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A)) in *.
  set (s1 := crossF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1)) in *.
  assert (Hss : PosF (s * s1)).
    { apply (posF_cancel _ (crossP A B P * crossP A1 B1 P1)); [|exact Hpos].
      setoid_replace (s * s1 * (crossP A B P * crossP A1 B1 P1))
        with (s * crossP A B P * (s1 * crossP A1 B1 P1)) by ring.
      apply posF_mul; assumption. }
  destruct (eqo_coords A B A1 C1 B2 M B' C' K HM HM2 HM3 HK) as [Hk [Hk' [He He']]].
  destruct (out_coords A1 B1 B2 HOut) as [HW1 HW2].
  apply (cong_d2 SS U1 U2 og) in HCong.
  assert (Hd1 := perp_dot A B C HPerp1).
  assert (Hd2 := perp_dot A1 B1 C1 HPerp2).
  assert (HW1' : crossF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) =F= 0)
    by (revert HW1; unf; intro; nsatz).
  assert (HW : sqnF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) =F= sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A))
    by (revert HCong; unf; intro; nsatz).
  assert (HW2' : PosF (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
    by (setoid_replace (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
          with (dotF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1))
          by (unf; ring); exact HW2).
  destruct (eq_dec_points K A) as [HKA|HKA].
  + (* K = A: A is between C and C'. *)
    left; split; [exact HKA|]; subst K.
    assert (Huv : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) =F= 0)
      by (revert Hk Hk' HW1'; unf; intros; nsatz).
    assert (H1 := alg_eqo_bet1 _ _ _ _ _ _ _ _ Hd1 Hd2 Huv).
    assert (H2 := alg_eqo_bet2 _ _ _ _ _ _ _ _ Hd1 Hd2 Huv).
    set (dd := dotF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1)) in *.
    assert (Huv' : PosF (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
      by (setoid_replace (dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
            with (dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
            by (revert Hk Hk'; unf; intros; nsatz); exact HW2').
    assert (Hdd : PosF dd).
      { apply (posF_cancel _ (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)));
          [|apply posF_mul; apply sum_squares_pos; assumption].
        setoid_replace (dd * (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
          with (s * s1 * dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1))
          by (unfold s, s1; rewrite <- H1; ring).
        apply posF_mul; assumption. }
    assert (Hcd : crossF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og C1 - cx SS U1 U2 og A1) (cy SS U1 U2 og C1 - cy SS U1 U2 og A1) =F= 0).
      { apply (cancelF (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)));
          [apply neqO_mul_neqO; assumption|].
        rewrite <- H2; ring. }
    assert (Hc : PosF (d2 SS U1 U2 og A C)) by (apply d2_pos; auto).
    assert (Hcdd : PosF (d2 SS U1 U2 og A C + dd)) by (apply posF_add; assumption).
    assert (Ht : d2 SS U1 U2 og A C / (d2 SS U1 U2 og A C + dd) * (d2 SS U1 U2 og A C + dd)
                 =F= d2 SS U1 U2 og A C) by (field; apply posF_neq0, Hcdd).
    assert (Ht1 : 1 - d2 SS U1 U2 og A C / (d2 SS U1 U2 og A C + dd) =F=
                  dd * (1 / (d2 SS U1 U2 og A C + dd))) by (field; apply posF_neq0, Hcdd).
    set (t := d2 SS U1 U2 og A C / (d2 SS U1 U2 og A C + dd)) in *.
    assert (HtP : PosF t).
      { unfold t; setoid_replace (d2 SS U1 U2 og A C / (d2 SS U1 U2 og A C + dd))
          with (d2 SS U1 U2 og A C * (1 / (d2 SS U1 U2 og A C + dd)))
          by (field; apply posF_neq0, Hcdd).
        apply posF_mul; [exact Hc|apply posF_inv, Hcdd]. }
    apply (coords_bet C A C' t); [right; exact HtP|right; rewrite Ht1;
      apply posF_mul; [exact Hdd|apply posF_inv, Hcdd]| |];
    apply (cancel_eqF (d2 SS U1 U2 og A C + dd)); try (apply posF_neq0, Hcdd);
    revert Ht Hcd He He'; unfold dd; unf; intros; nsatz.
  + (* K <> A: C and C' are on the same side of AK. *)
    right; apply ss_crossP.
    assert (H1 := alg_eqo_ss _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hd1 Hd2 HW1' HW Hk Hk' He He').
    assert (HQ := alg_eqo_ss_neq _ _ _ _ _ _ HW Hk Hk').
    assert (HQ0 : ~ sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
                    dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) =F= 0).
      { intro H; apply (d2_neq SS U1 U2 og A K (not_eq_sym HKA)).
        apply (cancelF (1 + 1)); [apply neq20|].
        apply (cancelF (1 + 1)); [apply neq20|].
        unfold d2; rewrite HQ, H; ring. }
    apply (posF_cancel _ ((1 + 1) * (1 + 1) * sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) *
                          sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
                          dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)));
      [|apply posF_mul; [apply posF_mul; [apply posF_mul; [apply posF_mul; apply two_pos|]|]|];
        [apply sum_squares_pos, Hu|apply sum_squares_pos, Hv|exact HW2']].
    setoid_replace (crossP A K C * crossP A K C' *
                    ((1 + 1) * (1 + 1) * sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) *
                     sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
                     dotF (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1) (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1)))
      with (s * s1 * sqnF (cx SS U1 U2 og B1 - cx SS U1 U2 og A1) (cy SS U1 U2 og B1 - cy SS U1 U2 og A1) *
            ((sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
              dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1)) * (sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) -
              dotF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og B2 - cx SS U1 U2 og A1) (cy SS U1 U2 og B2 - cy SS U1 U2 og A1))))
      by (unfold s, s1; rewrite <- H1; unfold crossP; ring).
    apply posF_mul; [apply posF_mul; [exact Hss|apply sum_squares_pos, Hv]|apply posF_square, HQ0].
Qed.

(** ** Acute and obtuse angles *)

Definition dotP A B C := dotF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B).

Lemma acute__dotP : forall A B C, acute A B C -> PosF (dotP A B C).
Proof.
intros A B C HAc.
destruct (acute_distincts A B C HAc) as [HAB HCB].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (out_coords B A C (acute_col__out A B C HCol HAc)) as [_ H]; exact H.
- destruct (l8_18_existence A B C HNCol) as [X [HCol HPerp]].
  assert (HOut : onRay B A X) by (apply (perp_out__acute A B C X HPerp HCol), HAc).
  destruct (out_coords B A X HOut) as [_ H].
  assert (H2 := perpendicular_dotF SS U1 U2 og A B C X HPerp).
  setoid_replace (dotP A B C)
    with (dotF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og X - cx SS U1 U2 og B) (cy SS U1 U2 og X - cy SS U1 U2 og B))
    by (revert H2; unfold dotP; unf; intro; nsatz).
  exact H.
Qed.

Lemma obtuse__dotP : forall A B C, obtuse A B C -> PosF (- dotP A B C).
Proof.
intros A B C HOb.
destruct (obtuse_distincts A B C HOb) as [HAB [HCB _]].
destruct (symmetric_point_construction A B) as [A' HA'].
assert (HA'B : A' <> B) by (intro; subst A'; apply HAB; symmetry; apply is_midpoint_id, l7_2, HA').
assert (H := acute__dotP A' B C (bet_obtuse__acute A B C A' (midpoint_bet A B A' HA') HA'B HOb)).
apply (midpoint_coords SS U1 U2 og) in HA'; destruct HA' as [Hx Hy].
setoid_replace (- dotP A B C) with (dotP A' B C)
  by (revert Hx Hy; unfold dotP; unf; unfold TwoF; intros; nsatz).
exact H.
Qed.

Lemma acute_dotP : forall A B C, A <> B -> C <> B ->
  (acute A B C <-> PosF (dotP A B C)).
Proof.
intros A B C HAB HCB; split; [apply acute__dotP|intro H].
destruct (angle_partition A B C) as [HAc|[HPer|HOb]]; [exact HAc|exfalso|exfalso].
- apply per_coords in HPer; apply (posF_neq0 _ H), HPer.
- apply (posF_asym _ H), obtuse__dotP, HOb.
Qed.

Lemma obtuse_dotP : forall A B C, A <> B -> C <> B ->
  (obtuse A B C <-> PosF (- dotP A B C)).
Proof.
intros A B C HAB HCB; split; [apply obtuse__dotP|intro H].
destruct (angle_partition A B C) as [HAc|[HPer|HOb]]; [exfalso|exfalso|exact HOb].
- apply (posF_asym _ (acute__dotP A B C HAc) H).
- apply per_coords in HPer; apply (posF_neq0 _ H).
  unfold dotP; rewrite HPer; ring.
Qed.

(** [sameRelativePosition A B C D E F]: the dot products (B - A).(C - A) and
    (E - D).(F - D) have the same sign. *)
Lemma sameRelativePosition_dotP : forall A B C D E F,
  A <> B -> A <> C -> D <> E -> D <> F ->
  sameRelativePosition A B C D E F ->
  ~ dotP B A C =F= 0 -> PosF (dotP B A C * dotP E D F).
Proof.
intros A B C D E F HAB HAC HDE HDF [HAc HOb] H0.
destruct (posF_trichotomy (dotP B A C)) as [H|[H|H]]; [contradiction| |].
- apply posF_mul; [exact H|].
  apply acute_dotP; [auto|auto|]; apply HAc, acute_dotP; auto.
- apply posF_neg_neg; [exact H|].
  apply obtuse_dotP; [auto|auto|]; apply HOb, obtuse_dotP; auto.
Qed.

(** ** Congruent angles: the cosines are equal *)

(** The distance from A to B. *)
Definition nP A B := PythF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A).

Lemma nP_sq : forall A B, nP A B * nP A B =F= d2 SS U1 U2 og A B.
Proof. intros; unfold nP, d2; apply pythF_sq. Qed.

Lemma nP_pos : forall A B, A <> B -> PosF (nP A B).
Proof. intros A B HAB; apply pythF_pos, (d2_neq SS U1 U2 og A B HAB). Qed.

Lemma nP_cong : forall A B C D, congruent A B C D -> nP A B =F= nP C D.
Proof.
intros A B C D HC; apply (cong_d2 SS U1 U2 og) in HC.
apply sqrt_unique; try apply pythF_nonneg; rewrite 2 nP_sq; exact HC.
Qed.

Lemma ray_dot : forall E D D', onRay E D D' ->
  dotF (cx SS U1 U2 og D - cx SS U1 U2 og E) (cy SS U1 U2 og D - cy SS U1 U2 og E) (cx SS U1 U2 og D' - cx SS U1 U2 og E) (cy SS U1 U2 og D' - cy SS U1 U2 og E) =F= nP E D * nP E D'.
Proof.
intros E D D' HOut; destruct (out_coords E D D' HOut) as [Hc Hd].
apply sqrt_unique; [right; exact Hd|apply nonnegF_mul; apply pythF_nonneg|].
setoid_replace (nP E D * nP E D' * (nP E D * nP E D'))
  with ((nP E D * nP E D) * (nP E D' * nP E D')) by ring.
rewrite 2 nP_sq; unfold d2; rewrite <- lagrangeF, Hc; ring.
Qed.

Definition cosEq A B C D E F :=
  dotP A B C * nP E D * nP E F =F= dotP D E F * nP B A * nP B C.

Lemma conga__cosEq : forall A B C D E F, congruentAngles A B C D E F -> cosEq A B C D E F.
Proof.
intros A B C D E F HConga.
destruct (l11_4_1 A B C D E F HConga) as [HAB [HCB [HDE [HFE Hc]]]].
destruct (segment_construction_3 E D B A (not_eq_sym HDE) (not_eq_sym HAB)) as [D' [HD' HCD']].
destruct (segment_construction_3 E F B C (not_eq_sym HFE) (not_eq_sym HCB)) as [F' [HF' HCF']].
assert (HAC : congruent A C D' F').
  { apply Hc; split; [apply out_trivial; auto|split; [apply out_trivial; auto|split;
      [apply l6_6; assumption|split; [apply l6_6; assumption|split; Cong]]]]. }
destruct (out_coords E D D' HD') as [HcD _]; destruct (out_coords E F F' HF') as [HcF _].
assert (HdD := ray_dot E D D' HD'); assert (HdF := ray_dot E F F' HF').
rewrite (nP_cong E D' B A HCD') in HdD; rewrite (nP_cong E F' B C HCF') in HdF.
apply (cong_d2 SS U1 U2 og) in HCD'; apply (cong_d2 SS U1 U2 og) in HCF';
apply (cong_d2 SS U1 U2 og) in HAC.
assert (H := alg_conga1 (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)
                        (cx SS U1 U2 og D - cx SS U1 U2 og E) (cy SS U1 U2 og D - cy SS U1 U2 og E) (cx SS U1 U2 og F - cx SS U1 U2 og E) (cy SS U1 U2 og F - cy SS U1 U2 og E)
                        (cx SS U1 U2 og D' - cx SS U1 U2 og E) (cy SS U1 U2 og D' - cy SS U1 U2 og E) (cx SS U1 U2 og F' - cx SS U1 U2 og E) (cy SS U1 U2 og F' - cy SS U1 U2 og E)
                        (nP B A) (nP B C) (nP E D) (nP E F)).
apply (cancelF _ _ (neqO_mul_neqO _ _ (posF_neq0 _ (nP_pos E D (not_eq_sym HDE)))
                                    (posF_neq0 _ (nP_pos E F (not_eq_sym HFE))))) in H.
- unfold cosEq, dotP; apply subF__eq0.
  exact H.
- rewrite nP_sq; unfold d2, sqnF; ring.
- rewrite nP_sq; unfold d2, sqnF; ring.
- rewrite nP_sq; unfold d2, sqnF; ring.
- rewrite nP_sq; unfold d2, sqnF; ring.
- revert HcD; unf; intro; nsatz.
- revert HcF; unf; intro; nsatz.
- exact HdD.
- exact HdF.
- revert HCD'; unf; intro; nsatz.
- revert HCF'; unf; intro; nsatz.
- revert HAC; unf; intro; nsatz.
Qed.

Lemma cosEq__conga : forall A B C D E F,
  A <> B -> C <> B -> D <> E -> F <> E -> cosEq A B C D E F -> congruentAngles A B C D E F.
Proof.
intros A B C D E F HAB HCB HDE HFE HCos.
destruct (segment_construction_3 E D B A (not_eq_sym HDE) (not_eq_sym HAB)) as [D' [HD' HCD']].
destruct (segment_construction_3 E F B C (not_eq_sym HFE) (not_eq_sym HCB)) as [F' [HF' HCF']].
assert (HD'E : D' <> E) by (destruct HD' as [_ [H _]]; exact H).
assert (HF'E : F' <> E) by (destruct HF' as [_ [H _]]; exact H).
destruct (out_coords E D D' HD') as [HcD _]; destruct (out_coords E F F' HF') as [HcF _].
assert (HdD := ray_dot E D D' HD'); assert (HdF := ray_dot E F F' HF').
assert (HCD'' := HCD'); assert (HCF'' := HCF').
rewrite (nP_cong E D' B A HCD') in HdD; rewrite (nP_cong E F' B C HCF') in HdF.
apply (cong_d2 SS U1 U2 og) in HCD'; apply (cong_d2 SS U1 U2 og) in HCF'.
assert (HAC : congruent A C D' F').
  { apply (cong_d2 SS U1 U2 og).
    assert (H := alg_conga2 (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)
                            (cx SS U1 U2 og D - cx SS U1 U2 og E) (cy SS U1 U2 og D - cy SS U1 U2 og E) (cx SS U1 U2 og F - cx SS U1 U2 og E) (cy SS U1 U2 og F - cy SS U1 U2 og E)
                            (cx SS U1 U2 og D' - cx SS U1 U2 og E) (cy SS U1 U2 og D' - cy SS U1 U2 og E) (cx SS U1 U2 og F' - cx SS U1 U2 og E) (cy SS U1 U2 og F' - cy SS U1 U2 og E)
                            (nP B A) (nP B C) (nP E D) (nP E F)).
    apply (cancelF _ _ (neqO_mul_neqO _ _ (posF_neq0 _ (nP_pos E D (not_eq_sym HDE)))
                                        (posF_neq0 _ (nP_pos E F (not_eq_sym HFE))))) in H.
    - revert H; unf; intro; nsatz.
    - rewrite nP_sq; unfold d2, sqnF; ring.
    - rewrite nP_sq; unfold d2, sqnF; ring.
    - rewrite nP_sq; unfold d2, sqnF; ring.
    - rewrite nP_sq; unfold d2, sqnF; ring.
    - revert HcD; unf; intro; nsatz.
    - revert HcF; unf; intro; nsatz.
    - exact HdD.
    - exact HdF.
    - revert HCD'; unf; intro; nsatz.
    - revert HCF'; unf; intro; nsatz.
    - exact HCos. }
assert (HConga : congruentAngles A B C D' E F').
  { apply cong3_conga; [auto|auto|]; split; [Cong|split; [exact HAC|Cong]]. }
apply (l11_10 A B C D' E F'); try (apply out_trivial; auto); assumption.
Qed.

Lemma conga_cosEq : forall A B C D E F,
  A <> B -> C <> B -> D <> E -> F <> E ->
  (congruentAngles A B C D E F <-> cosEq A B C D E F).
Proof.
intros; split; [apply conga__cosEq|apply cosEq__conga; assumption].
Qed.

Lemma dotP_sameRelativePosition : forall A B C D E F,
  A <> B -> A <> C -> D <> E -> D <> F ->
  PosF (dotP B A C * dotP E D F) -> sameRelativePosition A B C D E F.
Proof.
intros A B C D E F HAB HAC HDE HDF H.
destruct (posF_mul_cases _ _ H) as [[H1 H2]|[H1 H2]]; split; split; intro Ha.
- apply acute_dotP; auto.
- apply acute_dotP; auto.
- exfalso; apply (posF_asym _ H1), obtuse_dotP; auto.
- exfalso; apply (posF_asym _ H2), obtuse_dotP; auto.
- exfalso; apply (posF_asym (dotP B A C)); [apply (acute_dotP B A C); auto|exact H1].
- exfalso; apply (posF_asym (dotP E D F)); [apply (acute_dotP E D F); auto|exact H2].
- apply obtuse_dotP; auto.
- apply obtuse_dotP; auto.
Qed.

End Grid.

End Orientation_coordinates.
