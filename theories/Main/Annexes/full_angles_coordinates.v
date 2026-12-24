(** * Full angles in coordinates

    A full angle is the directed angle from a line to another line, modulo
    pi.  With the coordinates of [coordinates_with_functions.v], the full
    angle from line AB to line CD is determined, up to a non zero factor,
    by the pair (u.v, u x v), where u = B - A and v = D - C.  The full angle
    from AB to CD is the full angle from EF to GH iff these pairs are
    proportional:

      (u.v) (u' x v') = (u x v) (u'.v').

    This file proves the properties of full angles for this algebraic
    predicate [FA].  They do not depend on a definition of full angles with
    the predicates of Tarski's geometry, which only has to be proved
    equivalent to [FA]. *)

Require Import GeoCoq.Main.Annexes.coordinates_with_functions.
From Stdlib Require Import NsatzTactic Ring Field.

Declare Scope FAScope.
Delimit Scope FAScope with FA.
Notation "0" := OF : FAScope.
Notation "1" := OneF : FAScope.
Notation "2" := TwoF : FAScope.
Infix "+" := AddF : FAScope.
Infix "*" := MulF : FAScope.
Infix "-" := SubF : FAScope.
Notation "- x" := (OppF x) : FAScope.
Infix "/" := DivF : FAScope.
Infix "=F=" := EqF (at level 70) : FAScope.
Local Open Scope FAScope.

Section Full_angles_algebra.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing : ringF.

(** ** Vectors of F^2 *)

Definition dotF (ux uy vx vy : F) := ux * vx + uy * vy.

Definition crossF (ux uy vx vy : F) := ux * vy - uy * vx.

Definition sqnF (ux uy : F) := ux * ux + uy * uy.

(** The full angle from (ux, uy) to (vx, vy) is the full angle from
    (wx, wy) to (tx, ty). *)
Definition FAeqF ux uy vx vy wx wy tx ty :=
  dotF ux uy vx vy * crossF wx wy tx ty =F= crossF ux uy vx vy * dotF wx wy tx ty.

Lemma neq40 : ~ (1 + 1) * (1 + 1) =F= 0.
Proof. apply neqO_mul_neqO; apply neq20. Qed.

Lemma neq80 : ~ (1 + 1) * ((1 + 1) * (1 + 1)) =F= 0.
Proof. apply neqO_mul_neqO; [apply neq20|apply neq40]. Qed.

Lemma cancelF : forall x y, ~ x =F= 0 -> x * y =F= 0 -> y =F= 0.
Proof. intros x y Hx Hxy; destruct (Fmult_integral x y Hxy); tauto. Qed.

Lemma lagrangeF : forall ux uy vx vy,
  dotF ux uy vx vy * dotF ux uy vx vy + crossF ux uy vx vy * crossF ux uy vx vy
  =F= sqnF ux uy * sqnF vx vy.
Proof. intros; unfold dotF, crossF, sqnF; ring. Qed.

Lemma dot_cross_nonzero : forall ux uy vx vy,
  ~ sqnF ux uy =F= 0 -> ~ sqnF vx vy =F= 0 ->
  ~ dotF ux uy vx vy * dotF ux uy vx vy + crossF ux uy vx vy * crossF ux uy vx vy
    =F= 0.
Proof.
intros ux uy vx vy Hu Hv; rewrite lagrangeF; apply neqO_mul_neqO; assumption.
Qed.

(** If (a, b) is not null and (x, y) and (z, t) are both proportional to
    (a, b), then (x, y) and (z, t) are proportional. *)
Lemma prop_transF : forall a b x y z t,
  ~ a * a + b * b =F= 0 ->
  x * b =F= y * a -> a * t =F= b * z -> x * t =F= y * z.
Proof.
intros a b x y z t Hab H1 H2.
assert (H : (a * a + b * b) * (x * t - y * z) =F= 0) by nsatz.
apply subF__eq0, (cancelF _ _ Hab H).
Qed.

(** ** The properties of full angles, for vectors *)

Ltac fa_unfold := unfold FAeqF, dotF, crossF, sqnF in *.

Lemma FAeqF_refl : forall ux uy vx vy, FAeqF ux uy vx vy ux uy vx vy.
Proof. intros; fa_unfold; ring. Qed.

Lemma FAeqF_sym : forall ux uy vx vy wx wy tx ty,
  FAeqF ux uy vx vy wx wy tx ty -> FAeqF wx wy tx ty ux uy vx vy.
Proof. intros; fa_unfold; nsatz. Qed.

Lemma FAeqF_trans : forall ux uy vx vy wx wy tx ty px py qx qy,
  ~ sqnF wx wy =F= 0 -> ~ sqnF tx ty =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty -> FAeqF wx wy tx ty px py qx qy ->
  FAeqF ux uy vx vy px py qx qy.
Proof.
intros ux uy vx vy wx wy tx ty px py qx qy Hw Ht H1 H2.
apply (prop_transF (dotF wx wy tx ty) (crossF wx wy tx ty));
  [apply dot_cross_nonzero; assumption|exact H1|exact H2].
Qed.

Lemma FAeqF_parallel : forall ux uy vx vy wx wy,
  crossF ux uy wx wy =F= 0 -> FAeqF ux uy vx vy wx wy vx vy.
Proof. intros; fa_unfold; nsatz. Qed.

Lemma FAeqF_antisym : forall ux uy vx vy wx wy tx ty,
  FAeqF ux uy vx vy wx wy tx ty -> FAeqF vx vy ux uy tx ty wx wy.
Proof. intros; fa_unfold; nsatz. Qed.

Lemma FAeqF_self : forall ux uy vx vy, FAeqF ux uy ux uy vx vy vx vy.
Proof. intros; fa_unfold; ring. Qed.

Lemma FAeqF_perpendicular : forall ux uy vx vy wx wy tx ty,
  dotF ux uy vx vy =F= 0 -> dotF wx wy tx ty =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty.
Proof. intros ux uy vx vy wx wy tx ty H1 H2; unfold FAeqF; rewrite H1, H2; ring. Qed.

Lemma FAeqF_perpendicular_perpendicular : forall ux uy vx vy wx wy tx ty,
  ~ sqnF ux uy =F= 0 -> ~ sqnF vx vy =F= 0 ->
  dotF ux uy wx wy =F= 0 -> dotF vx vy tx ty =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty.
Proof.
intros ux uy vx vy wx wy tx ty Hu Hv H1 H2.
apply subF__eq0, (cancelF (sqnF ux uy * sqnF vx vy));
  [apply neqO_mul_neqO; assumption|].
fa_unfold; nsatz.
Qed.

Lemma FAeqF_add : forall ux uy vx vy wx wy px py qx qy rx ry,
  ~ sqnF vx vy =F= 0 -> ~ sqnF qx qy =F= 0 ->
  FAeqF ux uy vx vy px py qx qy -> FAeqF vx vy wx wy qx qy rx ry ->
  FAeqF ux uy wx wy px py rx ry.
Proof.
intros ux uy vx vy wx wy px py qx qy rx ry Hv Hq H1 H2.
apply subF__eq0, (cancelF (sqnF vx vy * sqnF qx qy));
  [apply neqO_mul_neqO; assumption|].
fa_unfold; nsatz.
Qed.

Lemma FAeqF_zero : forall ux uy vx vy wx wy,
  ~ sqnF wx wy =F= 0 -> FAeqF ux uy vx vy wx wy wx wy -> crossF ux uy vx vy =F= 0.
Proof.
intros ux uy vx vy wx wy Hw H.
apply (cancelF (sqnF wx wy)); [assumption|].
fa_unfold; nsatz.
Qed.

Lemma FAeqF_right : forall ux uy vx vy wx wy tx ty,
  ~ sqnF wx wy =F= 0 -> ~ sqnF tx ty =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty -> dotF wx wy tx ty =F= 0 ->
  dotF ux uy vx vy =F= 0.
Proof.
intros ux uy vx vy wx wy tx ty Hw Ht H HD.
assert (Hnz := dot_cross_nonzero wx wy tx ty Hw Ht).
assert (Hc : ~ crossF wx wy tx ty =F= 0)
  by (intro Hc; apply Hnz; rewrite HD, Hc; ring).
apply (cancelF (crossF wx wy tx ty)); [assumption|].
unfold FAeqF in H; rewrite HD in H; nsatz.
Qed.

Lemma FAeqF_swap_means : forall ux uy vx vy wx wy tx ty,
  FAeqF ux uy vx vy wx wy tx ty -> FAeqF ux uy wx wy vx vy tx ty.
Proof. intros; fa_unfold; nsatz. Qed.

Lemma FAeqF_exchange : forall ux uy vx vy wx wy tx ty px py qx qy,
  ~ sqnF vx vy =F= 0 -> ~ sqnF wx wy =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty -> FAeqF vx vy px py qx qy wx wy ->
  FAeqF ux uy px py qx qy tx ty.
Proof.
intros ux uy vx vy wx wy tx ty px py qx qy Hv Hw H1 H2.
apply subF__eq0, (cancelF (sqnF vx vy * sqnF wx wy));
  [apply neqO_mul_neqO; assumption|].
fa_unfold; nsatz.
Qed.

Lemma FAeqF_double : forall ux uy vx vy,
  FAeqF ux uy vx vy vx vy ux uy ->
  dotF ux uy vx vy =F= 0 \/ crossF ux uy vx vy =F= 0.
Proof.
intros ux uy vx vy H.
apply Fmult_integral, (cancelF 2); [apply neq20|].
fa_unfold; unfold TwoF; nsatz.
Qed.

(** ** Reflections

    The linear part of the reflection about a line of direction w maps u to
    u' iff w.(u' - u) = 0 and w x (u' + u) = 0. *)

Definition reflF wx wy ux uy u'x u'y :=
  dotF wx wy (u'x - ux) (u'y - uy) =F= 0 /\ crossF wx wy (u'x + ux) (u'y + uy) =F= 0.

(** If the reflection maps the lines of directions u and v to lines parallel
    to t and w, then the full angle from u to v is the full angle from w to t. *)
Lemma reflF_FAeqF : forall wx wy ux uy u'x u'y vx vy v'x v'y px py qx qy,
  ~ sqnF wx wy =F= 0 ->
  reflF wx wy ux uy u'x u'y -> reflF wx wy vx vy v'x v'y ->
  crossF u'x u'y qx qy =F= 0 -> crossF v'x v'y px py =F= 0 ->
  FAeqF ux uy vx vy px py qx qy.
Proof.
intros wx wy ux uy u'x u'y vx vy v'x v'y px py qx qy Hw [H1 H2] [H3 H4] H5 H6.
apply subF__eq0, (cancelF (sqnF wx wy * sqnF wx wy));
  [apply neqO_mul_neqO; assumption|].
assert (NU := neq20).
unfold FAeqF, reflF, dotF, crossF, sqnF in *; nsatz.
Qed.

(** The image of u by the linear part of the reflection, multiplied by
    |w|^2. *)
Definition reflxF wx wy ux uy :=
  (1 + 1) * dotF wx wy ux uy * wx - sqnF wx wy * ux.
Definition reflyF wx wy ux uy :=
  (1 + 1) * dotF wx wy ux uy * wy - sqnF wx wy * uy.

Lemma reflF_explicit : forall wx wy ux uy u'x u'y,
  reflF wx wy ux uy u'x u'y ->
  sqnF wx wy * u'x =F= reflxF wx wy ux uy /\
  sqnF wx wy * u'y =F= reflyF wx wy ux uy.
Proof.
intros wx wy ux uy u'x u'y [H1 H2].
unfold reflxF, reflyF, dotF, crossF, sqnF in *; split; nsatz.
Qed.

Lemma FAeqF_reflF : forall wx wy ux uy u'x u'y vx vy v'x v'y px py qx qy,
  ~ sqnF wx wy =F= 0 -> ~ sqnF ux uy =F= 0 -> ~ sqnF qx qy =F= 0 ->
  reflF wx wy ux uy u'x u'y -> reflF wx wy vx vy v'x v'y ->
  crossF u'x u'y qx qy =F= 0 -> FAeqF ux uy vx vy px py qx qy ->
  crossF v'x v'y px py =F= 0.
Proof.
intros wx wy ux uy u'x u'y vx vy v'x v'y px py qx qy Hw Hu Hq Hr1 Hr2 H5 H6.
destruct (reflF_explicit _ _ _ _ _ _ Hr1) as [Hu1 Hu2].
destruct (reflF_explicit _ _ _ _ _ _ Hr2) as [Hv1 Hv2].
assert (Hz : crossF (reflxF wx wy ux uy) (reflyF wx wy ux uy) qx qy =F= 0).
  {
  unfold reflxF, reflyF, crossF in *; nsatz.
  }
assert (Hg : sqnF ux uy * sqnF qx qy *
             crossF (reflxF wx wy vx vy) (reflyF wx wy vx vy) px py =F= 0).
  {
  unfold FAeqF, reflxF, reflyF, dotF, crossF, sqnF in *; nsatz.
  }
apply (cancelF (sqnF wx wy * (sqnF ux uy * sqnF qx qy)));
  [apply neqO_mul_neqO; [|apply neqO_mul_neqO]; assumption|].
unfold reflxF, reflyF, crossF in *; nsatz.
Qed.

(** The reflection about the bisector of the angle between b and q, with
    |b| = |q|, maps b to q: a is the image of 0 and b' the image of b. *)
Lemma reflF_isosceles : forall wx wy ax ay bx by' b'x b'y qx qy,
  ~ sqnF wx wy =F= 0 ->
  wx * 2 =F= bx + qx -> wy * 2 =F= by' + qy -> sqnF bx by' =F= sqnF qx qy ->
  dotF wx wy ax ay =F= 0 -> crossF wx wy ax ay =F= 0 ->
  dotF wx wy (b'x - bx) (b'y - by') =F= 0 -> crossF wx wy (bx + b'x) (by' + b'y) =F= 0 ->
  crossF (b'x - ax) (b'y - ay) qx qy =F= 0.
Proof.
intros wx wy ax ay bx by' b'x b'y qx qy Hw H1 H2 H3 H4 H5 H6 H7.
apply (cancelF (sqnF wx wy)); [assumption|].
assert (NU := neq20); assert (NU4 := neq40); assert (NU8 := neq80); unfold TwoF in *.
unfold dotF, crossF, sqnF in *; nsatz.
Qed.

End Full_angles_algebra.

Section Full_angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing' : ringF.

(** An orthonormal grid gives the coordinates. *)
Variable SS U1 U2 : Tpoint.
Variable og : Cs O E SS U1 U2.

Definition cx P := fst (proj1_sig (coordinates_of_point_F SS U1 U2 og P)).
Definition cy P := snd (proj1_sig (coordinates_of_point_F SS U1 U2 og P)).

(** The components of the vector AB. *)
Definition vx A B := cx B - cx A.
Definition vy A B := cy B - cy A.

Definition sqn A B := sqnF (vx A B) (vy A B).
Definition fdot A B C D := dotF (vx A B) (vy A B) (vx C D) (vy C D).
Definition fcross A B C D := crossF (vx A B) (vy A B) (vx C D) (vy C D).

(** The full angle from AB to CD is the full angle from EF to GH. *)
Definition FA A B C D E F G H :=
  A <> B /\ C <> D /\ E <> F /\ G <> H /\
  FAeqF (vx A B) (vy A B) (vx C D) (vy C D) (vx E F) (vy E F) (vx G H) (vy G H).

Ltac dc :=
  unfold vx, vy, cx, cy in *;
  repeat match goal with
    |- context[ (coordinates_of_point_F _ _ _ _ ?X) ] =>
      let fx := fresh X "x" in
      let fy := fresh X "y" in
      destruct (coordinates_of_point_F SS U1 U2 og X) as [[fx fy] ?]
  end; simpl.

(** ** The predicates of Tarski's geometry in coordinates *)

Lemma neq_sqn : forall A B, A <> B <-> ~ sqn A B =F= 0.
Proof.
intros A B; rewrite (characterization_of_neq_F SS U1 U2 og A B).
unfold sqn, sqnF; dc.
split; intros H HH; apply H; nsatz.
Qed.

Lemma parallel_fcross : forall A B C D,
  parallel A B C D <-> A <> B /\ C <> D /\ fcross A B C D =F= 0.
Proof.
intros A B C D; rewrite 2 neq_sqn.
rewrite (characterization_of_parallelism_F SS U1 U2 og A B C D).
unfold sqn, sqnF, fcross, crossF; dc.
split; intros [H1 [H2 H3]].
- split; [intro; apply H2; nsatz|split; [intro; apply H3; nsatz|nsatz]].
- split; [nsatz|split; [intro; apply H1; nsatz|intro; apply H2; nsatz]].
Qed.

Lemma perpendicular_fdot : forall A B C D,
  perpendicular A B C D <-> A <> B /\ C <> D /\ fdot A B C D =F= 0.
Proof.
intros A B C D; rewrite 2 neq_sqn.
rewrite (characterization_of_perpendicularity_F SS U1 U2 og A B C D).
unfold sqn, sqnF, fdot, dotF; dc.
split; intros [H1 [H2 H3]].
- split; [intro; apply H2; nsatz|split; [intro; apply H3; nsatz|nsatz]].
- split; [nsatz|split; [intro; apply H1; nsatz|intro; apply H2; nsatz]].
Qed.

Lemma collinear_fcross : forall A B C, collinear A B C <-> fcross A B A C =F= 0.
Proof.
intros A B C; rewrite (characterization_of_collinearity_F SS U1 U2 og A B C).
unfold fcross, crossF; dc.
split; intro H; nsatz.
Qed.

Lemma midpoint_coords : forall M A B, midpoint M A B ->
  cx M * 2 - (cx A + cx B) =F= 0 /\ cy M * 2 - (cy A + cy B) =F= 0.
Proof.
intros M A B HM; rewrite (characterization_of_midpoint_F SS U1 U2 og A B M) in HM.
revert HM; dc; auto.
Qed.

(** The image P' of P by the reflection about the line MN: with w = N - M,
    w.(P' - P) = 0 and w x (P + P' - 2M) = 0. *)
Lemma reflection_coords : forall M N P P', M <> N -> reflection P' P M N ->
  dotF (vx M N) (vy M N) (vx P P') (vy P P') =F= 0 /\
  crossF (vx M N) (vy M N) (cx P + cx P' - 2 * cx M) (cy P + cy P' - 2 * cy M) =F= 0.
Proof.
intros M N P P' HMN [[_ [[X [HX HCol]] HPerp]]|[HMN' _]]; [|contradiction].
apply midpoint_coords in HX; destruct HX as [HX1 HX2].
assert (HC : fcross M N M X =F= 0) by (apply collinear_fcross; Col).
assert (HD : fdot M N P P' =F= 0).
  {
  destruct HPerp as [HPerp|HEq]; [apply perpendicular_fdot, HPerp|].
  subst P'; unfold fdot, dotF, vx, vy; ring.
  }
revert HX1 HX2 HC HD; unfold fdot, fcross, dotF, crossF, vx, vy; unfold TwoF.
intros HX1 HX2 HC HD; split; [assumption|nsatz].
Qed.

(** ** The properties of full angles *)

Ltac FA_intro :=
  unfold FA in *; repeat match goal with
    | H : _ /\ _ |- _ => destruct H
  end.

Ltac FA_split :=
  try unfold FA;
  repeat match goal with |- _ <> _ /\ _ => split; [auto|] end.

Ltac sqn_nz :=
  match goal with
    | H : ?A <> ?B |- ~ sqnF (vx ?A ?B) (vy ?A ?B) =F= 0 =>
        apply (neq_sqn A B), H
  end.

Lemma FA_refl : forall A B C D, A <> B -> C <> D -> FA A B C D A B C D.
Proof.
intros; FA_split; apply FAeqF_refl.
Qed.

Lemma FA_sym : forall A B C D E F G H,
  FA A B C D E F G H -> FA E F G H A B C D.
Proof.
intros; FA_intro; FA_split; apply FAeqF_sym; assumption.
Qed.

Lemma FA_trans : forall A B C D E F G H I J K L,
  FA A B C D E F G H -> FA E F G H I J K L -> FA A B C D I J K L.
Proof.
intros; FA_intro; FA_split.
apply (FAeqF_trans _ _ _ _ (vx E F) (vy E F) (vx G H) (vy G H));
  first [sqn_nz|assumption].
Qed.

Lemma FA_parallel : forall A B C D E F,
  parallel A B E F -> C <> D -> FA A B C D E F C D.
Proof.
intros A B C D E F HPar HCD.
apply parallel_fcross in HPar; destruct HPar as [HAB [HEF HC]].
FA_split; apply FAeqF_parallel, HC.
Qed.

Lemma FA_antisym : forall A B C D E F G H,
  FA A B C D E F G H -> FA C D A B G H E F.
Proof.
intros; FA_intro; FA_split; apply FAeqF_antisym; assumption.
Qed.

Lemma FA_self : forall A B C D, A <> B -> C <> D -> FA A B A B C D C D.
Proof.
intros; FA_split; apply FAeqF_self.
Qed.

Lemma FA_perpendicular : forall A B C D E F G H,
  perpendicular A B C D -> perpendicular E F G H -> FA A B C D E F G H.
Proof.
intros A B C D E F G H HP1 HP2.
apply perpendicular_fdot in HP1; destruct HP1 as [HAB [HCD H1]].
apply perpendicular_fdot in HP2; destruct HP2 as [HEF [HGH H2]].
FA_split; apply FAeqF_perpendicular; assumption.
Qed.

Lemma FA_perpendicular_perpendicular : forall A B C D A' B' C' D',
  perpendicular A B A' B' -> perpendicular C D C' D' -> FA A B C D A' B' C' D'.
Proof.
intros A B C D A' B' C' D' HP1 HP2.
apply perpendicular_fdot in HP1; destruct HP1 as [HAB [HA'B' H1]].
apply perpendicular_fdot in HP2; destruct HP2 as [HCD [HC'D' H2]].
FA_split; apply FAeqF_perpendicular_perpendicular;
  first [sqn_nz|assumption].
Qed.

Lemma FA_add : forall A B C D E F M N P Q R U,
  FA A B C D M N P Q -> FA C D E F P Q R U -> FA A B E F M N R U.
Proof.
intros; FA_intro; FA_split.
apply (FAeqF_add _ _ (vx C D) (vy C D) _ _ _ _ (vx P Q) (vy P Q));
  first [sqn_nz|assumption].
Qed.

Lemma FA_zero : forall A B C D E F,
  FA A B C D E F E F -> parallel A B C D.
Proof.
intros; FA_intro; apply parallel_fcross; FA_split.
apply (FAeqF_zero _ _ _ _ (vx E F) (vy E F)); first [sqn_nz|assumption].
Qed.

Lemma FA_right : forall A B C D E F G H,
  FA A B C D E F G H -> perpendicular E F G H -> perpendicular A B C D.
Proof.
intros A B C D E F G H HFA HP.
apply perpendicular_fdot in HP; destruct HP as [HEF [HGH HP]].
FA_intro; apply perpendicular_fdot; FA_split.
apply (FAeqF_right _ _ _ _ (vx E F) (vy E F) (vx G H) (vy G H));
  first [sqn_nz|assumption].
Qed.

Lemma FA_swap_means : forall A B C D E F G H,
  FA A B C D E F G H -> FA A B E F C D G H.
Proof.
intros; FA_intro; FA_split; apply FAeqF_swap_means; assumption.
Qed.

Lemma FA_exchange : forall A B C D E F G H I J K L,
  FA A B C D E F G H -> FA C D I J K L E F -> FA A B I J K L G H.
Proof.
intros; FA_intro; FA_split.
apply (FAeqF_exchange _ _ (vx C D) (vy C D) (vx E F) (vy E F));
  first [sqn_nz|assumption].
Qed.

Lemma FA_double_parallel : forall A B C D,
  FA A B C D C D A B -> ~ perpendicular A B C D -> parallel A B C D.
Proof.
intros A B C D HFA HNPerp; FA_intro.
destruct (FAeqF_double _ _ _ _ H3) as [HD|HC].
- exfalso; apply HNPerp, perpendicular_fdot; FA_split; assumption.
- apply parallel_fcross; FA_split; assumption.
Qed.

Lemma FA_double_perpendicular : forall A B C D,
  FA A B C D C D A B -> ~ parallel A B C D -> perpendicular A B C D.
Proof.
intros A B C D HFA HNPar; FA_intro.
destruct (FAeqF_double _ _ _ _ H3) as [HD|HC].
- apply perpendicular_fdot; FA_split; assumption.
- exfalso; apply HNPar, parallel_fcross; FA_split; assumption.
Qed.

End Full_angles.

Section Full_angles_algebra.

(** The algebraic part of the theorems about full angles.  To keep
    the computations small, one of the points is at the origin. *)

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing''' : ringF.

Ltac alg := assert (NU := neq20); assert (NU4 := neq40); assert (NU8 := neq80);
  unfold TwoF in *; unfold FAeqF, dotF, crossF, sqnF in *; nsatz.

(** arc_determines_internal_angles: inscribed angles; the center of the circle is the origin. *)
Lemma alg_r03 : forall ax ay bx by' px py qx qy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF px py -> sqnF ax ay =F= sqnF qx qy ->
  FAeqF (ax - px) (ay - py) (bx - px) (by' - py) (ax - qx) (ay - qy) (bx - qx) (by' - qy) /\
  FAeqF (qx - ax) (qy - ay) (px - ax) (py - ay) (qx - bx) (qy - by') (px - bx) (py - by') /\
  FAeqF (bx - ax) (by' - ay) (qx - bx) (qy - by') (px - ax) (py - ay) (qx - px) (qy - py) /\
  FAeqF (bx - ax) (by' - ay) (px - ax) (py - ay) (bx - qx) (by' - qy) (px - qx) (py - qy).
Proof. intros; split; [alg|split; [alg|split; alg]]. Qed.

(** congruent_angles_are_in_a_cyclic: converse of arc_determines_internal_angles; O is the center of the circle ABP. *)
Lemma alg_r04 : forall ox oy ax ay bx by' px py qx qy,
  sqnF (ax - ox) (ay - oy) =F= sqnF (bx - ox) (by' - oy) ->
  sqnF (ax - ox) (ay - oy) =F= sqnF (px - ox) (py - oy) ->
  FAeqF (ax - px) (ay - py) (bx - px) (by' - py) (ax - qx) (ay - qy) (bx - qx) (by' - qy) ->
  crossF (ax - px) (ay - py) (bx - px) (by' - py) *
  (sqnF (qx - ox) (qy - oy) - sqnF (ax - ox) (ay - oy)) =F= 0.
Proof. intros; alg. Qed.

(** incenter_theorem: incenter; X is the origin. *)
Lemma alg_r46 : forall ax ay bx by' cx cy,
  FAeqF (bx - ax) (by' - ay) (0 - ax) (0 - ay) (0 - ax) (0 - ay) (cx - ax) (cy - ay) ->
  FAeqF (ax - bx) (ay - by') (0 - bx) (0 - by') (0 - bx) (0 - by') (cx - bx) (cy - by') ->
  crossF (bx - ax) (by' - ay) (cx - ax) (cy - ay) * sqnF ax ay * sqnF bx by' * sqnF cx cy *
  (dotF (bx - cx) (by' - cy) (0 - cx) (0 - cy) * crossF (0 - cx) (0 - cy) (ax - cx) (ay - cy) -
   crossF (bx - cx) (by' - cy) (0 - cx) (0 - cy) * dotF (0 - cx) (0 - cy) (ax - cx) (ay - cy))
  =F= 0.
Proof. intros; alg. Qed.

(** intersection_bisectors: C is the origin and O the center of the circle ABC. *)
Lemma alg_r74 : forall ax ay bx by' dx dy ox oy,
  FAeqF ax ay dx dy dx dy bx by' ->
  sqnF (ax - dx) (ay - dy) =F= sqnF (bx - dx) (by' - dy) ->
  sqnF ox oy =F= sqnF (ax - ox) (ay - oy) -> sqnF ox oy =F= sqnF (bx - ox) (by' - oy) ->
  crossF ax ay bx by' * dotF (bx - ax) (by' - ay) dx dy *
  (sqnF (dx - ox) (dy - oy) - sqnF ox oy) =F= 0.
Proof. intros; alg. Qed.

(** circumcenter_characterization_1: A is the origin, w is orthogonal to AC. *)
Lemma alg_r87 : forall bx by' cx cy ox oy wx wy,
  sqnF ox oy =F= sqnF (cx - ox) (cy - oy) ->
  dotF wx wy cx cy =F= 0 ->
  FAeqF bx by' (cx - bx) (cy - by') ox oy wx wy ->
  crossF bx by' cx cy * crossF cx cy wx wy *
  (sqnF (bx - ox) (by' - oy) - sqnF ox oy) =F= 0.
Proof. intros; alg. Qed.

(** circumcenter_characterization_2: w is orthogonal to AC. *)
Lemma alg_r88 : forall ox oy ax ay bx by' cx cy wx wy,
  sqnF (ax - ox) (ay - oy) =F= sqnF (bx - ox) (by' - oy) ->
  sqnF (ax - ox) (ay - oy) =F= sqnF (cx - ox) (cy - oy) ->
  dotF wx wy (ax - cx) (ay - cy) =F= 0 ->
  sqnF (ax - cx) (ay - cy) *
  (dotF (bx - ax) (by' - ay) (cx - bx) (cy - by') * crossF (ox - ax) (oy - ay) wx wy -
   crossF (bx - ax) (by' - ay) (cx - bx) (cy - by') * dotF (ox - ax) (oy - ay) wx wy) =F= 0.
Proof. intros; alg. Qed.

(** angles_of_iso_trapezoid: isosceles trapezoid; A is the origin. *)
Lemma alg_r91 : forall bx by' cx cy dx dy,
  sqnF bx by' =F= sqnF (dx - cx) (dy - cy) ->
  crossF dx dy (cx - bx) (cy - by') =F= 0 ->
  crossF bx by' (dx - cx) (dy - cy) *
  (dotF (0 - cx) (0 - cy) (bx - cx) (by' - cy) * crossF (cx - bx) (cy - by') (dx - bx) (dy - by') -
   crossF (0 - cx) (0 - cy) (bx - cx) (by' - cy) * dotF (cx - bx) (cy - by') (dx - bx) (dy - by'))
  =F= 0.
Proof. intros; alg. Qed.

(** same_chord_same_arc_3: equal chords AB and PQ; the center of the circle is the origin. *)
Lemma alg_r80 : forall ax ay bx by' px py qx qy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF px py -> sqnF ax ay =F= sqnF qx qy ->
  sqnF (bx - ax) (by' - ay) =F= sqnF (qx - px) (qy - py) ->
  crossF (px - ax) (py - ay) (qx - bx) (qy - by') * sqnF ax ay *
  (dotF (ax - px) (ay - py) (bx - px) (by' - py) * crossF (bx - px) (by' - py) (bx - qx) (by' - qy) -
   crossF (ax - px) (ay - py) (bx - px) (by' - py) * dotF (bx - px) (by' - py) (bx - qx) (by' - qy))
  =F= 0.
Proof. intros; alg. Qed.

(** ** Ratios *)

(** Thales: O is the origin, P is on the line OQ, P' on the line OQ' and PP'
    is parallel to QQ'. *)
Lemma alg_thales : forall px py qx qy p'x p'y q'x q'y,
  crossF px py qx qy =F= 0 -> crossF p'x p'y q'x q'y =F= 0 ->
  crossF (p'x - px) (p'y - py) (q'x - qx) (q'y - qy) =F= 0 ->
  crossF qx qy q'x q'y * crossF qx qy q'x q'y *
  (sqnF p'x p'y * sqnF qx qy - sqnF px py * sqnF q'x q'y) =F= 0.
Proof. intros; alg. Qed.

(** bisector_theorem_1: A is the origin. *)
Lemma alg_r11 : forall bx by' cx cy dx dy,
  sqnF (bx - dx) (by' - dy) * sqnF cx cy =F= sqnF (cx - dx) (cy - dy) * sqnF bx by' ->
  crossF (bx - dx) (by' - dy) (cx - dx) (cy - dy) =F= 0 ->
  crossF bx by' cx cy * sqnF (cx - bx) (cy - by') *
  (dotF bx by' dx dy * crossF dx dy cx cy - crossF bx by' dx dy * dotF dx dy cx cy) =F= 0.
Proof. intros; alg. Qed.

(** bisector_theorem_2: A is the origin. *)
Lemma alg_r12 : forall bx by' cx cy dx dy,
  FAeqF bx by' dx dy dx dy cx cy ->
  crossF (bx - dx) (by' - dy) (cx - dx) (cy - dy) =F= 0 ->
  crossF bx by' cx cy *
  (sqnF (bx - dx) (by' - dy) * sqnF cx cy - sqnF (cx - dx) (cy - dy) * sqnF bx by') =F= 0.
Proof. intros; alg. Qed.

(** thales_theorem_4: A is the origin. *)
Lemma alg_r42 : forall bx by' cx cy dx dy mx my nx ny,
  crossF bx by' (dx - cx) (dy - cy) =F= 0 -> crossF mx my dx dy =F= 0 ->
  crossF (nx - bx) (ny - by') (cx - bx) (cy - by') =F= 0 ->
  crossF (nx - mx) (ny - my) bx by' =F= 0 ->
  crossF bx by' cx cy *
  (sqnF mx my * sqnF (cx - nx) (cy - ny) - sqnF (dx - mx) (dy - my) * sqnF (bx - nx) (by' - ny))
  =F= 0.
Proof. intros; alg. Qed.

(** ** Orientation *)

(** The construction of [eqo]: u = AB, c = AC, v = A1B1, d = A1C1,
    w = A1B2, k = AK and e = AC'. *)
Lemma alg_eqo_ss : forall ux uy cx cy wx wy vx vy dx dy kx ky ex ey,
  dotF ux uy cx cy =F= 0 -> dotF vx vy dx dy =F= 0 -> crossF wx wy vx vy =F= 0 ->
  sqnF wx wy =F= sqnF ux uy ->
  (1 + 1) * kx =F= ux - wx -> (1 + 1) * ky =F= uy - wy -> ex =F= 0 - dx -> ey =F= 0 - dy ->
  crossF kx ky cx cy * crossF kx ky ex ey * ((1 + 1) * (1 + 1)) *
  sqnF ux uy * sqnF vx vy * dotF wx wy vx vy =F=
  crossF ux uy cx cy * crossF vx vy dx dy * sqnF vx vy *
  ((sqnF ux uy - dotF ux uy wx wy) * (sqnF ux uy - dotF ux uy wx wy)).
Proof. intros; alg. Qed.

Lemma alg_eqo_ss_neq : forall ux uy wx wy kx ky,
  sqnF wx wy =F= sqnF ux uy ->
  (1 + 1) * kx =F= ux - wx -> (1 + 1) * ky =F= uy - wy ->
  (1 + 1) * ((1 + 1) * sqnF kx ky) =F= (1 + 1) * (sqnF ux uy - dotF ux uy wx wy).
Proof.
intros ux uy wx wy kx ky H H1 H2; unfold sqnF, dotF in *.
setoid_replace ((1 + 1) * ((1 + 1) * (kx * kx + ky * ky)))
  with ((1 + 1) * kx * ((1 + 1) * kx) + (1 + 1) * ky * ((1 + 1) * ky)) by ring.
rewrite H1, H2; nsatz.
Qed.

Lemma alg_eqo_bet1 : forall ux uy cx cy vx vy dx dy,
  dotF ux uy cx cy =F= 0 -> dotF vx vy dx dy =F= 0 -> crossF ux uy vx vy =F= 0 ->
  dotF cx cy dx dy * sqnF ux uy * sqnF vx vy =F=
  crossF ux uy cx cy * crossF vx vy dx dy * dotF ux uy vx vy.
Proof. intros; alg. Qed.

Lemma alg_eqo_bet2 : forall ux uy cx cy vx vy dx dy,
  dotF ux uy cx cy =F= 0 -> dotF vx vy dx dy =F= 0 -> crossF ux uy vx vy =F= 0 ->
  crossF cx cy dx dy * sqnF ux uy * sqnF vx vy =F= 0.
Proof. intros; alg. Qed.

(** thales_theorem_2: O is the origin. *)
Lemma alg_r27 : forall ax ay cx cy bx by' dx dy,
  crossF ax ay cx cy =F= 0 -> crossF bx by' dx dy =F= 0 ->
  sqnF ax ay * dotF (0 - bx) (0 - by') (dx - bx) (dy - by') =F=
  dotF (0 - ax) (0 - ay) (cx - ax) (cy - ay) * sqnF bx by' ->
  sqnF ax ay * sqnF bx by' * crossF (bx - ax) (by' - ay) (dx - cx) (dy - cy) =F= 0.
Proof. intros; alg. Qed.

(** ** Congruent angles

    a = BA, c = BC, d = ED, f = EF, d1 = ED', f1 = EF' with ED' = BA and
    EF' = BC on the rays ED and EF; na, nc, nd and nf are the norms. *)
Lemma alg_conga1 : forall ax ay cx cy dx dy fx fy d1x d1y f1x f1y na nc nd nf,
  na * na =F= sqnF ax ay -> nc * nc =F= sqnF cx cy -> nd * nd =F= sqnF dx dy ->
  nf * nf =F= sqnF fx fy ->
  crossF dx dy d1x d1y =F= 0 -> crossF fx fy f1x f1y =F= 0 ->
  dotF dx dy d1x d1y =F= nd * na -> dotF fx fy f1x f1y =F= nf * nc ->
  sqnF d1x d1y =F= sqnF ax ay -> sqnF f1x f1y =F= sqnF cx cy ->
  sqnF (cx - ax) (cy - ay) =F= sqnF (f1x - d1x) (f1y - d1y) ->
  nd * nf * (dotF ax ay cx cy * nd * nf - dotF dx dy fx fy * na * nc) =F= 0.
Proof. intros; alg. Qed.

Lemma alg_conga2 : forall ax ay cx cy dx dy fx fy d1x d1y f1x f1y na nc nd nf,
  na * na =F= sqnF ax ay -> nc * nc =F= sqnF cx cy -> nd * nd =F= sqnF dx dy ->
  nf * nf =F= sqnF fx fy ->
  crossF dx dy d1x d1y =F= 0 -> crossF fx fy f1x f1y =F= 0 ->
  dotF dx dy d1x d1y =F= nd * na -> dotF fx fy f1x f1y =F= nf * nc ->
  sqnF d1x d1y =F= sqnF ax ay -> sqnF f1x f1y =F= sqnF cx cy ->
  dotF ax ay cx cy * nd * nf =F= dotF dx dy fx fy * na * nc ->
  nd * nf * (sqnF (cx - ax) (cy - ay) - sqnF (f1x - d1x) (f1y - d1y)) =F= 0.
Proof. intros; alg. Qed.

(** The third angle of two triangles with two equal full angles; B and Q
    are the origin. *)
Lemma alg_third_angle : forall ax ay cx cy px py rx ry,
  FAeqF ax ay cx cy px py rx ry ->
  FAeqF (ax - cx) (ay - cy) (0 - cx) (0 - cy) (px - rx) (py - ry) (0 - rx) (0 - ry) ->
  sqnF cx cy * sqnF rx ry *
  (dotF (0 - ax) (0 - ay) (cx - ax) (cy - ay) * crossF (0 - px) (0 - py) (rx - px) (ry - py) -
   crossF (0 - ax) (0 - ay) (cx - ax) (cy - ay) * dotF (0 - px) (0 - py) (rx - px) (ry - py)) =F= 0.
Proof. intros; alg. Qed.

Lemma alg_third_angle_rev : forall ax ay cx cy px py rx ry,
  FAeqF ax ay cx cy rx ry px py ->
  FAeqF (ax - cx) (ay - cy) (0 - cx) (0 - cy) (0 - rx) (0 - ry) (px - rx) (py - ry) ->
  sqnF cx cy * sqnF rx ry *
  (dotF (0 - ax) (0 - ay) (cx - ax) (cy - ay) * crossF (rx - px) (ry - py) (0 - px) (0 - py) -
   crossF (0 - ax) (0 - ay) (cx - ax) (cy - ay) * dotF (rx - px) (ry - py) (0 - px) (0 - py)) =F= 0.
Proof. intros; alg. Qed.

(** Extended law of sines: the center of the circle ABC is the origin. *)
Lemma alg_law_of_sines : forall ax ay bx by' cx cy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  sqnF (bx - ax) (by' - ay) * (sqnF (ax - cx) (ay - cy) * sqnF (bx - cx) (by' - cy)) =F=
  (1 + 1) * (1 + 1) * sqnF ax ay *
  (crossF (ax - cx) (ay - cy) (bx - cx) (by' - cy) * crossF (ax - cx) (ay - cy) (bx - cx) (by' - cy)).
Proof. intros; alg. Qed.

End Full_angles_algebra.
