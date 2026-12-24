(** * Directed angles of lines, ratios, orientation and similar triangles

    The predicates used by the model of ADGlib (https://github.com/GeoCoq/ADGLib-Theorems) which are not
    those of GeoCoq: the equality of directed angles of lines (full angles,
    [equalLineAngles]), the equality of ratios of lengths ([equalRatios]),
    the orientation of triangles ([sameOrientation]), similar and congruent
    triangles with or without the same orientation.  Their properties are
    proved in [full_angles.v], [ratios.v], [orientation_coordinates.v] and
    the files of theorems [triangle_circle_theorems.v],
    [full_angles_theorems.v], [similar_triangles_theorems.v],
    [full_angles_ratios_properties.v] and [more_full_angles_theorems.v]. *)

Require Import GeoCoq.Main.main.

Section line_angles_ratios.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** ** Interpretation of the predicates which are not in GeoCoq *)

(** The triangles ABC and DEF have the same
    orientation. *)
Definition sameOrientation A B C D E F := eqo A B C D E F.

(** [sameRelativePosition A B C D E F]: the signs of the dot products
    (B - A).(C - A) and (E - D).(F - D) are the same, that is the angle BAC
    is acute (resp. obtuse) if and only if the angle EDF is. *)
Definition sameRelativePosition A B C D E F :=
  (acute B A C <-> acute E D F) /\ (obtuse B A C <-> obtuse E D F).

Definition similarTrianglesDirect A B C P Q R :=
  similarTriangles A B C P Q R /\ sameOrientation A B C P Q R.

Definition similarTrianglesReverse A B C P Q R :=
  similarTriangles A B C P Q R /\ sameOrientation A B C P R Q.

Definition congruentTrianglesDirect A B C P Q R :=
  congruentTriangles A B C P Q R /\ sameOrientation A B C P Q R.

Definition congruentTrianglesReverse A B C P Q R :=
  congruentTriangles A B C P Q R /\ sameOrientation A B C P R Q.

(** The directed angle from line AB to line CD (modulo pi) is the directed
    angle from line EF to line GH: a reflection, which reverses the directed
    angles, maps the lines AB and CD to lines parallel to GH and EF.  This
    definition is equivalent to the characterization in coordinates
    (u.v) (u' x v') = (u x v) (u'.v') of [full_angles_coordinates.v], with
    u = B - A, v = D - C, u' = F - E and v' = H - G
    (see [full_angles.v]). *)
Definition equalLineAngles A B C D E F G H :=
  A <> B /\ C <> D /\ E <> F /\ G <> H /\
  exists M N A' B' C' D',
    M <> N /\ reflection A' A M N /\ reflection B' B M N /\
    reflection C' C M N /\ reflection D' D M N /\
    parallel A' B' G H /\ parallel C' D' E F.

(** AB / CD = EF / GH: on two rays OQ and OQ', OP = AB, OQ = CD, OP' = EF,
    OQ' = GH and PP' is parallel to QQ' (Thales). *)
Definition equalRatios A B C D E F G H :=
  C <> D /\ G <> H /\
  exists O P Q P' Q',
    ~ collinear O Q Q' /\ (P = O \/ onRay O Q P) /\ (P' = O \/ onRay O Q' P') /\
    congruent O P A B /\ congruent O Q C D /\ congruent O P' E F /\ congruent O Q' G H /\
    ((P = O /\ P' = O) \/ parallel P P' Q Q').

(** Four points not all on one line. *)
Definition notAllCollinear A B C D :=
  ~ collinear A B C \/ ~ collinear A B D \/ ~ collinear A C D \/ ~ collinear B C D.

End line_angles_ratios.
