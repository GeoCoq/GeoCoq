Require Import GeoCoq.Axioms.Definitions.

Section Euclid_def.

Context {Tn   : Tarski_neutral}.

(** First some statements needed for equivalence proofs
between different versions of the parallel postulate. *)

Definition decidability_of_parallelism := forall A B C D,
  parallel A B C D \/ ~ parallel A B C D.

Definition decidability_of_not_intersection := forall A B C D,
  ~ (exists I, collinear I A B /\ collinear I C D) \/
  ~ ~ (exists I, collinear I A B /\ collinear I C D).

Definition decidability_of_intersection := forall A B C D,
  (exists I, collinear I A B /\ collinear I C D) \/
  ~ (exists I, collinear I A B /\ collinear I C D).

(*
Definition decidability_of_intersection_in_a_plane :=
  forall A B C D,
  Coplanar A B C D ->
  (exists I, collinear I A B /\ collinear I C D) \/
  ~ (exists I, collinear I A B /\ collinear I C D).
*)

Definition tarski_s_parallel_postulate := forall A B C D T,
  betweenNonStrict A D T -> betweenNonStrict B D C -> A <> D ->
  exists X Y, betweenNonStrict A B X /\ betweenNonStrict A C Y /\
              betweenNonStrict X T Y.

(** This is uniqueness of parallel postulate. *)

Definition playfair_s_postulate := forall A1 A2 B1 B2 C1 C2 P,
  parallel A1 A2 B1 B2 -> collinear P B1 B2 ->
  parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
  collinear C1 B1 B2 /\ collinear C2 B1 B2.

(** The sum of the angles of triangles is the flat angle.
    Notice that we do not use pi here,
    because defining angle measure requires some continuity axioms. *)

Definition triangle_postulate := forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F -> betweenNonStrict D E F.

(** A figure with three right angles is closed. *)

Definition bachmann_s_lotschnittaxiom := forall P Q R P1 R1,
  P <> Q -> Q <> R ->
  rightAngle P Q R -> rightAngle Q P P1 -> rightAngle Q R R1 ->
  Coplanar P Q R P1 -> Coplanar P Q R R1 ->
  exists S, collinear P P1 S /\ collinear R R1 S.

(** Transitivity of parallelism. *)

Definition postulate_of_transitivity_of_parallelism := forall A1 A2 B1 B2 C1 C2,
  parallel A1 A2 B1 B2 -> parallel B1 B2 C1 C2 ->
  parallel A1 A2 C1 C2.

(** This is the converse of triangle_mid_par. *)

Definition midpoint_converse_postulate := forall A B C P Q,
  ~ collinear A B C ->
  midpoint P B C -> parallel A B Q P -> collinear A C Q ->
  midpoint Q A C.

(** This is the converse of l12_21_b.
    The alternate interior angles between two parallel lines are congruent. *)

Definition alternate_interior_angles_postulate := forall A B C D,
  oppositeSides A C B D -> parallel A B C D ->
  congruentAngles B A C D C A.

(** The consecutive interior angles between two parallel lines are
    supplementary. *)

Definition consecutive_interior_angles_postulate := forall A B C D,
  sameSide B C A D -> parallel A B C D -> supplementary A B C B C D.

(** If two lines are parallel, every perpendicular to one of the lines is
    perpendicular to the other. *)

Definition perpendicular_transversal_postulate := forall A B C D P Q,
  parallel A B C D -> perpendicular A B P Q -> Coplanar C D P Q ->
  perpendicular C D P Q.

(** Two lines, each perpendicular to one of a pair of parallel lines, are
    parallel. *)

Definition postulate_of_parallelism_of_perpendicular_transversals :=
  forall A1 A2 B1 B2 C1 C2 D1 D2,
    parallel A1 A2 B1 B2 ->
    perpendicular A1 A2 C1 C2 -> perpendicular B1 B2 D1 D2 ->
    Coplanar A1 A2 C1 D1 -> Coplanar A1 A2 C1 D2 ->
    Coplanar A1 A2 C2 D1 -> Coplanar A1 A2 C2 D2 ->
    parallel C1 C2 D1 D2.

(** If two lines are parallel then they are everywhere equidistant. *)

Definition universal_posidonius_postulate := forall A1 A2 A3 A4 B1 B2 B3 B4,
  parallel A1 A2 B1 B2 ->
  collinear A1 A2 A3 -> collinear B1 B2 B3 -> perpendicular A1 A2 A3 B3 ->
  collinear A1 A2 A4 -> collinear B1 B2 B4 -> perpendicular A1 A2 A4 B4 ->
  congruent A3 B3 A4 B4.

(** A variant of Playfair's postulate useful in the proofs. *)

Definition alternative_playfair_s_postulate := forall A1 A2 B1 B2 C1 C2 P,
  perpendicular2 A1 A2 B1 B2 P -> ~ collinear A1 A2 P -> collinear P B1 B2 ->
  Coplanar A1 A2 B1 B2 -> parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
  collinear C1 B1 B2 /\ collinear C2 B1 B2.

(** According to wikipedia:
"Proclus (410-485) wrote a commentary on The Elements where he comments on
 attempted proofs to deduce the fifth postulate from the other four, in
 particular he notes that Ptolemy had produced a false 'proof'.
 Proclus then goes on to give a false proof of his own.
 However he did give a postulate which is equivalent to the fifth postulate."
*)

Definition proclus_postulate := forall A B C D P Q,
  parallel A B C D -> collinear A B P -> ~ collinear A B Q ->
  Coplanar C D P Q ->
  exists Y, collinear P Q Y /\ collinear C D Y.

Definition alternative_proclus_postulate := forall A B C D P Q,
  perpendicular2 A B C D P -> ~ collinear C D P -> Coplanar A B C D ->
  collinear A B P -> ~ collinear A B Q -> Coplanar C D P Q ->
  exists Y, collinear P Q Y /\ collinear C D Y.

(** Non degenerated triangles can be circumscribed. *)

Definition triangle_circumscription_principle := forall A B C,
  ~ collinear A B C ->
  exists CC, congruent A CC B CC /\ congruent A CC C CC /\ Coplanar A B C CC.

(** For any given acute angle, any point together with
    its orthogonal projection on one side of the angle
    form a line which intersects the other side. *)

Definition inverse_projection_postulate := forall A B C P Q,
  acute A B C ->
  onRay B A P -> P <> Q -> rightAngle B P Q -> Coplanar A B C Q ->
  exists Y, onRay B C Y /\ collinear P Q Y.

(** Given a non-degenerated parallelogram PRQS and a point U strictly between
    Q and R, the rays PU and SQ intersect beyond U and Q. *)

Definition euclid_5 := forall P Q R S T U,
  between P T Q -> between R T S -> between Q U R -> ~ collinear P Q S ->
  congruent P T Q T -> congruent R T S T ->
  exists I, between S Q I /\ between P U I.

(** Given a non-degenerated parallelogram PRQS and a point U not on line PR,
    the lines PU and SQ intersect. *)

Definition strong_parallel_postulate :=  forall P Q R S T U,
  between P T Q -> between R T S -> ~ collinear P R U ->
  Coplanar P Q R U ->
  congruent P T Q T -> congruent R T S T ->
  exists I, collinear S Q I /\ collinear P U I.

(** If a straight line falling on two straight lines make
    the sum of the interior angles on the same side different from two right
    angles, the two straight lines meet if produced indefinitely. *)

Definition alternative_strong_parallel_postulate := forall A B C D P Q R,
  sameSide B C A D -> sumAngles A B C B C D P Q R -> ~ betweenNonStrict P Q R ->
  exists Y, collinear B A Y /\ collinear C D Y.

(** If a straight line falling on two straight lines
    make the interior angles on the same side less than two right angles,
    the two straight lines, if produced indefinitely,
    meet on that side on which are the angles less than the two right angles. *)

Definition euclid_s_parallel_postulate := forall A B C D P Q R,
  sameSide B C A D -> sumAnglesLessThanStraightAngle A B C B C D ->
  sumAngles A B C B C D P Q R -> ~ betweenNonStrict P Q R ->
  exists Y, onRay B A Y /\ onRay C D Y.

(** There exists a triangle whose sum of angles is equal to the flat angle. *)

Definition postulate_of_existence_of_a_triangle_whose_angles_sum_to_two_rights :=
  exists A B C D E F, ~ collinear A B C /\
                      sumAnglesTriangleCongruent A B C D E F /\
                      betweenNonStrict D E F.

(** There exists two lines which are everywhere equidistant. *)

Definition posidonius_postulate :=
  exists A1 A2 B1 B2,
    ~ collinear A1 A2 B1 /\ B1 <> B2 /\ Coplanar A1 A2 B1 B2 /\
    forall A3 A4 B3 B4,
      collinear A1 A2 A3 -> collinear B1 B2 B3 -> perpendicular A1 A2 A3 B3 ->
      collinear A1 A2 A4 -> collinear B1 B2 B4 -> perpendicular A1 A2 A4 B4 ->
      congruent A3 B3 A4 B4.

(** There exists two non congruent similar triangles. *)

Definition postulate_of_existence_of_similar_triangles :=
  exists A B C D E F,
    ~ collinear A B C /\ ~ congruent A B D E /\
    congruentAngles A B C D E F /\ congruentAngles B C A E F D /\
    congruentAngles C A B F D E.

(** If A, B and C are points on a circle where the line AB is a diameter of the
    circle, then the angle ACB is a right angle. *)

Definition thales_postulate := forall A B C M,
  midpoint M A B -> congruent M A M C -> rightAngle A C B.

(** The circumcenter of a right triangle is the midpoint of the hypotenuse. *)

Definition thales_converse_postulate := forall A B C M,
  midpoint M A B -> rightAngle A C B -> congruent M A M C.

(** There exists a right triangle whose circumcenter is the midpoint of the
    hypotenuse. *)

Definition existential_thales_postulate :=
  exists A B C M, ~ collinear A B C /\ midpoint M A B /\
  congruent M A M C /\ rightAngle A C B.

(** The angles of a any Saccheri quadrilateral are right. *)

Definition postulate_of_right_saccheri_quadrilaterals := forall A B C D,
  saccheri A B C D -> rightAngle A B C.

(** There exists a Saccheri quadrilateral whose angles are right. *)

Definition postulate_of_existence_of_a_right_saccheri_quadrilateral :=
  exists A B C D, saccheri A B C D /\ rightAngle A B C.

(** The angles of a any Lambert quadrilateral are right, i.e
    if in a quadrilateral three angles are right, so is the fourth. *)

Definition postulate_of_right_lambert_quadrilaterals := forall A B C D,
  lambert A B C D -> rightAngle B C D.

(** There exists a Lambert quadrilateral whose angles are right. *)

Definition postulate_of_existence_of_a_right_lambert_quadrilateral :=
  exists A B C D, lambert A B C D /\ rightAngle B C D.

(** For any angle, that, together with itself, make a right angle,
    any point together with its orthogonal projection on one side of the angle
    form a line which intersects the other side. *)

Definition weak_inverse_projection_postulate := forall A B C D E F P Q,
  acute A B C -> rightAngle D E F -> sumAngles A B C A B C D E F ->
  onRay B A P -> P <> Q -> rightAngle B P Q -> Coplanar A B C Q ->
  exists Y, onRay B C Y /\ collinear P Q Y.

Definition weak_tarski_s_parallel_postulate := forall A B C T,
  rightAngle A B C -> insideAngle T A B C ->
  exists X Y, onRay B A X /\ onRay B C Y /\ betweenNonStrict X T Y.

(** The perpendicular bisectors of the legs of a right triangle intersect *)

Definition weak_triangle_circumscription_principle := forall A B C A1 A2 B1 B2,
  ~ collinear A B C -> rightAngle A C B ->
  perpendicularBisector A1 A2 B C -> perpendicularBisector B1 B2 A C ->
  Coplanar A B C A1 -> Coplanar A B C A2 ->
  Coplanar A B C B1 -> Coplanar A B C B2 ->
  exists I, collinear A1 A2 I /\ collinear B1 B2 I.

Definition legendre_s_parallel_postulate :=
  exists A B C,
    ~ collinear A B C /\ acute A B C /\
    forall T,
      insideAngle T A B C ->
      exists X Y, onRay B A X /\ onRay B C Y /\ betweenNonStrict X T Y.

(** There exists a point and a line such that
    there is only one parallel to this line going through this point. *)

Definition existential_playfair_s_postulate :=
  exists A1 A2 P, ~ collinear A1 A2 P /\
             (forall B1 B2 C1 C2,
                parallel A1 A2 B1 B2 -> collinear P B1 B2 ->
                parallel A1 A2 C1 C2 -> collinear P C1 C2 ->
                collinear C1 B1 B2 /\ collinear C2 B1 B2).

End Euclid_def.