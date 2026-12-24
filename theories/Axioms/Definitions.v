Require Export GeoCoq.Axioms.tarski_axioms.

(** In GeoCoq, the names of the predicates follow the conventions of the
    ADG-Lib signature of the ADG foundation:
    https://github.com/ADG-Foundation/ADG-Lib/blob/main/Documentation/Signature/onlypoints.rst
    The names are written in camel case with complete words (collinear,
    congruent, betweenNonStrict, oppositeSides, ...), the arguments are in the
    same order as in ADG-Lib, and the suffixes Strict, NonStrict and Ndg
    (non degenerate) distinguish the variants of a notion, for instance between
    (strict) and betweenNonStrict, parallel and parallelNonReflexive, or
    parallelogram and parallelogramNdg. When ADG-Lib states that the points are
    distinct (rectangle, square), the definition includes this condition.
    Predicates that do not appear in ADG-Lib keep their GeoCoq names. *)

Section Definitions.

Context {Tn : Tarski_neutral}.

(** Definition 2.10. Outer five-segment configuration (used in the
    five-segment axiom): B is between A and C, B' between A' and C', and the
    corresponding segments are congruent. *)

Definition OFSC A B C D A' B' C' D' :=
  betweenNonStrict A B C /\ betweenNonStrict A' B' C' /\
  congruent A B A' B' /\ congruent B C B' C' /\
  congruent A D A' D' /\ congruent B D B' D'.

(** Definition 3.8. The four points A1, A2, A3, A4 lie in this order on a
    line. *)

Definition Bet_4 A1 A2 A3 A4 :=
   betweenNonStrict A1 A2 A3 /\ betweenNonStrict A2 A3 A4 /\
   betweenNonStrict A1 A3 A4 /\ betweenNonStrict A1 A2 A4.

(** Definition 4.1. Inner five-segment configuration: B is between A and C,
    B' between A' and C', and the corresponding segments are congruent. *)

Definition IFSC A B C D A' B' C' D' :=
   betweenNonStrict A B C /\ betweenNonStrict A' B' C' /\
   congruent A C A' C' /\ congruent B C B' C' /\
   congruent A D A' D' /\ congruent C D C' D'.

(** Definition 4.4. *)

Definition congruentTriangles A B C A' B' C' :=
  congruent A B A' B' /\ congruent A C A' C' /\ congruent B C B' C'.

(** All the segments joining the points P1..P4 are congruent to the
    corresponding segments joining Q1..Q4. *)

Definition Cong_4 P1 P2 P3 P4 Q1 Q2 Q3 Q4 :=
  congruent P1 P2 Q1 Q2 /\ congruent P1 P3 Q1 Q3 /\ congruent P1 P4 Q1 Q4 /\
  congruent P2 P3 Q2 Q3 /\ congruent P2 P4 Q2 Q4 /\ congruent P3 P4 Q3 Q4.

(** All the segments joining the points P1..P5 are congruent to the
    corresponding segments joining Q1..Q5. *)

Definition Cong_5 P1 P2 P3 P4 P5 Q1 Q2 Q3 Q4 Q5 :=
  congruent P1 P2 Q1 Q2 /\ congruent P1 P3 Q1 Q3 /\
  congruent P1 P4 Q1 Q4 /\ congruent P1 P5 Q1 Q5 /\
  congruent P2 P3 Q2 Q3 /\ congruent P2 P4 Q2 Q4 /\ congruent P2 P5 Q2 Q5 /\
  congruent P3 P4 Q3 Q4 /\ congruent P3 P5 Q3 Q5 /\ congruent P4 P5 Q4 Q5.

(** Definition 4.10. *)

Definition collinear A B C :=
  betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B.

(** Definition 4.15. Five-segment configuration with A, B and C collinear. *)

Definition FSC A B C D A' B' C' D' :=
  collinear A B C /\ congruentTriangles A B C A' B' C' /\
  congruent A D A' D' /\ congruent B D B' D'.

(** Definition 5.4. AB <= CD: there is a point E on the segment CD such that
    AB is congruent to CE. *)

Definition lessEqual A B C D :=
  exists E, betweenNonStrict C E D /\ congruent A B C E.

Definition greaterEqual A B C D := lessEqual C D A B.

(** Definition 5.14. *)

Definition lessThan A B C D := lessEqual A B C D /\ ~ congruent A B C D.

Definition greaterThan A B C D := lessThan C D A B.

(** Definition 6.1. B lies on the half-line from P through A (A and B are
    different from P). *)

Definition onRay P A B :=
  A <> P /\ B <> P /\ (betweenNonStrict P A B \/ betweenNonStrict P B A).

(** Definition 6.22. X is the intersection point of the distinct lines A1A2
    and B1B2. *)

Definition Inter A1 A2 B1 B2 X :=
  B1 <> B2 /\ (exists P, collinear P B1 B2 /\ ~ collinear P A1 A2) /\
  collinear A1 A2 X /\ collinear B1 B2 X.

(** Definition 7.1. *)

Definition midpoint M A B := betweenNonStrict A M B /\ congruent A M M B.

(** Definition 8.1. The angle ABC is right: A is at the same distance from C
    and from the symmetric C' of C with respect to B. *)

Definition rightAngle A B C := exists C', midpoint B C C' /\ congruent A C A C'.

(** Definition 8.11. The lines AB and CD are perpendicular at X. *)

Definition perpendicularAt X A B C D :=
  A <> B /\ C <> D /\ collinear X A B /\ collinear X C D /\
  forall U V, collinear U A B -> collinear V C D -> rightAngle U X V.

(** Definition 8.11. The lines AB and CD are perpendicular. *)

Definition perpendicular A B C D := exists X, perpendicularAt X A B C D.

(** Definition 9.1. P and Q are strictly on opposite sides of the line AB. *)

Definition oppositeSides A B P Q :=
  ~ collinear P A B /\ ~ collinear Q A B /\
  exists T, collinear T A B /\ betweenNonStrict P T Q.

(** Definition 9.7. P and Q are strictly on the same side of the line AB. *)

Definition sameSide A B P Q :=
  exists R, oppositeSides A B P R /\ oppositeSides A B Q R.

(** Satz 9.33. A, B, C and D are coplanar: for one of the three ways to pair
    the points, the two lines (or points) have a common point X. *)

Definition Coplanar A B C D :=
  exists X, (collinear A B X /\ collinear C D X) \/
            (collinear A C X /\ collinear B D X) \/
            (collinear A D X /\ collinear B C X).

(** Definition 9.37. P and Q are strictly on opposite sides of the plane
    ABC. *)

Definition TSP A B C P Q :=
  ~ Coplanar A B C P /\ ~ Coplanar A B C Q /\
  (exists T, Coplanar A B C T /\ betweenNonStrict P T Q).

(** Definition 9.40. P and Q are strictly on the same side of the plane ABC. *)

Definition OSP A B C P Q :=
  exists R, TSP A B C P R /\ TSP A B C Q R.

(** Definition 10.3. P' is the image of P by the reflection about the line
    AB (meaningful when A <> B). *)

Definition reflectionStrict P' P A B :=
  (exists X, midpoint X P P' /\ collinear A B X) /\
  (perpendicular A B P P' \/ P = P').

(** P' is the image of P by the reflection about the line AB if A <> B, and
    by the reflection about the point A if A = B. *)

Definition reflection P' P A B :=
 (A <> B /\ reflectionStrict P' P A B) \/ (A = B /\ midpoint A P P').

(** P' is the image of P by the reflection about the line AB, M being the
    midpoint of P and P'. *)

Definition ReflectL_at M P' P A B :=
  (midpoint M P P' /\ collinear A B M) /\ (perpendicular A B P P' \/ P = P').

(** Same as reflection, M being the midpoint of P and P'. *)

Definition Reflect_at M P' P A B :=
 (A <> B /\ ReflectL_at M P' P A B) \/ (A = B /\ A = M /\ midpoint M P P').

(** Definition 11.2. The angles ABC and DEF are congruent: the sides are
    extended by congruent segments so that two congruent triangles appear. *)

Definition congruentAngles A B C D E F :=
  A <> B /\ C <> B /\ D <> E /\ F <> E /\
  exists A', exists C', exists D', exists F',
  betweenNonStrict B A A' /\ congruent A A' E D /\
  betweenNonStrict B C C' /\ congruent C C' E F /\
  betweenNonStrict E D D' /\ congruent D D' B A /\
  betweenNonStrict E F F' /\ congruent F F' B C /\
  congruent A' C' D' F'.

(** Definition 11.23. P is inside the angle ABC (or on one of its sides). *)

Definition insideAngle P A B C :=
  A <> B /\ C <> B /\ P <> B /\
  exists X, betweenNonStrict A X C /\ (X = B \/ onRay B X P).

(** Definition 11.27. The angle ABC is smaller than or congruent to the
    angle DEF. *)

Definition lessEqualAngles A B C D E F :=
  exists P, insideAngle P D E F /\ congruentAngles A B C D E P.

Definition greaterEqualAngles A B C D E F := lessEqualAngles D E F A B C.

(** Definition 11.38. The angle ABC is strictly smaller than the angle DEF. *)

Definition lessThanAngles A B C D E F :=
  lessEqualAngles A B C D E F /\ ~ congruentAngles A B C D E F.

Definition greaterThanAngles A B C D E F := lessThanAngles D E F A B C.

(** Definition 11.39. The angle ABC is acute: it is smaller than a right
    angle. *)

Definition acute A B C :=
  exists A' B' C', rightAngle A' B' C' /\ lessThanAngles A B C A' B' C'.

(** Definition 11.39. The angle ABC is obtuse: it is greater than a right
    angle. *)

Definition obtuse A B C :=
  exists A' B' C', rightAngle A' B' C' /\ lessThanAngles A' B' C' A B C.

(** Definition 11.59. The line UV is orthogonal to the plane ABC at X. *)

Definition Orth_at X A B C U V :=
  ~ collinear A B C /\ U <> V /\ Coplanar A B C X /\ collinear U V X /\
  forall P Q, Coplanar A B C P -> collinear U V Q -> rightAngle P X Q.

(** The line UV is orthogonal to the plane ABC. *)

Definition Orth A B C U V := exists X, Orth_at X A B C U V.

(** Definition 12.2. The lines AB and CD are strictly parallel: they are
    coplanar and have no common point. *)

Definition parallelNonReflexive A B C D :=
  Coplanar A B C D /\ ~ exists X, collinear X A B /\ collinear X C D.

(** Definition 12.3. The lines AB and CD are parallel: strictly parallel or
    equal (with A <> B and C <> D). *)

Definition parallel A B C D :=
  parallelNonReflexive A B C D \/
  (A <> B /\ C <> D /\ collinear A C D /\ collinear B C D).

(** Definition 13.4. l is a length, that is, the class of the segments
    congruent to a given segment. *)

Definition Q_Cong l := exists A B, forall X Y, congruent A B X Y <-> l X Y.

(** l is the length of the segment AB. *)

Definition Len A B l := Q_Cong l /\ l A B.

(** l is the null length. *)

Definition Q_Cong_Null l := Q_Cong l /\ exists A, l A A.

(** Equality of lengths. *)

Definition EqL (l1 l2 : Tpoint -> Tpoint -> Prop) :=
  forall A B, l1 A B <-> l2 A B.

(** a is an angle, that is, the class of the (non degenerate) angles
    congruent to a given angle. *)

Definition Q_CongA a :=
  exists A B C,
    A <> B /\ C <> B /\ forall X Y Z, congruentAngles A B C X Y Z <-> a X Y Z.

(** a is the angle ABC. *)

Definition Ang A B C a := Q_CongA a /\ a A B C.

(** a is the flat angle. *)

Definition Ang_Flat a :=
  Q_CongA a /\ forall A B C, a A B C -> betweenNonStrict A B C.

(** Equality of angles. *)

Definition EqA (a1 a2 : Tpoint -> Tpoint -> Tpoint -> Prop) :=
  forall A B C, a1 A B C <-> a2 A B C.

(** Definition 13.9. The lines AB and CD have a common perpendicular through
    P. *)

Definition perpendicular2 A B C D P :=
  exists X Y, collinear P X Y /\ perpendicular X Y A B /\ perpendicular X Y C D.

(** a is an acute angle. *)

Definition Q_CongA_Acute a :=
  exists A B C,
    acute A B C /\ forall X Y Z, congruentAngles A B C X Y Z <-> a X Y Z.

(** a is the acute angle ABC. *)

Definition Ang_Acute A B C a := Q_CongA_Acute a /\ a A B C.

(** a is a non null angle. *)

Definition Q_CongA_nNull a :=
  Q_CongA a /\ forall A B C, a A B C -> ~ onRay B A C.

(** a is a non flat angle. *)

Definition Q_CongA_nFlat a :=
  Q_CongA a /\ forall A B C, a A B C -> ~ betweenNonStrict A B C.

(** a is the null angle. *)

Definition Q_CongA_Null a := Q_CongA a /\ forall A B C, a A B C -> onRay B A C.

(** a is the null angle, seen as an acute angle. *)

Definition Q_CongA_Null_Acute a :=
  Q_CongA_Acute a /\ forall A B C, a A B C -> onRay B A C.

(** The acute angle a is null. *)

Definition is_null_anga' a :=
  Q_CongA_Acute a /\ exists A B C, a A B C /\ onRay B A C.

(** a is a non null acute angle. *)

Definition Q_CongA_nNull_Acute a :=
  Q_CongA_Acute a /\ forall A B C, a A B C -> ~ onRay B A C.

(** lb = lc * cos(a): there is a right triangle ABC, with the right angle at
    B, such that lb is the length of AB, lc the length of AC and a the angle
    BAC. *)

Definition Lcos lb lc a :=
  Q_Cong lb /\ Q_Cong lc /\ Q_CongA_Acute a /\
  (exists A B C, (rightAngle C B A /\ lb A B /\ lc A C /\ a B A C)).

(** la * cos(a) = lb * cos(b). *)

Definition Eq_Lcos la a lb b := exists lp, Lcos lp la a /\ Lcos lp lb b.

(** lp = l * cos(a) * cos(b). *)

Definition Lcos2 lp l a b := exists la, Lcos la l a /\ Lcos lp la b.

(** l1 * cos(a) * cos(b) = l2 * cos(c) * cos(d). *)

Definition Eq_Lcos2 l1 a b l2 c d :=
  exists lp, Lcos2 lp l1 a b /\ Lcos2 lp l2 c d.

(** lp = l * cos(a) * cos(b) * cos(c). *)

Definition Lcos3 lp l a b c :=
  exists la lab, Lcos la l a /\ Lcos lab la b /\ Lcos lp lab c.

(** l1 * cos(a) * cos(b) * cos(c) = l2 * cos(d) * cos(e) * cos(f). *)

Definition Eq_Lcos3 l1 a b c l2 d e f :=
  exists lp, Lcos3 lp l1 a b c /\ Lcos3 lp l2 d e f.

(** Definition 14.1. A, B and C are on the line OE (O <> E), the line on
    which arithmetic is defined. *)

Definition Ar1 O E A B C :=
  O <> E /\ collinear O E A /\ collinear O E B /\ collinear O E C.

(** A, B and C are on the line OE, and E' is not on this line. *)

Definition Ar2 O E E' A B C :=
  ~ collinear O E E' /\ collinear O E A /\ collinear O E B /\ collinear O E C.

(** Definition 14.2. The line AB is parallel to the line CD, or C = D (used
    to build parallel projections). *)

Definition Pj A B C D := parallel A B C D \/ C = D.

(** Definition 14.3. C = A + B, the sum being defined on the line OE with
    the help of E' (Hilbert's construction). *)

Definition Sum O E E' A B C :=
  Ar2 O E E' A B C /\
  exists A' C', Pj E E' A  A' /\ collinear O E' A' /\
                Pj O E  A' C' /\ Pj O E' B  C' /\ Pj E' E C' C.

(** Q is the projection of P on the line AB along the direction of the line
    XY. *)

Definition Proj P Q A B X Y :=
  A <> B /\ X <> Y /\ ~ parallel A B X Y /\
  collinear A B Q /\ (parallel P Q X Y \/ P = Q).

(** A' is the image of the point A of the axis OE on the axis OE', by the
    projection parallel to EE'. This transfer between the two axes of the
    grid OEE' is the basic step of the constructions of the sum and of the
    product (see [axisTransfer_char] in Ch14_sum). *)

Definition axisTransfer O E E' A A' := Proj A A' O E' E E'.

(** C = A + B, defined using projections. *)

Definition Sump O E E' A B C :=
 collinear O E A /\ collinear O E B /\
 exists A' C' P', Proj A A' O E' E E' /\ parallel O E A' P' /\
                  Proj B C' A' P' O E' /\ Proj C' C O E E E'.

(** Definition 14.4. C = A * B, the product being defined on the line OE
    with unit OE, with the help of E'. *)

Definition Prod O E E' A B C :=
  Ar2 O E E' A B C /\
  exists B', Pj E E' B B' /\ collinear O E' B' /\ Pj E' A B' C.

(** C = A * B, defined using projections. *)

Definition Prodp O E E' A B C :=
  collinear O E A /\ collinear O E B /\
  exists B', Proj B B' O E' E E' /\ Proj B' C O E A E'.

(** Definition 14.8. A = - B. *)

Definition Opp O E E' A B := Sum O E E' B A O.

(** Definition 14.38. C = A - B. *)

Definition Diff O E E' A B C := exists B', Opp O E E' B B' /\ Sum O E E' A B' C.

(** S = A + B + C. *)

Definition sum3 O E E' A B C S :=
  exists AB, Sum O E E' A B AB /\ Sum O E E' AB C S.

(** S = A + B + C + D. *)

Definition Sum4 O E E' A B C D S :=
  exists ABC, sum3 O E E' A B C ABC /\ Sum O E E' ABC D S.

(** S = (A + B) + (C + D). *)

Definition sum22 O E E' A B C D S :=
  exists AB CD, Sum O E E' A B AB /\ Sum O E E' C D CD /\ Sum O E E' AB CD S.

(** A, B, C and D are on the line OE, and E' is not on this line. *)

Definition Ar2_4 O E E' A B C D :=
  ~ collinear O E E' /\
  collinear O E A /\ collinear O E B /\ collinear O E C /\ collinear O E D.

(** Definition 14.34. A is positive: it is on the half-line OE. *)

Definition Ps O E A := onRay O A E.

(** A is negative: O is between A and E. *)

Definition Ng O E A := A <> O /\ E <> O /\ betweenNonStrict A O E .

(** Definition 14.38. A < B. *)

Definition LtP O E E' A B := exists D, Diff O E E' B A D /\ Ps O E D.

(** A <= B. *)

Definition LeP O E E' A B := LtP O E E' A B \/ A = B.

(** L is the length of the segment AB, seen as a non negative point of the
    line OE. *)

Definition Length O E E' A B L :=
 O <> E /\ collinear O E L /\ LeP O E E' O L /\ congruent O L A B.

(** Definition 15.1. Total version of Length, also defined when O = E. *)

Definition Is_length O E E' A B L := Length O E E' A B L \/ (O = E /\ O = L).

(** Total version of Sum: C = O when the sum is not defined. *)

Definition Sumg O E E' A B C :=
  Sum O E E' A B C \/ (~ Ar2 O E E' A B B /\ C = O).

(** Total version of Prod: C = O when the product is not defined. *)

Definition Prodg O E E' A B C :=
  Prod O E E' A B C \/ (~ Ar2 O E E' A B B /\ C = O).

(** C^2 = A^2 + B^2 (Pythagoras' relation). *)

Definition PythRel O E E' A B C :=
  Ar2 O E E' A B C /\
  ((O = B /\ (A = C \/ Opp O E E' A C)) \/
   exists B', perpendicular O B' O B /\
              congruent O B' O B /\ congruent O C A B').

(** A and B have the same sign. *)

Definition SignEq O E A B := Ps O E A /\ Ps O E B \/ Ng O E A /\ Ng O E B.

(** A < B: B = A + D for some positive D. *)

Definition LtPs O E E' A B := exists D, Ps O E D /\ Sum O E E' A D B.

(** Definition 16.1. *)
(** We skip the case of dimension 1. *)

Definition Cs O E S U1 U2 :=
   O <> E /\ congruent O E S U1 /\ congruent O E S U2 /\ rightAngle U1 S U2.

(** Q is the orthogonal projection of P on the line AB. *)

Definition Projp P Q A B :=
  A <> B /\
  ((collinear A B Q /\ perpendicular A B P Q) \/ (collinear A B P /\ P = Q)).

(** Definition 16.5. *)
(** P is of coordinates (X,Y) in the grid SU1U2 using unit length OE. *)

Definition Cd O E S U1 U2 P X Y :=
  Cs O E S U1 U2 /\ Coplanar P S U1 U2 /\
  (exists PX, Projp P PX S U1 /\ congruentTriangles O E X S U1 PX) /\
  (exists PY, Projp P PY S U2 /\ congruentTriangles O E Y S U2 PY).

(** Strict betweenness *)

Definition between A B C : Prop := betweenNonStrict A B C /\ A <> B /\ B <> C.

(** Definition of the sum of segments.
    sumSegments A B C D E F means that AB + CD = EF. *)

Definition sumSegments A B C D E F := exists P Q R,
  betweenNonStrict P Q R /\
  congruent P Q A B /\ congruent Q R C D /\ congruent P R E F.

(** PQ is the perpendicular bisector of segment AB *)

Definition perpendicularBisector P Q A B := reflectionStrict A B P Q /\ A <> B.

(** Alternative definition: PQ is perpendicular to AB at the midpoint of AB. *)

Definition Perp_bisect_bis P Q A B :=
  exists I, perpendicularAt I P Q A B /\ midpoint I A B.

(** P is equidistant from A and B, i.e. P is on the perpendicular bisector
    of AB. *)

Definition Is_on_perp_bisect P A B := congruent A P P B.

(** Definition of the sum of angles.
    sumAngles A B C D E F G H I means that ABC + DEF = GHI. *)

Definition sumAngles A B C D E F G H I :=
  exists J, congruentAngles C B J D E F /\ ~ sameSide B C A J /\
            Coplanar A B C J /\ congruentAngles A B J G H I.

(** The SAMS predicate describes the fact that the sum of the two angles is
    "at most straight" *)

Definition sumAnglesLessThanStraightAngle A B C D E F :=
  A <> B /\ (onRay E D F \/ ~ betweenNonStrict A B C) /\
  exists J, congruentAngles C B J D E F /\ ~ sameSide B C A J /\
            ~ oppositeSides A B C J /\ Coplanar A B C J.

(** sumAnglesProper A B C D E F G H I means that the sum of the angles ABC and
    DEF does not exceed a straight angle, and that this sum is GHI.
    This is the sum of angles in the usual sense: without the SAMS condition,
    sumAngles also holds when ABC + DEF exceeds a straight angle (GHI is then
    the angle 360 - (ABC + DEF)). *)

Definition sumAnglesProper A B C D E F G H I :=
  sumAnglesLessThanStraightAngle A B C D E F /\ sumAngles A B C D E F G H I.

(** Supplementary angles *)

Definition supplementary A B C D E F :=
  A <> B /\ exists A', betweenNonStrict A B A' /\ congruentAngles D E F C B A'.

(** Definition of the sum of the interior angles of a triangle.
    sumAnglesTriangleCongruent A B C D E F means that the sum of the angles
    of the triangle ABC is equal to the angle DEF *)

Definition sumAnglesTriangleCongruent A B C D E F :=
  exists G H I, sumAngles A B C B C A G H I /\ sumAngles G H I C A B D E F.

(** The difference between a straight angle and the sum of the angles of
    the triangle ABC. It is a non-oriented angle, so we can't discriminate
    between positive and negative difference *)

Definition sumAnglesDefect A B C D E F := exists G H I,
  sumAnglesTriangleCongruent A B C G H I /\ supplementary G H I D E F.

(** P is on the circle of center A going through B *)

Definition onCircle P A B := congruent A P A B.

(** P is inside or on the circle of center A going through B *)

Definition insideCircle P A B := lessEqual A P A B.

(** P is outside or on the circle of center A going through B *)

Definition outsideCircle P A B := lessEqual A B A P.

(** P is strictly inside the circle of center A going through B *)

Definition insideCircleStrict P A B := lessThan A P A B.

(** P is strictly outside the circle of center A going through B *)

Definition outsideCircleStrict P A B := lessThan A B A P.

(** The line segment AB is a diameter of the circle
    of center O going through P *)

Definition diameter A B O P :=
  betweenNonStrict A O B /\ onCircle A O P /\ onCircle B O P.

(** The circles of center A going through B and of center C going through D
    are equal. *)

Definition EqC A B C D := forall X, onCircle X A B <-> onCircle X C D.

(** The circles of center A passing through B and
                of center C passing through D intersect
                in two distinct points P and Q. *)

Definition InterCCAt A B C D P Q :=
  ~ EqC A B C D /\ P <> Q /\
  onCircle P C D /\ onCircle Q C D /\ onCircle P A B /\ onCircle Q A B.

(** The circles of center A passing through B and
                of center C passing through D
                have two distinct intersections. *)

Definition InterCC A B C D := exists P Q, InterCCAt A B C D P Q.

(** The circles of center A passing through B and
                of center C passing through D
                are tangent. *)

Definition TangentCC A B C D := exists !X, onCircle X A B /\ onCircle X C D.

(** The line AB is tangent to the circle OP *)

Definition Tangent A B O P := exists !X, collinear A B X /\ onCircle X O P.

Definition TangentAt A B O P T :=
  Tangent A B O P /\ collinear A B T /\ onCircle T O P.

(** The triangle ABC is inscribed in the circle of center O going through P:
    its vertices are on the circle and the center lies in its plane. *)

Definition inscribedTriangle A B C O P :=
  onCircle A O P /\ onCircle B O P /\ onCircle C O P /\ Coplanar A B C O.

(** The points A, B, C and D belong to a same circle *)

Definition concyclic A B C D := Coplanar A B C D /\
  exists O P, onCircle A O P /\ onCircle B O P /\
              onCircle C O P /\ onCircle D O P.

(** The points A, B, C and D are concyclic or lined up *)

Definition Concyclic_gen A B C D :=
  concyclic A B C D \/
  (collinear A B C /\ collinear A B D /\ collinear A C D /\ collinear B C D).

(** C is on the graduation based on [AB] *)
Inductive Grad : Tpoint -> Tpoint -> Tpoint -> Prop :=
  | grad_init : forall A B,
      Grad A B B
  | grad_stab : forall A B C C',
      Grad A B C ->
      betweenNonStrict A C C' -> congruent A B C C' ->
      Grad A B C'.

(** CD is smaller than some multiple of AB (Archimedes). *)

Definition Reach A B C D := exists B', Grad A B B' /\ lessEqual C D A B'.

(** There exists n such that AC = n times AB and DF = n times DE *)
Inductive Grad2 :
  Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop :=
  | grad2_init : forall A B D E,
      Grad2 A B B D E E
  | grad2_stab : forall A B C C' D E F F',
      Grad2 A B C D E F ->
      betweenNonStrict A C C' -> congruent A B C C' ->
      betweenNonStrict D F F' -> congruent D E F F' ->
      Grad2 A B C' D E F'.

(** Graduation based on the powers of 2 *)
Inductive GradExp : Tpoint -> Tpoint -> Tpoint -> Prop :=
  | gradexp_init : forall A B,
      GradExp A B B
  | gradexp_stab : forall A B C C',
      GradExp A B C ->
      betweenNonStrict A C C' -> congruent A C C C' ->
      GradExp A B C'.

Inductive GradExp2 :
  Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop :=
  | gradexp2_init : forall A B D E,
      GradExp2 A B B D E E
  | gradexp2_stab : forall A B C C' D E F F',
      GradExp2 A B C D E F ->
      betweenNonStrict A C C' -> congruent A C C C' ->
      betweenNonStrict D F F' -> congruent D F F F' ->
      GradExp2 A B C' D E F'.

(** There exists n such that the angle DEF is congruent to n times the angle
    ABC *)
Inductive GradA :
  Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop :=
  | grada_init : forall A B C D E F,
      congruentAngles A B C D E F -> GradA A B C D E F
  | grada_stab : forall A B C D E F G H I,
      GradA A B C D E F ->
      sumAnglesLessThanStraightAngle D E F A B C ->
      sumAngles D E F A B C G H I ->
      GradA A B C G H I.

(** There exists n such that the angle DEF is congruent to 2^n times the
    angle ABC *)
Inductive GradAExp :
  Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop :=
  | gradaexp_init : forall A B C D E F,
      congruentAngles A B C D E F -> GradAExp A B C D E F
  | gradaexp_stab : forall A B C D E F G H I,
      GradAExp A B C D E F ->
      sumAnglesLessThanStraightAngle D E F D E F ->
      sumAngles D E F D E F G H I ->
      GradAExp A B C G H I.

(** Parallelogram *)

(** A (possibly flat) parallelogram is a quadrilateral whose diagonals have
    the same midpoint. Characterizations in terms of the sides (plg_char,
    plgf_char, plgs__ts_par_cong) are proved in Main/Annexes/quadrilaterals.v;
    the converse for strict parallelograms (plgs_char, plg_char_sides), which
    needs the parallel postulate, is in
    Main/Annexes/quadrilaterals_inter_dec.v. *)

Definition parallelogram A B A' B' :=
  (A <> A' \/ B <> B') /\ exists M, midpoint M A A' /\ midpoint M B B'.

(** Non degenerate parallelogram: the points are not collinear. *)

Definition parallelogramNdg A B A' B' :=
  parallelogram A B A' B' /\ ~ collinear A B A'.

(** Flat parallelogram: the four points are collinear. *)

Definition parallelogramFlat A B A' B' :=
  parallelogram A B A' B' /\ collinear A B A'.

(** Rhombus *)

Definition rhombus A B C D := parallelogram A B C D /\ congruent A B B C.

(** Rectangle (as in ADG-Lib, all points are distinct: a parallelogram with
    congruent diagonals and A <> B, B <> C, which forces the four points to be
    pairwise distinct) *)

Definition rectangle A B C D :=
  parallelogram A B C D /\ congruent A C B D /\ A <> B /\ B <> C.

(** Square (all points are distinct) *)

Definition square A B C D := rectangle A B C D /\ congruent A B B C.

(** ABCD is a kite: BC = CD and DA = AB. *)

Definition kite A B C D := congruent B C C D /\ congruent D A A B.

(** ABCD is a Saccheri quadrilateral with base AD: right angles at A and D,
    AB = CD, and B and C on the same side of AD. *)

Definition saccheri A B C D :=
  rightAngle B A D /\ rightAngle A D C /\ congruent A B C D /\ sameSide A D B C.

(** ABCD is a Lambert quadrilateral: four distinct coplanar points with
    right angles at A, B and D. *)

Definition lambert A B C D :=
  A <> B /\ B <> C /\ C <> D /\ A <> D /\
  rightAngle B A D /\ rightAngle A D C /\ rightAngle A B C /\ Coplanar A B C D.

(** Vector *)

(** The vectors AB and CD are equal. *)

Definition EqV A B C D := parallelogram A B D C \/ A = B /\ C = D.

(** The sum of the vectors AB and CD is the vector EF. *)

Definition SumV A B C D E F := forall D', EqV C D B D' -> EqV A D' E F.

(** Alternative definition of the sum of vectors. *)

Definition SumV_exists A B C D E F := exists D', EqV B D' C D /\ EqV A D' E F.

(** The vectors AB and CD have the same direction. *)

Definition Same_dir A B C D :=
  A = B /\ C = D \/ exists D', onRay C D D' /\ EqV A B C D'.

(** The vectors AB and CD have opposite directions. *)

Definition Opp_dir A B C D := Same_dir A B D C.

(** The triangles ABC and A'B'C' are similar: their corresponding angles are
    congruent. *)

Definition similarTriangles A B C A' B' C' :=
  congruentAngles A B C A' B' C' /\ congruentAngles B C A B' C' A' /\
  congruentAngles C A B C' A' B'.

End Definitions.