Require Import GeoCoq.Axioms.Definitions.

Section Continuity_Defs.

Context {Tn : Tarski_neutral}.

(** In this file, we introduce elementary continuity properties.
    These properties are different variant to assert that the intersection
    of line, segment and circles exists under some assumptions.
    Adding one of these properties as axiom to the Tarski_2D type class gives us
    a definition of ruler and compass geometry.
    The links between these properties are in file
    elementary_continuity_props.v .

    We also introduce other continuity properties.
*)


(** If there is a point P inside a circle, and Q outside then there is
    a point Z of the segment PQ which is on the circle. *)

Definition segment_circle := forall A B P Q,
  insideCircle P A B ->
  outsideCircle Q A B ->
  exists Z, betweenNonStrict P Z Q /\ onCircle Z A B.

(** Given a line UV which contains a point inside the circle, there is
   a point of line UV which is on the circle. *)

Definition one_point_line_circle := forall A B U V P,
  collinear U V P -> U <> V -> betweenNonStrict A P B ->
  exists Z, collinear U V Z /\ onCircle Z A B.

(** Given a line UV which contains a point P inside the circle, there are
  two points on line UV which belong to the circle and they are distinct if
 if P is strictly inside the circle. *)

Definition two_points_line_circle := forall A B U V P,
  collinear U V P -> U <> V -> betweenNonStrict A P B ->
  exists Z1 Z2, collinear U V Z1 /\ onCircle Z1 A B /\
                collinear U V Z2 /\ onCircle Z2 A B /\
                betweenNonStrict Z1 P Z2 /\ (P <> B -> Z1 <> Z2).

(** Given two circles (A,B) and (C,D), if there are two points of (C,D)
 one inside and one outside (A,B) then there is a point of intersection
 of the two circles. *)

Definition circle_circle := forall A B C D P Q,
  onCircle P C D ->
  onCircle Q C D ->
  insideCircle P A B ->
  outsideCircle Q A B ->
  exists Z, onCircle Z A B /\ onCircle Z C D.

(** Given two circles (A,B) and (C,D),
   if there is a point of (A,B) which is inside (C,D)
  and vice-versa, then there is a point of intersection of the two circles. *)

Definition circle_circle_bis := forall A B C D P Q,
  onCircle P C D ->
  insideCircle P A B ->
  onCircle Q A B ->
  insideCircle Q C D ->
  exists Z, onCircle Z A B /\ onCircle Z C D.

(** A simplification of the previous statement we use in our axiom system. *)

Definition circle_circle_axiom := forall A B C D B' D',
  congruent A B' A B -> congruent C D' C D ->
  betweenNonStrict A D' B -> betweenNonStrict C B' D ->
  exists Z, congruent A Z A B /\ congruent C Z C D.

(** Given two circles (A,B) and (C,D), if there are two points of (C,D)
 one inside and one outside (A,B) then there are two points of intersection
 of the two circles.
 They are distinct if the inside and outside properties are strict. *)

Definition circle_circle_two := forall A B C D P Q,
  onCircle P C D ->
  onCircle Q C D ->
  insideCircle P A B ->
  outsideCircle Q A B ->
  exists Z1 Z2,
    onCircle Z1 A B /\ onCircle Z1 C D /\
    onCircle Z2 A B /\ onCircle Z2 C D /\
    (insideCircleStrict P A B -> outsideCircleStrict Q A B -> Z1<>Z2).

(** Proposition 22 from Euclid's Elements, Book I:
 "Out of three straight lines, which are equal to three given straight lines,
 to construct a triangle: thus it is necessary that two of the straight lines
 taken together in any manner should be greater than the remaining one."
*)

Definition euclid_s_prop_1_22 := forall A B C D E F A' B' C' D' E' F',
  sumSegments A B C D E' F' -> sumSegments A B E F C' D' ->
  sumSegments C D E F A' B' ->
  lessEqual E F E' F' -> lessEqual C D C' D' -> lessEqual A B A' B' ->
  exists P Q R, congruent P Q A B /\ congruent P R C D /\ congruent Q R E F.

(*
Definition weak_cantor_s_axiom := forall (A B:nat -> Tpoint),
  (forall n, Bet (A n) (A (S n)) (B (S n)) /\ Bet (A (S n)) (B (S n)) (B n) /\
             A (S n) <> B (S n)) ->
  exists X, forall n, betweenNonStrict (A n) X (B n).
*)

(** Nested A B describes the fact that the sequences A and B form the end points
 of nested non-degenerate segments *)

Definition Nested (A B:nat -> Tpoint -> Prop) :=
  (forall n, exists An Bn, A n An /\ B n Bn) /\
  forall n An Am Bm Bn,
    A n An -> A (S n) Am -> B (S n) Bm -> B n Bn ->
    betweenNonStrict An Am Bm /\ betweenNonStrict Am Bm Bn /\ Am <> Bm.

Definition cantor_s_axiom := forall A B, Nested A B ->
  exists X, forall n An Bn, A n An -> B n Bn -> betweenNonStrict An X Bn.

Definition dedekind_s_axiom := forall (Alpha Beta : Tpoint -> Prop),
  (exists A, forall X Y, Alpha X -> Beta Y -> betweenNonStrict A X Y) ->
  (exists B, forall X Y, Alpha X -> Beta Y -> betweenNonStrict X B Y).

Definition dedekind_variant := forall (Alpha Beta : Tpoint -> Prop) A C,
  Alpha A -> Beta C -> (forall P, onRay A P C -> Alpha P \/ Beta P) ->
  (forall X Y, Alpha X -> Beta Y -> betweenNonStrict A X Y /\ X <> Y) ->
  (exists B, forall X Y, Alpha X -> Beta Y -> betweenNonStrict X B Y).

(** First-order formula *)

Inductive FOF : Prop -> Prop :=
| eq_fof : forall A B:Tpoint, FOF (A = B)
| bet_fof : forall A B C, FOF (betweenNonStrict A B C)
| cong_fof : forall A B C D, FOF (congruent A B C D)
| not_fof : forall P, FOF P -> FOF (~ P)
| and_fof : forall P Q, FOF P -> FOF Q -> FOF (P /\ Q)
| or_fof : forall P Q, FOF P -> FOF Q -> FOF (P \/ Q)
| implies_fof : forall P Q, FOF P -> FOF Q -> FOF (P -> Q)
| forall_fof : forall P, (forall (A:Tpoint), FOF (P A)) -> FOF (forall A, P A)
| exists_fof : forall P, (forall (A:Tpoint), FOF (P A)) -> FOF (exists A, P A).

Definition first_order_dedekind := forall Alpha Beta,
  (forall X, FOF (Alpha X)) -> (forall Y, FOF (Beta Y)) ->
  (exists A, forall X Y, Alpha X -> Beta Y -> betweenNonStrict A X Y) ->
  (exists B, forall X Y, Alpha X -> Beta Y -> betweenNonStrict X B Y).

Definition archimedes_axiom := forall A B C D, A <> B -> Reach A B C D.

Definition aristotle_s_axiom := forall P Q A B C,
  ~ collinear A B C -> acute A B C ->
  exists X Y, onRay B A X /\ onRay B C Y /\
              rightAngle B X Y /\ lessThan P Q X Y.

Definition greenberg_s_axiom := forall P Q R A B C,
  ~ collinear A B C ->
  acute A B C -> Q <> R -> rightAngle P Q R ->
  exists S, lessThanAngles P S Q A B C /\ onRay Q S R.

End Continuity_Defs.

Section Completeness.

Context {Tn : Tarski_neutral}.

(** These are formalizations of Hilbert's axiom of completeness:
    "To a system of points, straight lines, and planes, it is impossible to add
    other elements in such a manner that the system thus generalized shall
    form a new geometry obeying all of the five groups of axioms.
    In other words, the elements of geometry form a system which is not
    susceptible of extension, if we regard the five groups of axioms as valid."
    Our formalizations only work respectively for 2 and 3-dimensional spaces:
    it assumes the extension to be respectively 2 and 3-dimensional because
    we have not defined the fact for two spaces to have the same dimension.
*)

Definition inj {T1 T2:Type} (f:T1->T2) := forall A B, f A = f B -> A = B.

Definition pres_bet {Tm: Tarski_neutral}
                    (f : @Tpoint Tn -> @Tpoint Tm) := forall A B C,
  betweenNonStrict A B C -> betweenNonStrict (f A) (f B) (f C).

Definition pres_cong {Tm: Tarski_neutral}
                     (f : @Tpoint Tn -> @Tpoint Tm) := forall A B C D,
  congruent A B C D -> congruent (f A) (f B) (f C) (f D).

Definition extension {Tm: Tarski_neutral} f :=
  inj f /\ pres_bet f /\ pres_cong f.

Definition completeness_for_planes :=
  forall (Tm: Tarski_neutral)
         (Tm2 : Tarski_neutral_dec Tm)
         (Tm3 : Tarski_lower_2D Tm)
         (M : Tarski_2D Tm2 Tm3)
         (f : @Tpoint Tn -> @Tpoint Tm),
    @archimedes_axiom Tm -> extension f -> forall A, exists B, f B = A.

Definition completeness_for_3d_spaces :=
  forall (Tm: Tarski_neutral)
         (Tm2 : Tarski_neutral_dec Tm)
         (Tm3 : Tarski_lower_2D Tm)
         (M : Tarski_3D Tm2 Tm3)
         (f : @Tpoint Tn -> @Tpoint Tm),
    @archimedes_axiom Tm -> extension f -> forall A, exists B, f B = A.

(** This is a formalization of Hilbert's axiom of line completeness:
    "An extension of a set of points on a line with its order and congruence
    relations that would preserve the relations existing among the original
    elements as well as the fundamental properties of line order and
    congruence [of Archimedean neutral geometry] is impossible."
*)

Definition inj_line {T:Type} (f:Tpoint->T) P Q := forall A B,
  collinear P Q A -> collinear P Q B -> f A = f B -> A = B.

Definition pres_bet_line {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q := forall A B C,
    collinear P Q A -> collinear P Q B -> collinear P Q C ->
    betweenNonStrict A B C -> betweenNonStrict (f A) (f B) (f C).

Definition pres_cong_line {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q := forall A B C D,
  collinear P Q A -> collinear P Q B -> collinear P Q C -> collinear P Q D ->
  congruent A B C D -> congruent (f A) (f B) (f C) (f D).

Definition line_extension {Tm: Tarski_neutral} f P Q :=
  P <> Q /\ inj_line f P Q /\ pres_bet_line f P Q /\ pres_cong_line f P Q.

Definition line_completeness := forall (Tm: Tarski_neutral)
  (Tm2 : Tarski_neutral_dec Tm)
  (Tm3 : Tarski_lower_2D Tm)
  P Q
  (f : @Tpoint Tn -> @Tpoint Tm),
  @archimedes_axiom Tm ->
  line_extension f P Q ->
  forall A, collinear (f P) (f Q) A -> exists B, collinear P Q B /\ f B = A.

End Completeness.