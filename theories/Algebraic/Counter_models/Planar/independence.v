Section Axioms.

Variable Point : Type.

Variable betweenNonStrict : Point -> Point -> Point -> Prop.

Variable congruent : Point -> Point -> Point -> Point -> Prop.

Variable PA PB PC : Point.

Definition point_equality_decidabilityP :=
  forall A B : Point, A = B \/ ~ A = B.

(* This axiom was denoted by A2 in Gupta's PhD thesis. *)

Definition bet_inner_transitivityP := forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict B C D -> betweenNonStrict A B C.

(* This axiom was denoted by A4 in Gupta's PhD thesis. *)

Definition cong_pseudo_reflexivityP := forall A B, congruent A B B A.

(* This axiom was denoted by A5 in Gupta's PhD thesis. *)

Definition cong_identityP := forall A B C, congruent A B C C -> A = B.

(* This axiom was denoted by A6 in Gupta's PhD thesis. *)

Definition cong_inner_transitivityP := forall A B C D E F,
  congruent A B E F -> congruent C D E F -> congruent A B C D.

(* This axiom corresponds to part of A7 from Gupta's PhD thesis. This is
   Pasch's axiom from which the degenerate cases have been removed. *)

Definition inner_paschP := forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  A <> P -> P <> C -> B <> Q -> Q <> C ->
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B) ->
  exists X, betweenNonStrict P X B /\ betweenNonStrict Q X A.

(* This axiom corresponds to part of A7 from Gupta's PhD thesis. This is the
   axiom of symmetry of betweenness which can be derived from a degenerate
   cases of Pasch's axiom. *)

Definition bet_symmetryP := forall A B C,
  betweenNonStrict A B C -> betweenNonStrict C B A.

Definition collinear A B C :=
  betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B.

Definition Coplanar A B C D :=
  exists X, (collinear A B X /\ collinear C D X) \/
            (collinear A C X /\ collinear B D X) \/
            (collinear A D X /\ collinear B C X).

Definition parallelNonReflexive A B C D :=
  A <> B /\ C <> D /\ Coplanar A B C D /\
  ~ exists X, collinear X A B /\ collinear X C D.

Definition parallel A B C D :=
  parallelNonReflexive A B C D \/
  (A <> B /\ C <> D /\ collinear A C D /\ collinear B C D).

(* This axiom is equivalent to the previous one when assuming A0, A2, A4-A7,
   A9-A11. *)

Definition euclidP := forall A B C D P Q,
  parallel A B C D -> collinear A B P -> ~ collinear A B Q ->
  Coplanar C D P Q ->
  exists Y, collinear P Q Y /\ collinear C D Y.

(* This axiom was denoted by A9 in Gupta's PhD thesis. *)

Definition five_segmentP := forall A A' B B' C C' D D',
  congruent A B A' B' -> congruent B C B' C' -> congruent A D A' D' ->
  congruent B D B' D' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
  congruent C D C' D'.

(* This axiom was denoted by A10 in Gupta's PhD thesis. However an hypothesis
   has been added to only non-null segments to be extended. *)

Definition segment_constructionP := forall A B C D,
  exists E, betweenNonStrict A B E /\ congruent B E C D.

(* This axiom was denoted by A11 in Gupta's PhD thesis. *)

Definition lower_dimP := ~ collinear PA PB PC.

(* This axiom was denoted by A12 in Gupta's PhD thesis. *)

Definition upper_dimP := forall A B C P Q,
  P <> Q -> A <> B -> A <> C -> B <> C ->
  congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  collinear A B C.

(* This axiom was denoted by A13 in Gupta's PhD thesis. *)

Definition continuityP := forall (Xi Upsilon : Point -> Prop),
  (exists A, forall X Y, Xi X -> Upsilon Y -> betweenNonStrict A X Y) ->
  (exists B, forall X Y, Xi X -> Upsilon Y ->
               B = X \/ B = Y \/ betweenNonStrict X B Y).

End Axioms.
