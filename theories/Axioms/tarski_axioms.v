Require Export GeoCoq.Coinc.Utils.general_tactics.

(** This version of the axioms of Tarski is the one given in
 Wolfram Schwabhäuser, Wanda Szmielew and Alfred Tarski,
 Metamathematische Methoden in der Geometrie, Springer-Verlag, Berlin, 1983.

This axioms system is the result of a long history of axiom systems for
 geometry studied by Tarski, Schwabhäuser, Szmielew and Gupta.
*)

Class Tarski_neutral :=
{
  Tpoint           : Type;
  betweenNonStrict : Tpoint -> Tpoint -> Tpoint -> Prop;
  congruent        : Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop;
  cong_pseudo_reflexivity : forall A B,
    congruent A B B A;
  cong_inner_transitivity : forall A B C D E F,
    congruent A B C D -> congruent A B E F -> congruent C D E F;
  cong_identity           : forall A B C,
    congruent A B C C -> A = B;
  segment_construction    : forall A B C D,
    exists E, betweenNonStrict A B E /\ congruent B E C D;
  five_segment            : forall A A' B B' C C' D D',
    congruent A B A' B' -> congruent B C B' C' ->
    congruent A D A' D' -> congruent B D B' D' ->
    betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
    congruent C D C' D';
  between_identity        : forall A B,
    betweenNonStrict A B A -> A = B;
  inner_pasch             : forall A B C P Q,
    betweenNonStrict A P C -> betweenNonStrict B Q C ->
    exists X, betweenNonStrict P X B /\ betweenNonStrict Q X A
}.

Class Tarski_neutral_dec (Tn : Tarski_neutral) :=
{
  point_equality_decidability : forall A B : Tpoint,
    A = B \/ ~ A = B
}.

(** The lower 2-dimensional axiom (A8 in SST). *)
Class Tarski_lower_2D (Tn : Tarski_neutral) :=
{
  PA : Tpoint;
  PB : Tpoint;
  PC : Tpoint;
  lower_dim :
    ~ (betweenNonStrict PA PB PC \/ betweenNonStrict PB PC PA \/
       betweenNonStrict PC PA PB)
}.

Class Tarski_2D {Tn : Tarski_neutral}
                (TnEQD : Tarski_neutral_dec Tn) (TL2D : Tarski_lower_2D Tn) :=
{
  upper_dim : forall A B C P Q,
    P <> Q -> congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
    (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B)
}.

Class Tarski_3D {Tn : Tarski_neutral}
                (TnEQD : Tarski_neutral_dec Tn) (TL2D : Tarski_lower_2D Tn) :=
{
  S1 : Tpoint;
  S2 : Tpoint;
  S3 : Tpoint;
  S4 : Tpoint;
  lower_dim_3 : ~ exists X,
    (betweenNonStrict S1 S2 X \/ betweenNonStrict S2 X S1 \/
     betweenNonStrict X S1 S2) /\
    (betweenNonStrict S3 S4 X \/ betweenNonStrict S4 X S3 \/
     betweenNonStrict X S3 S4) \/
    (betweenNonStrict S1 S3 X \/ betweenNonStrict S3 X S1 \/
     betweenNonStrict X S1 S3) /\
    (betweenNonStrict S2 S4 X \/ betweenNonStrict S4 X S2 \/
     betweenNonStrict X S2 S4) \/
    (betweenNonStrict S1 S4 X \/ betweenNonStrict S4 X S1 \/
     betweenNonStrict X S1 S4) /\
    (betweenNonStrict S2 S3 X \/ betweenNonStrict S3 X S2 \/
     betweenNonStrict X S2 S3);
  upper_dim_3 : forall A B C P Q R,
    P <> Q -> Q <> R -> P <> R ->
    congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
    congruent A P A R -> congruent B P B R -> congruent C P C R ->
    (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B)
}.

Class Tarski_euclidean {Tn : Tarski_neutral}
                       (TnEQD : Tarski_neutral_dec Tn)
                       (TL2D : Tarski_lower_2D Tn) :=
{
  euclid : forall A B C D T,
    betweenNonStrict A D T -> betweenNonStrict B D C -> A <> D ->
    exists X, exists Y,
    betweenNonStrict A B X /\ betweenNonStrict A C Y /\ betweenNonStrict X T Y
}.

Class Tarski_ruler_and_compass {Tn : Tarski_neutral}
                               (TnEQD : Tarski_neutral_dec Tn)
                               (TL2D : Tarski_lower_2D Tn) :=
{
  circle_circle_continuity : forall A B C D B' D',
    congruent A B' A B -> congruent C D' C D ->
    betweenNonStrict A D' B -> betweenNonStrict C B' D ->
    exists Z, congruent A Z A B /\ congruent C Z C D
}.

Class Tarski_continuous {Tn : Tarski_neutral}
                        (TnEQD : Tarski_neutral_dec Tn)
                        (TL2D : Tarski_lower_2D Tn) :=
{
  continuity : forall (Alpha Beta : Tpoint -> Prop),
    (exists A, forall X Y, Alpha X -> Beta Y -> betweenNonStrict A X Y) ->
    (exists B, forall X Y, Alpha X -> Beta Y -> betweenNonStrict X B Y)
}.
