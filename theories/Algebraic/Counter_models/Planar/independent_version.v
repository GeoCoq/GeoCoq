From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From mathcomp Require Import tuple fintype bigop.

Require Import GeoCoq.Algebraic.Counter_models.Planar.independence.

Class independent_Tarski_neutral (Tpoint : Type) :=
{
  betweenNonStrict :
    Tpoint -> Tpoint -> Tpoint -> Prop;
  congruent :
    Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop;
  cong_pseudo_reflexivity : cong_pseudo_reflexivityP Tpoint congruent;
  cong_inner_transitivity : cong_inner_transitivityP Tpoint congruent;
  cong_identity           : cong_identityP Tpoint congruent;
  segment_construction    :
    segment_constructionP Tpoint betweenNonStrict congruent;
  five_segment            : five_segmentP Tpoint betweenNonStrict congruent;
  inner_pasch             : inner_paschP Tpoint betweenNonStrict;
  bet_symmetry            : bet_symmetryP Tpoint betweenNonStrict;
  bet_inner_transitivity  : bet_inner_transitivityP Tpoint betweenNonStrict
}.

Class independent_Tarski_2D {Tpoint : Type}
  (IT : independent_Tarski_neutral Tpoint) :=
{
  PA : Tpoint;
  PB : Tpoint;
  PC : Tpoint;
  lower_dim : lower_dimP Tpoint betweenNonStrict PA PB PC;
  upper_dim : upper_dimP Tpoint betweenNonStrict congruent
}.

Class independent_Tarski_euclidean {Tpoint : Type}
  (IT : independent_Tarski_neutral Tpoint) :=
{
  euclid : euclidP Tpoint betweenNonStrict
}.

Class Eq_stability {Tpoint : Type}
  (IT : independent_Tarski_neutral Tpoint) :=
{
  point_equality_stability : (* Model given by Beeson *)
    forall (A B : Tpoint), ~ ~ A = B -> A = B
}.

Class Eq_decidability {Tpoint : Type}
  (IT : independent_Tarski_neutral Tpoint) :=
{
  point_equality_decidability : (* Model given by Beeson *)
    forall (A B : Tpoint), A = B \/ A <> B
}.
