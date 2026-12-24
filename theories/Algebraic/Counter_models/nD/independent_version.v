From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat.
From mathcomp Require Import tuple fintype bigop.

Require Import GeoCoq.Algebraic.Counter_models.nD.independence.

Class predicates :=
{
  Tpoint : Type;
  betweenNonStrict : Tpoint -> Tpoint -> Tpoint -> Prop;
  congruent : Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop
}.

Class independent_Tarski_neutral (Pred : predicates) :=
{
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

Class dimension :=
{
  n : nat
}.

#[global] Instance incr (Dim : dimension) : dimension := {| n := n.+1 |}.

Class independent_Tarski_nD
  (Pred : predicates) (ITn : independent_Tarski_neutral Pred)
  (Dim : dimension) :=
{
  O : Tpoint;
  I : Tpoint;
  basis : n.-tuple Tpoint;
  lower_dim : lower_dimP Tpoint betweenNonStrict congruent n O I basis;
  upper_dim : upper_dimP Tpoint betweenNonStrict congruent n O I basis
}.

Class independent_Tarski_euclidean
  (Pred : predicates) (ITn : independent_Tarski_neutral Pred) :=
{
  euclid : euclidP Tpoint betweenNonStrict congruent
}.

Class Eq_stability
  (Pred : predicates) (ITn : independent_Tarski_neutral Pred) :=
{
  point_equality_stability : (* Model given by Beeson *)
    forall (A B : Tpoint), ~ ~ A = B -> A = B
}.

Class Eq_decidability
  (Pred : predicates) (ITn : independent_Tarski_neutral Pred) :=
{
  point_equality_decidability : (* Model given by Beeson *)
    forall (A B : Tpoint), A = B \/ A <> B
}.