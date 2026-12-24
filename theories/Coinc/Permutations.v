Require Import GeoCoq.Coinc.Utils.arity.
Require Import GeoCoq.Coinc.tactics_axioms.

Section Permutations.

Context {Ar  : Arity}
        {COP : Coinc_predicates Ar}
        {COT : Coinc_theory Ar COP}.

Lemma PermWdOK :
  forall (cp1 cp2 : cartesianPower COINCpoint (S (S n))),
  app wd cp1 ->
  Permutation.Permutation (CPToList cp1) (CPToList cp2) ->
  app wd cp2.
Proof.
intros cp1 cp2 Happ HPerm.
apply PermOK with cp1; [| |exact Happ|exact HPerm]; clear cp1 cp2 Happ HPerm.
- intros A X Happ.
  apply app_n_1_app with A X; [|apply consTailCPAbl|apply consTailCPLast].
  apply wd_perm_1, app_app_1_n with (consHeadCP A X);
    [exact Happ|reflexivity|apply consHeadCPTl].
- intros A B X Happ.
  apply app_2_n_app_default with B A X X; [|easy|..].
  + apply wd_perm_2, app_app_2_n_default with X (consHeadCP A (consHeadCP B X)).
    * exact Happ.
    * reflexivity.
    * rewrite consHeadCPTl, consHeadCPHd; reflexivity.
    * rewrite consHeadCPTl; apply consTailCPTlD.
  + rewrite consHeadCPTl, consHeadCPHd; reflexivity.
  + rewrite consHeadCPTl; apply consTailCPTlD.
Qed.

Lemma PermCoincOK :
  forall (cp1 cp2 : cartesianPower COINCpoint (S (S (S n)))),
  app coinc cp1 ->
  Permutation.Permutation (CPToList cp1) (CPToList cp2) ->
  app coinc cp2.
Proof.
intros cp1 cp2 Happ HPerm.
apply PermOK with cp1; [| |exact Happ|exact HPerm]; clear cp1 cp2 Happ HPerm.
- intros A X Happ.
  apply app_n_1_app with A X; [|apply consTailCPAbl|apply consTailCPLast].
  apply coinc_perm_1, app_app_1_n with (consHeadCP A X);
    [exact Happ|reflexivity|apply consHeadCPTl].
- intros A B X Happ.
  apply app_2_n_app with B A X; [|reflexivity..|apply consHeadCPTl].
  apply coinc_perm_2, app_app_2_n with (consHeadCP A (consHeadCP B X));
  [easy..|apply consHeadCPTl].
Qed.

End Permutations.