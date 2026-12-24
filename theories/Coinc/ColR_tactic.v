From Stdlib Require Import NArith.
Require Export GeoCoq.Coinc.ColR.
Require Import GeoCoq.Coinc.Utils.sets.

(** Generic reflexive tactic for collinearity.

    [Col_refl Tpoint Col] proves a goal of the form [Col A B C] from
    the hypotheses of the form [Col X Y Z] and [X <> Y] in the context,
    provided an instance of [Col_theory Tpoint Col] can be found.
    It is used both for Tarski's axioms (Main/Tactics/ColR.v) and for
    the axioms of Euclid's Elements
    (Elements/OriginalProofs/euclidean_ColR.v). *)

Ltac List_assoc Tpoint elt lst :=
  match constr:(lst) with
    | nil => fail
    | (cons (@pairT Tpoint positive ?X1 ?X2) ?X3) =>
      match X1 with
        | elt => X2
        | _ => List_assoc Tpoint elt X3
      end
  end.

Ltac generalize_all Tpoint :=
  match goal with
    | H : Tpoint |- _ => revert H; generalize_all Tpoint
    | _               => idtac
  end.

Ltac revert_all Tpoint Col CT :=
  match goal with
    | H : Col _ _ _                  |- _ => revert H; revert_all Tpoint Col CT
    | H : not (@Logic.eq Tpoint _ _) |- _ => revert H; revert_all Tpoint Col CT
    | _                                   => clear -CT; generalize_all Tpoint
  end.

Ltac assert_sp_ok Tpoint lvar int sp t HSP CT :=
  match goal with
    | |- not (@Logic.eq Tpoint ?A ?B) -> _ =>
      let HDiff := fresh in
      intro HDiff;
      let pa := List_assoc Tpoint A lvar in
      let pb := List_assoc Tpoint B lvar in
      let sp' := constr:(SP.add (pa, pb) sp) in
      let t' := apply (collect_diffs A B HDiff pa pb sp int);
                [reflexivity..|t] in
      assert_sp_ok Tpoint lvar int sp' t' HSP CT
    | _                                    =>
      assert (HSP : @sp_ok Tpoint sp int) by t; clear -CT HSP
  end.

Ltac assert_ss_ok Tpoint Col lvar int ss t HSS HSP CT :=
  match goal with
    | |- Col ?A ?B ?C -> _ =>
      let HCol := fresh in
      intro HCol;
      let pa := List_assoc Tpoint A lvar in
      let pb := List_assoc Tpoint B lvar in
      let pc := List_assoc Tpoint C lvar in
      let ss' := constr:(SS.add (S.add pa (S.add pb (S.add pc S.empty))) ss) in
      let t' := apply (@collect_cols Tpoint Col CT A B C HCol pa pb pc ss int);
                [reflexivity..|t] in
      assert_ss_ok Tpoint Col lvar int ss' t' HSS HSP CT
    | _                    =>
      assert (HSS : @ss_ok Tpoint Col ss int) by t; clear -CT HSP HSS
  end.

Ltac Col_refl_compute Tpoint Col lvar int HSS HSP :=
  match goal with
  | |- Col ?A ?B ?C =>
    let pa := List_assoc Tpoint A lvar in
    let pb := List_assoc Tpoint B lvar in
    let pc := List_assoc Tpoint C lvar in
    let c := ((vm_compute; reflexivity) || fail 2 "Can not be deduced") in
    apply (test_col_ok _ _ int pa pb pc HSS HSP); c
  end.

Ltac Col_refl_aux Tpoint collinear CT Ps (*Is*) cpt :=
  match goal with
    | |- (forall (P : Tpoint), _) =>
      intro P;
(*
      let Ps' := uconstr:(@cons Tpoint P Ps) in
*)
      let Ps' := uconstr:(@cons (prod Tpoint positive)
                                (@pairT Tpoint positive P cpt)
                                Ps) in
      let scpt := eval compute in (Pos.succ cpt) in
          Col_refl_aux Tpoint collinear CT Ps' (*Is'*) scpt
    | Default : Tpoint |- _       =>
      let HPs := fresh in
      set (HPs := Ps);
      let int := fresh in
      set (int := @interp Tpoint HPs Default);
      let tsp := exact (@sp_ok_empty Tpoint int) in
      let HSP := fresh in
      assert_sp_ok Tpoint Ps int SP.empty tsp HSP CT;
      let tss := exact (@ss_ok_empty Tpoint collinear int) in
      let HSS := fresh in
      assert_ss_ok Tpoint collinear Ps int SS.empty tss HSS HSP CT;
      Col_refl_compute Tpoint collinear Ps int HSS HSP
  end.

Ltac Col_refl Tpoint Col :=
  let Pnil := constr:(@nil (@prod Tpoint positive)) in
  let CT := fresh in
  assert (CT : Col_theory Tpoint Col) by (typeclasses eauto);
  revert_all Tpoint Col CT; Col_refl_aux Tpoint Col CT Pnil (1%positive).
