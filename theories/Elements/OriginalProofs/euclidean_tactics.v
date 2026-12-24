From Stdlib Require Import Classical.
Require Export GeoCoq.Elements.OriginalProofs.euclidean_defs.
Require Export GeoCoq.Elements.OriginalProofs.general_tactics.

Create HintDb decidability.

Ltac remove_double_neg :=
repeat
 match goal with
 H: ~ ~ ?X |- _ => apply NNPP in H
end.

Section basic_lemmas.

Context {Ax : euclidean_neutral}.


Lemma eq_reflexive : forall A, eq A A.
Proof.
intro A; unfold eq; reflexivity.
Qed.

Lemma BetS_symmetric : forall A B C, BetS A B C -> BetS C B A.
Proof.
intros A B C H; eapply axiom_betweennesssymmetry; exact H.
Qed.

Lemma Col_reflexive : forall A B, Col A A B.
Proof.
intros A B; unfold Col; left; reflexivity.
Qed.

Lemma BetS_collinear : forall A B C, BetS A B C -> Col A B C.
Proof.
intros A B C H; unfold Col; tauto.
Qed.


Lemma Col_or_nCol : forall A B C,
  Col A B C \/ nCol A B C.
Proof.
unfold nCol, Col.
intros A B C.
tauto.
Qed.

Lemma nCol_or_Col : forall A B C,
  nCol A B C \/ Col A B C.
Proof.
unfold nCol, Col.
intros A B C.
tauto.
Qed.

Lemma eq_or_neq : forall A B,
 eq A B \/ neq A B.
Proof.
intros A B;unfold neq;tauto.
Qed.

Lemma neq_or_eq : forall A B,
 neq A B \/ eq A B.
Proof.
intros A B;unfold neq;tauto.
Qed.

Lemma Col_nCol_False : forall A B C, nCol A B C -> Col A B C -> False.
Proof.
unfold Col, nCol;intuition (auto with core decidability).
Qed.

Lemma nCol_notCol :
 forall A B C, ~ Col A B C -> nCol A B C.
Proof.
intros A B C H.
unfold nCol, Col, neq in *.
intuition (auto with core decidability).
Qed.

Lemma not_nCol_Col : forall A B C,
  ~ nCol A B C -> Col A B C.
Proof.
intros A B C H.
unfold nCol, Col, neq in *.
tauto.
Qed.

Lemma nCol_not_Col : forall A B C,
  nCol A B C -> ~ Col A B C.
Proof.
intros A B C H.
unfold nCol, Col, neq in *.
tauto.
Qed.

End basic_lemmas.

#[global]
Hint Resolve eq_reflexive : core.

#[global]
Hint Resolve Col_reflexive : core perm.

#[global]
Hint Resolve BetS_collinear : perm.

(** An immediate hint: a betweenness hypothesis is found in both
    orientations, and the search cannot loop on the symmetry. *)

#[global]
Hint Immediate BetS_symmetric : core perm.

#[global]
Hint Resolve not_nCol_Col
 nCol_not_Col nCol_notCol Col_nCol_False : core.

#[global]
Hint Resolve
 Col_or_nCol nCol_or_Col eq_or_neq neq_or_eq : decidability.

Tactic Notation "by" "cases" "on" constr(t) :=
(let H := hyp_of_type t in decompose [or] H; clear H) ||
   let C := fresh in (assert (C:t) by (auto with decidability || unfold neq in *;tauto);
 decompose [or] C;clear C).

Ltac remove_not_nCol :=
repeat
match goal with
 H: ~ nCol ?A ?B ?C |- _ => apply not_nCol_Col in H
end.

(** Permutations of geometric predicates.

    The hint database [perm] contains, for each geometric predicate,
    lemmas stating the invariance of the predicate under some
    permutations of its arguments (for instance [Col A B C -> Col B A C]).
    Those hints are declared in the files where the corresponding
    lemmas are proved (lemma_collinearorder, lemma_NCorder,
    lemma_congruenceflip, lemma_parallelflip, ...), hence
    they are available as soon as these files are loaded.

    [Perm] proves a goal which is a permutation of a hypothesis. *)

Create HintDb perm.

Ltac in_args x l :=
  match l with
  | (?r, ?a) => first [constr_eq x a | in_args x r]
  | ?a => constr_eq x a
  end.

Ltac all_in l1 l2 :=
  match l1 with
  | (?r, ?a) => in_args a l2; all_in r l2
  | ?a => in_args a l2
  end.

Ltac same_args l1 l2 := all_in l1 l2; all_in l2 l1.

(** Succeeds if there is a hypothesis with the same predicate as the goal
    and the same set of arguments: this cheap test avoids a costly failing
    search when the goal is not a permutation of a hypothesis. *)

Ltac perm_candidate :=
  match goal with
  | |- ?P ?A1 ?A2 ?A3 ?A4 ?A5 ?A6 ?A7 =>
      match goal with H : P ?B1 ?B2 ?B3 ?B4 ?B5 ?B6 ?B7 |- _ =>
        same_args (A1, A2, A3, A4, A5, A6, A7) (B1, B2, B3, B4, B5, B6, B7) end
  | |- ?P ?A1 ?A2 ?A3 ?A4 ?A5 ?A6 =>
      match goal with H : P ?B1 ?B2 ?B3 ?B4 ?B5 ?B6 |- _ =>
        same_args (A1, A2, A3, A4, A5, A6) (B1, B2, B3, B4, B5, B6) end
  | |- ?P ?A1 ?A2 ?A3 ?A4 ?A5 =>
      match goal with H : P ?B1 ?B2 ?B3 ?B4 ?B5 |- _ =>
        same_args (A1, A2, A3, A4, A5) (B1, B2, B3, B4, B5) end
  | |- ?P ?A1 ?A2 ?A3 ?A4 =>
      match goal with H : P ?B1 ?B2 ?B3 ?B4 |- _ =>
        same_args (A1, A2, A3, A4) (B1, B2, B3, B4) end
  | |- ?P ?A1 ?A2 ?A3 =>
      match goal with H : P ?B1 ?B2 ?B3 |- _ =>
        same_args (A1, A2, A3) (B1, B2, B3) end
  | |- ?P ?A1 ?A2 =>
      match goal with H : P ?B1 ?B2 |- _ =>
        same_args (A1, A2) (B1, B2) end
  | |- ~ ?P ?A1 ?A2 =>
      match goal with H : ~ P ?B1 ?B2 |- _ =>
        same_args (A1, A2) (B1, B2) end
  end.

Ltac Perm_one :=
  first [ assumption
        | match goal with
          | |- BetS ?A ?B ?C =>
              match goal with
              | H : BetS C B A |- _ => exact (BetS_symmetric C B A H)
              end
          end
        | perm_candidate; solve [auto 4 with nocore perm]
        | match goal with
          | |- Col ?A ?B ?C =>
              match goal with
              | H : BetS ?X ?Y ?Z |- _ =>
                  same_args (A, B, C) (X, Y, Z);
                  solve [apply BetS_collinear in H; auto 4 with nocore perm]
              end
          end ].

Ltac perm_eq :=
  match goal with
  | |- eq _ _ => idtac
  | |- neq _ _ => idtac
  | |- ~ eq _ _ => idtac
  end;
  unfold neq, eq in *; remove_double_neg; congruence.

Ltac perm_normalize :=
  remove_not_nCol; remove_double_neg;
  repeat match goal with
         | H : ~ Col ?A ?B ?C |- _ => apply nCol_notCol in H
         end;
  spliter.

(** [Perm] proves a goal (possibly a conjunction) which is a permutation of
    hypotheses (possibly inside conjunctions or negated). *)

Ltac Perm :=
  first [ Perm_one
        | solve [perm_normalize; splits; first [Perm_one | perm_eq]] ].

(** [forward_using thm] applies [thm] to a hypothesis and looks for the goal
    among the conclusions, modulo permutation. *)

Ltac forward_using thm :=
 remove_not_nCol;spliter;splits;
 match goal with
  H: ?X |- _ => apply thm in H;spliter;first [assumption|Perm]
 end.

(** [add_sym_neqs] adds [neq B A] for each hypothesis [neq A B] whose
    symmetric form is not in the context. The contexts built by
    [assert_diffs] contain only one orientation of each disequality, hence
    the tactics below use it, as a fallback, to find a disequality in either
    orientation. *)

Ltac add_sym_neqs :=
  repeat match goal with
         | H : ~ eq ?A ?B |- _ => change (neq A B) in H
         end;
  repeat match goal with
         | H : neq ?A ?B |- _ =>
             match goal with
             | _ : neq B A |- _ => fail 1
             | |- _ =>
                 let T := fresh "Hsym" in
                 assert (T : neq B A)
                   by (unfold neq, eq in *; intro; apply H; congruence)
             end
         end.

(** Unification modulo permutation.
    [perm_unify H] instantiates the evars of the goal so that the goal
    becomes a permutation of the arguments of the hypothesis [H] (with
    backtracking over the permutations); [Perm] then checks that this
    permutation is valid for the predicate. *)

Ltac unify_goal T := match goal with |- ?G => unify G T end.

Ltac unify_goal_not T := match goal with |- ~ ?G => unify G T end.

(** [perm_arity T] is the number of point arguments of the atom [T]: the
    instance arguments of the predicate are not counted. *)

Ltac perm_arity T :=
  let tp := match T with _ ?a => type of a end in
  match T with
  | _ ?x _ _ _ _ _ => match type of x with tp => constr:(6) end
  | _ ?x _ _ _ => match type of x with tp => constr:(4) end
  | _ ?x _ _ => match type of x with tp => constr:(3) end
  | _ _ _ => constr:(2)
  end.

(** [perm_unify_with k T] calls [k] on the permutations of the atom [T],
    with backtracking. *)

Ltac perm_unify_with k T :=
  let n := perm_arity T in
  lazymatch n with
  | 6 => lazymatch T with
         | ?P ?x ?y ?z ?u ?v ?w =>
             k (P x y z u v w) + k (P z y x w v u) +
             k (P u v w x y z) + k (P w v u z y x)
         end
  | 4 => lazymatch T with
         | ?P ?x ?y ?z ?w =>
             k (P x y z w) + k (P y x z w) + k (P x y w z) +
             k (P y x w z) + k (P z w x y) + k (P w z x y) +
             k (P z w y x) + k (P w z y x) + k (P y z w x) +
             k (P w x y z) + k (P z y x w) + k (P x w z y) +
             k (P x z y w) + k (P w y z x)
         end
  | 3 => lazymatch T with
         | ?P ?x ?y ?z =>
             k (P x y z) + k (P y x z) + k (P y z x) +
             k (P z x y) + k (P x z y) + k (P z y x)
         end
  | 2 => lazymatch T with ?P ?x ?y => k (P x y) + k (P y x) end
  end.

(** [head_of T] is the head constant of [T]. *)

Ltac head_of T := match T with ?f _ => head_of f | _ => T end.

(** A negated hypothesis [~ Q] is unified with a negated goal [~ G].
    [lazymatch] keeps all the successes of the branch, whereas [match] keeps
    only the first one, hence would not backtrack over the permutations. *)

Ltac perm_unify H :=
  lazymatch type of H with
  | ~ ?Q => perm_unify_with unify_goal_not Q
  | ?T => perm_unify_with unify_goal T
  end.

(** [perm_check] proves an atom which is a permutation of a hypothesis;
    [Perm] does not permute the negated atoms, hence [~ P] is proved from
    a hypothesis [~ Q] by proving [Q] from [P]. *)

(** [perm_atom] proves an atomic goal, possibly containing evars, which is
    a permutation of a hypothesis. When the goal contains evars, the
    hypotheses and the permutations are enumerated with backtracking, so
    that the evars can be instantiated differently if a later goal fails
    ([multimatch] and [+] are needed for that: [match] commits to its first
    success). Only the hypotheses with the same head as the goal are
    tried. *)

Ltac perm_check :=
  solve [ Perm
        | lazymatch goal with
          | |- ~ _ =>
              let Hn := fresh "Hn" in
              intro Hn;
              match goal with H : ~ _ |- False => apply H; Perm end
          end ].

Ltac perm_atom :=
  multimatch goal with
  | |- ?G =>
      tryif has_evar G
      then (let h := head_of G in
            multimatch goal with
            | H : ?T |- _ =>
                let h' := head_of T in constr_eq h h';
                perm_unify H; perm_check
            end)
      else perm_check
  end.

(** The goals are proved in an order which limits the backtracking: first
    the goals whose predicate is rare (betweenness, negations...), whose
    evars have few possible instantiations, then the collinearities, the
    disequalities and the disjunctions, whose evars are then instantiated. *)

Ltac rare_goal :=
  lazymatch goal with
  | |- Col _ _ _ => fail
  | |- neq _ _ => fail
  | |- _ \/ _ => fail
  | |- _ => idtac
  end.

Ltac perm_atom_rare := tryif rare_goal then perm_atom else idtac.

(** [perm_def] proves the unfolded body of a definition modulo permutation:
    the existentials are replaced by evars, the conjunctions are split and
    the disjunctions are tried from left to right. *)

Ltac perm_def :=
  repeat lazymatch goal with
         | |- exists _, _ => eexists
         | |- _ /\ _ => split
         end;
  perm_atom_rare;
  multimatch goal with
  | |- _ \/ _ => (left; perm_def) + (right; perm_def)
  | |- _ => perm_atom
  end.

(** [perm_premise] is [perm_atom], where the goal can also be a disjunction,
    as in the first premise of [lemma_ray4]: both sides are tried. *)

Ltac perm_premise :=
  multimatch goal with
  | |- _ \/ _ => (left; perm_premise) + (right; perm_premise)
  | |- _ => perm_atom
  end.

(** [perm_search t] applies [t] and proves its premises modulo permutation,
    with backtracking over the evars. The hypotheses [~ nCol A B C] are first
    turned into [Col A B C]. *)

Ltac perm_search t :=
  solve [spliter; remove_double_neg; remove_not_nCol;
         eapply t; perm_atom_rare; perm_premise].

(** [contradict] proves a goal from contradictory hypotheses, modulo
    permutation. Each branch must close the goal, and the cheap branches,
    using [Perm], are tried before the search. *)

Ltac contradict :=
 solve [contradiction] ||
 solve [match goal with H : nCol ?A ?B ?C |- _ =>
          apply (Col_nCol_False A B C H); Perm end] ||
 solve [match goal with H : neq ?A ?B |- _ => apply H; Perm end] ||
 solve [match goal with H : ~ ?P |- _ => apply H; Perm end] ||
 solve [eauto using Col_nCol_False] ||
 solve [add_sym_neqs; eauto using Col_nCol_False] ||
 solve [unfold nCol in *;intuition (auto with core decidability)].

Ltac conclude_core t :=
 spliter;
 remove_double_neg;
 solve [unfold eq in *;mysubst;assumption |
        pose t; eauto |
        eapply t;eauto |
        eapply t;intuition (auto with core decidability) |
        apply <- t;remove_exists;eauto  |
        unfold neq,eq in *;intuition (auto with core decidability) |
        unfold neq,eq in *;remove_double_neg;congruence |
        apply t;tauto |
        eapply t;eauto 3 with perm
].

(** [conclude t] proves the goal using the lemma [t]. It first tries
    [assumption], which is cheap, then it applies [t] and proves its premises
    modulo permutation, and then it tries the more expensive searches. *)

Ltac conclude t :=
  first [ assumption
        | perm_search t
        | solve [unfold eq in *; mysubst; first [Perm | perm_search t]]
        | solve [spliter; remove_double_neg; unfold eq in *; mysubst;
                       eapply t; eauto 6 with perm]
        | solve [apply BetS_symmetric; conclude_core t]
        | conclude_core t
        | solve [add_sym_neqs; conclude_core t] ].

(** [perm_apply t] is [conclude t] modulo permutation of the goal:
    it tries to conclude, using [t], a permutation of the goal (within the
    symmetry group of the geometric predicates) and then uses [Perm].
    It is the analog of [perm_apply] in Tarski's development. *)

(** The search [eauto] of [conclude_core] keeps the first instance of an evar
    that proves a premise, which can be a degenerate one, such as
    [Col A A B]: [perm_search] is tried as well, since it backtracks. *)

Ltac perm_try t G :=
  solve [assert G by (first [perm_search t | conclude_core t]); Perm].

Ltac perm_apply t :=
  first
  [ conclude_core t
  | match goal with
    | |- ?P ?A ?B ?C ?D ?E ?F =>
        first [ perm_try t (P C B A F E D) | perm_try t (P D E F A B C)
              | perm_try t (P F E D C B A) ]
    | |- ?P ?A ?B ?C ?D =>
        first [ perm_try t (P B A C D) | perm_try t (P A B D C)
              | perm_try t (P B A D C) | perm_try t (P C D A B)
              | perm_try t (P D C A B) | perm_try t (P C D B A)
              | perm_try t (P D C B A) | perm_try t (P B C D A)
              | perm_try t (P D A B C) | perm_try t (P C B A D)
              | perm_try t (P A D C B) | perm_try t (P A C B D)
              | perm_try t (P D B C A) ]
    | |- ?P ?A ?B ?C =>
        first [ perm_try t (P B A C) | perm_try t (P B C A)
              | perm_try t (P C A B) | perm_try t (P A C B)
              | perm_try t (P C B A) ]
    | |- ?P ?A ?B => perm_try t (P B A)
    end
  | conclude t ].

(** [close] proves the goal from the hypotheses: [Perm] is tried before the
    search. *)

Ltac close := solve [assumption |
                     Perm |
                     auto |
                     repeat (split;auto) |
                     unfold neq, nCol in *;try assumption;tauto |
                     remove_exists;eauto 15 |
                     splits;auto 4 with perm
                    ].

(** [conclude_def t] proves a goal by unfolding the definition [t], or a
    goal which is a part of the definition of a hypothesis. After a cheap
    search, it proves the body of [t] modulo permutation, before the more
    expensive searches. *)

Ltac conclude_def_core t := (remove_double_neg;
  (progress (unfold t);
   solve [remove_exists;eauto 6 |
          remove_exists;splits;eauto  |
          remove_exists;eauto 11 |
          one_of_disjunct |
          intuition (auto with core decidability)
         ]))
 ||
 solve [unfold t in *;spliter;assumption |
        unfold t in *;destruct_all;assumption |
        unfold t in *;remove_double_neg;destruct_all;remove_exists;eauto 11  ].

(** [conclude_def_elim t] proves the goal from the unfolding of a
    hypothesis [t ...], taken modulo permutation: for each hypothesis whose
    head is [t], the permutations which [Perm] can prove are unfolded. *)

Ltac conclude_def_elim_with t T :=
  let Hp := fresh "Hp" in
  assert (Hp : T) by Perm; unfold t in Hp;
  solve [ spliter; assumption | destruct_all; first [assumption | perm_def] ].

Ltac conclude_def_elim t :=
  multimatch goal with
  | H : ?T |- _ =>
      let T' := eval unfold t in T in
      tryif constr_eq T T' then fail
      else perm_unify_with ltac:(fun X => conclude_def_elim_with t X) T
  end.

Ltac conclude_def_aux t :=
  first [ solve [remove_double_neg; progress (unfold t);
                 remove_exists; eauto 6]
        | solve [remove_double_neg; spliter; unfold t; perm_def]
        | solve [remove_double_neg; conclude_def_elim t]
        | conclude_def_core t ].

(** Trick to have unfold working also with definitions within typeclasses,
 thank you Pierre Courtieu *)

Tactic Notation "conclude_def" reference(x) := (conclude_def_aux x).


