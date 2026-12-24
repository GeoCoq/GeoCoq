From Stdlib Require Import NArith.
Require Export GeoCoq.Elements.OriginalProofs.lemma_collinear4.
Require Import GeoCoq.Coinc.tactics_axioms.
Require Export GeoCoq.Coinc.ColR_tactic.

(** In this file we prove that the collinearity predicate of the
    axiom system used for Euclid's Elements is a [Col_theory], and we
    instantiate the [ColR] tactic of Tarski's development. *)

Section Euclid_is_a_Col_theory.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma euclid_col_trivial : forall A B, Col A A B.
Proof.
intros; unfold Col; left; reflexivity.
Qed.

Lemma euclid_col_permutation_1 : forall A B C, Col A B C -> Col B C A.
Proof.
intros A B C H; apply lemma_collinearorder in H; spliter; assumption.
Qed.

Lemma euclid_col_permutation_2 : forall A B C, Col A B C -> Col A C B.
Proof.
intros A B C H; apply lemma_collinearorder in H; spliter; assumption.
Qed.

Lemma euclid_col3 : forall X Y A B C,
  X <> Y -> Col X Y A -> Col X Y B -> Col X Y C -> Col A B C.
Proof.
intros X Y A B C HXY HA HB HC.
assert (Col Y A B) by (apply lemma_collinear4 with X; assumption).
assert (Col Y A C) by (apply lemma_collinear4 with X; assumption).
destruct (eq_or_neq Y A) as [HYA|HYA].
- unfold eq in HYA; subst Y.
  apply lemma_collinear4 with X; assumption.
- apply lemma_collinear4 with Y; assumption.
Qed.

Lemma euclid_BetS_Col_diffs : forall A B C,
  BetS A B C -> Col A B C /\ A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C H.
assert (Col A B C) by (unfold Col; tauto).
apply lemma_betweennotequal in H; spliter; repeat split; assumption.
Qed.

Lemma euclid_nCol_diffs : forall A B C,
  nCol A B C -> A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C H; unfold nCol in H; spliter; repeat split; assumption.
Qed.

Global Instance Euclid_is_a_Col_theory : Col_theory Point Col.
Proof.
exact (Build_Col_theory Point Col euclid_col_trivial
                        euclid_col_permutation_1 euclid_col_permutation_2
                        euclid_col3).
Defined.

End Euclid_is_a_Col_theory.

(** Normalize the context before calling the reflexive tactic:
    - equalities between points are substituted,
    - [neq A B] is turned into [A <> B]. *)

(** [occurs_col X] succeeds if [X] occurs in a collinearity fact of the
    context or of the goal. *)

Ltac occurs_col X :=
  match goal with
  | _ : Col X _ _ |- _ => idtac
  | _ : Col _ X _ |- _ => idtac
  | _ : Col _ _ X |- _ => idtac
  | |- Col X _ _ => idtac
  | |- Col _ X _ => idtac
  | |- Col _ _ X => idtac
  end.

(** The cost of the reflexive tactic grows quadratically with the number of
    disequalities, hence we remove the ones which cannot be used:
    the duplicates, and those involving a point which does not occur in any
    collinearity fact. *)

Ltac clear_useless_diffs :=
  repeat
    match goal with
    | H : ?X <> ?Y |- _ =>
        tryif (occurs_col X; occurs_col Y) then fail else clear H
    end;
  repeat
    match goal with
    | H : ?X <> ?Y, H2 : ?Y <> ?X |- _ => clear H2
    | H : ?X <> ?Y, H2 : ?X <> ?Y |- _ => clear H2
    end.

Ltac euclid_ColR_prepare_light :=
  repeat
    match goal with
    | H : eq ?A ?B |- _ => change (A = B) in H
    | H : neq ?A ?B |- _ => change (A <> B) in H
    | H : ~ eq ?A ?B |- _ => change (A <> B) in H
    end;
  subst; clear_useless_diffs.

(** Moreover:
    - [BetS A B C] gives [Col A B C] and the three disequalities,
    - [nCol A B C] gives the three disequalities. *)

Ltac euclid_ColR_prepare :=
  repeat
    match goal with
    | H : BetS ?A ?B ?C |- _ => apply euclid_BetS_Col_diffs in H; spliter
    | H : nCol ?A ?B ?C |- _ => apply euclid_nCol_diffs in H; spliter
    end;
  euclid_ColR_prepare_light.

(** [ColR] proves a goal of the form [Col A B C] using the
    collinearity facts, the betweenness facts, the non-collinearity facts
    and the disequalities of the context.
    As the cost of the reflexive tactic grows with the size of the context,
    we first try a permutation of a hypothesis, then the collinearity facts
    alone, and only then all the facts. *)

Ltac ColR :=
  let tpoint := constr:(Point) in
  let col := constr:(Col) in
  match goal with
  | |- Col _ _ _ => idtac
  | |- _ => fail 1 "ColR: the goal is not of the form Col A B C"
  end;
  first [ Perm
        | match goal with |- Col ?A ?A ?B => apply euclid_col_trivial end
        | solve [euclid_ColR_prepare_light; Col_refl tpoint col]
        | solve [euclid_ColR_prepare; Col_refl tpoint col] ].

(** [nColR] proves a goal of the form [nCol A B C] by showing that
    [Col A B C] would contradict a non-collinearity hypothesis. *)

(** [occurs_col_bet X] succeeds if [X] occurs in a collinearity,
    betweenness or equality fact: otherwise [ColR] cannot prove a
    collinearity involving [X]. *)

Ltac occurs_col_bet X :=
  match goal with
  | _ : Col X _ _ |- _ => idtac
  | _ : Col _ X _ |- _ => idtac
  | _ : Col _ _ X |- _ => idtac
  | _ : BetS X _ _ |- _ => idtac
  | _ : BetS _ X _ |- _ => idtac
  | _ : BetS _ _ X |- _ => idtac
  | _ : eq X _ |- _ => idtac
  | _ : eq _ X |- _ => idtac
  end.

Ltac nColR_with t :=
  match goal with
  | H : nCol ?A ?B ?C |- _ =>
      occurs_col_bet A; occurs_col_bet B; occurs_col_bet C;
      apply (Col_nCol_False A B C H); solve [t]
  end.

Ltac nColR :=
  let tpoint := constr:(Point) in
  let col := constr:(Col) in
  match goal with
  | |- nCol _ _ _ => idtac
  | |- _ => fail 1 "nColR: the goal is not of the form nCol A B C"
  end;
  first [ Perm
        | apply nCol_notCol; intro; spliter;
          first [ nColR_with Perm
                | nColR_with ltac:(euclid_ColR_prepare_light; Col_refl tpoint col)
                | nColR_with ltac:(euclid_ColR_prepare; Col_refl tpoint col) ] ].
