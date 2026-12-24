Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.
Require Import GeoCoq.Elements.OriginalProofs.lemma_NChelper.
Require Import GeoCoq.Elements.OriginalProofs.lemma_collinearbetween.
Require Import GeoCoq.Elements.OriginalProofs.lemma_parallelflip.
Require Import GeoCoq.Elements.OriginalProofs.lemma_ray4.

(** Unit tests for the automation tactics used in Euclid's original proofs
    ([assert_diffs], [ColR], [nColR]).
    Each test runs a tactic in a large context, under a time limit, so that
    a regression in the complexity of a tactic makes the compilation fail.
    Before the tactics were optimized, [nColR] took 166s on the last
    [nColR] test and [ColR] took 2s with 100 irrelevant disequalities. *)

Section Tests.

Context {EN : euclidean_neutral} {Ax : euclidean_neutral_ruler_compass EN}.

(** Fails if a disequality occurs twice in the context, in the same or in
    the opposite orientation. *)

Ltac no_duplicate_diff :=
  match goal with
  | H : neq ?A ?B, H2 : neq ?A ?B |- _ => fail 1 "duplicate disequality"
  | H : neq ?A ?B, H2 : neq ?B ?A |- _ => fail 1 "symmetric disequality"
  | |- _ => idtac
  end.

(** Basic facts are available directly from the automation. *)

Goal forall A B : Point, Col A A B.
Proof.
intros.
Timeout 5 ColR.
Qed.

Goal forall A : Point, eq A A.
Proof.
intros.
Timeout 5 Perm.
Qed.

Goal forall A B C : Point, BetS A B C -> BetS C B A.
Proof.
intros.
Timeout 5 Perm.
Qed.

(** The premise [BetS A E B \/ eq E B \/ BetS A B E] is found from a
    betweenness hypothesis in the reverse order. *)

Goal forall A B E : Point, BetS B E A -> neq A B -> Out A B E.
Proof.
intros.
Timeout 5 (conclude lemma_ray4).
Qed.

(** Collinearity follows from betweenness, up to permutation. *)

Goal forall A B C : Point, BetS A B C -> Col C A B.
Proof.
intros.
Timeout 5 Perm.
Qed.

(** An existential statement, from betweenness in the reverse order. *)

Goal forall A B C D X : Point, BetS A X B -> BetS C X D ->
  exists Y, BetS B Y A /\ BetS C Y D.
Proof.
intros.
Timeout 5 close.
Qed.

(** [assert_diffs] with a chain of 40 betweenness facts. *)

Goal forall P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18 P19
            P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31 P32 P33 P34 P35 P36 P37
            P38 P39 P40 P41 : Point,
  BetS P0 P1 P2 -> BetS P1 P2 P3 -> BetS P2 P3 P4 -> BetS P3 P4 P5 ->
  BetS P4 P5 P6 -> BetS P5 P6 P7 -> BetS P6 P7 P8 -> BetS P7 P8 P9 ->
  BetS P8 P9 P10 -> BetS P9 P10 P11 -> BetS P10 P11 P12 -> BetS P11 P12 P13 ->
  BetS P12 P13 P14 -> BetS P13 P14 P15 -> BetS P14 P15 P16 -> BetS P15 P16 P17 ->
  BetS P16 P17 P18 -> BetS P17 P18 P19 -> BetS P18 P19 P20 -> BetS P19 P20 P21 ->
  BetS P20 P21 P22 -> BetS P21 P22 P23 -> BetS P22 P23 P24 -> BetS P23 P24 P25 ->
  BetS P24 P25 P26 -> BetS P25 P26 P27 -> BetS P26 P27 P28 -> BetS P27 P28 P29 ->
  BetS P28 P29 P30 -> BetS P29 P30 P31 -> BetS P30 P31 P32 -> BetS P31 P32 P33 ->
  BetS P32 P33 P34 -> BetS P33 P34 P35 -> BetS P34 P35 P36 -> BetS P35 P36 P37 ->
  BetS P36 P37 P38 -> BetS P37 P38 P39 -> BetS P38 P39 P40 -> BetS P39 P40 P41 ->
  neq P0 P2 /\ neq P41 P40.
Proof.
intros.
Timeout 5 assert_diffs.
no_duplicate_diff.
split; Perm.
Qed.

(** [assert_diffs] with angles and congruences. *)

Goal forall A B C D E F G H I J : Point,
  CongA A B C D E F -> CongA D E F G H I -> Cong G H I J -> Out A B C ->
  neq I J /\ neq C A.
Proof.
intros.
Timeout 5 assert_diffs.
no_duplicate_diff.
split; Perm.
Qed.

(** [assert_diffs] does not add [neq B A] when [neq A B] is known, and
    [conclude], [conclude_def] and [contradict] accept a disequality in
    either orientation. *)

Goal forall A B C : Point,
  neq B A -> BetS A B C -> Cong A B A C -> neq A B /\ neq C A.
Proof.
intros.
assert_diffs.
no_duplicate_diff.
split; Perm.
Qed.

Goal forall A B C D : Point, neq B A -> Cong A B C D -> neq C D.
Proof.
intros.
conclude axiom_nocollapse.
Qed.

Goal forall A B : Point, neq B A -> eq A B -> False.
Proof.
intros.
contradict.
Qed.

(** [conclude_def] reasons modulo permutation: the hypotheses give the
    disequalities and the collinearities in other orders than [Meet]. *)

Goal forall A B C D X : Point,
  neq B A -> neq D C -> Col B A X -> Col D X C -> Meet A B C D.
Proof.
intros.
Timeout 5 conclude_def Meet.
Qed.

(** [conclude_def] with a witness which must be found modulo permutation. *)

Goal forall A B C D X : Point,
  neq A B -> neq C D -> Col B X A -> Col X D C -> Meet A B C D.
Proof.
intros.
Timeout 5 conclude_def Meet.
Qed.

(** [contradict] and [close] modulo permutation. *)

Goal forall A B C : Point, nCol A B C -> Col B C A -> False.
Proof.
intros.
Timeout 5 contradict.
Qed.

Goal forall A B C D : Point, Cong A B C D -> Cong D C B A.
Proof.
intros.
Timeout 5 close.
Qed.

(** [conclude] proves the premises of the lemma modulo permutation, even
    when they contain points which do not occur in the goal. *)

Goal forall A B C P Q : Point,
  nCol B A C -> Col B A P -> Col A B Q -> neq P Q -> nCol P Q C.
Proof.
intros.
Timeout 5 conclude lemma_NChelper.
Qed.

(** [conclude] backtracks over the permutations of the hypotheses when the
    first instantiation of the evars of the premises is not the right one,
    and it uses negated hypotheses modulo permutation. *)

Goal forall A B C D E F H X Y : Point,
  Col B E A -> Col X E Y -> Col D F C -> Col Y F X -> neq B A -> neq D C ->
  neq E A -> neq D F -> ~ Meet B A D C -> BetS A H D -> Col H F E ->
  BetS E H F.
Proof.
intros.
Timeout 10 conclude lemma_collinearbetween.
Qed.

(** [conclude_def] uses a definition in a hypothesis modulo permutation. *)

Goal forall A B C D : Point, Par B A D C -> ~ Meet A B C D.
Proof.
intros.
Timeout 5 conclude_def Par.
Qed.

Goal forall A B C a b c : Point, CongA a b c A B C -> nCol a b c.
Proof.
intros.
Timeout 5 conclude_def CongA.
Qed.

(** [ColR] with 60 irrelevant disequalities. *)

Goal forall A B C D P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15
            P16 P17 P18 P19 P20 : Point,
  neq A B -> Col A B C -> Col A B D ->
  neq P0 P1 -> neq P0 P2 -> neq P0 P3 -> neq P0 P4 -> neq P0 P5 -> neq P0 P6 ->
  neq P1 P2 -> neq P1 P3 -> neq P1 P4 -> neq P1 P5 -> neq P1 P6 -> neq P1 P7 ->
  neq P2 P3 -> neq P2 P4 -> neq P2 P5 -> neq P2 P6 -> neq P2 P7 -> neq P2 P8 ->
  neq P3 P4 -> neq P3 P5 -> neq P3 P6 -> neq P3 P7 -> neq P3 P8 -> neq P3 P9 ->
  neq P4 P5 -> neq P4 P6 -> neq P4 P7 -> neq P4 P8 -> neq P4 P9 -> neq P4 P10 ->
  neq P5 P6 -> neq P5 P7 -> neq P5 P8 -> neq P5 P9 -> neq P5 P10 -> neq P5 P11 ->
  neq P6 P7 -> neq P6 P8 -> neq P6 P9 -> neq P6 P10 -> neq P6 P11 -> neq P6 P12 ->
  neq P7 P8 -> neq P8 P9 -> neq P9 P10 -> neq P10 P11 -> neq P11 P12 ->
  neq P12 P13 -> neq P13 P14 -> neq P14 P15 -> neq P15 P16 -> neq P16 P17 ->
  neq P17 P18 -> neq P18 P19 -> neq P19 P20 -> neq P20 P0 -> neq P20 P1 ->
  neq P20 P2 -> neq P20 P3 -> neq P20 P4 ->
  Col B C D.
Proof.
intros.
Timeout 5 ColR.
Qed.

(** [ColR] with a chain of 20 collinearity facts. *)

Goal forall P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 P18
            P19 P20 P21 P22 : Point,
  neq P0 P1 ->
  Col P0 P1 P2 -> Col P0 P1 P3 -> Col P0 P1 P4 -> Col P0 P1 P5 -> Col P0 P1 P6 ->
  Col P0 P1 P7 -> Col P0 P1 P8 -> Col P0 P1 P9 -> Col P0 P1 P10 -> Col P0 P1 P11 ->
  Col P0 P1 P12 -> Col P0 P1 P13 -> Col P0 P1 P14 -> Col P0 P1 P15 ->
  Col P0 P1 P16 -> Col P0 P1 P17 -> Col P0 P1 P18 -> Col P0 P1 P19 ->
  Col P0 P1 P20 -> Col P0 P1 P21 -> Col P0 P1 P22 ->
  Col P1 P2 P22.
Proof.
intros.
Timeout 5 ColR.
Qed.

(** [nColR] when the useful non-collinearity hypothesis is hidden behind
    20 irrelevant ones. *)

Goal forall A B C D Z P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15
            P16 P17 P18 P19 P20 P21 P22 P23 P24 P25 P26 P27 P28 P29 P30 P31
            P32 P33 P34 P35 P36 P37 P38 P39 P40 P41 P42 P43 P44 P45 P46 P47
            P48 P49 P50 P51 P52 P53 P54 P55 P56 P57 P58 P59 : Point,
  neq A B -> Col A B C -> Col A B D -> neq C D -> nCol A B Z ->
  nCol P0 P1 P2 -> nCol P3 P4 P5 -> nCol P6 P7 P8 -> nCol P9 P10 P11 ->
  nCol P12 P13 P14 -> nCol P15 P16 P17 -> nCol P18 P19 P20 ->
  nCol P21 P22 P23 -> nCol P24 P25 P26 -> nCol P27 P28 P29 ->
  nCol P30 P31 P32 -> nCol P33 P34 P35 -> nCol P36 P37 P38 ->
  nCol P39 P40 P41 -> nCol P42 P43 P44 -> nCol P45 P46 P47 ->
  nCol P48 P49 P50 -> nCol P51 P52 P53 -> nCol P54 P55 P56 ->
  nCol P57 P58 P59 ->
  nCol C D Z.
Proof.
intros.
Timeout 5 nColR.
Qed.

(** [nColR] with betweenness facts which must be used. *)

Goal forall A B C D E : Point,
  BetS A B C -> BetS A C D -> nCol A B E -> nCol D C E.
Proof.
intros.
Timeout 5 nColR.
Qed.

End Tests.
