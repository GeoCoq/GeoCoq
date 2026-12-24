(* Trisection Segment - Tarski_euclidean

    Roland Coghetto, 14 Septembre 2019
     GNU Lesser General Public License v3.0
     See LICENSE GeoCoq 2.4.0

MAIN RESULTS:

Theorem SegmTrisectExistence:
forall A B,
exists C, exists D, Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B.

Theorem SegmTrisectUniqueness:
forall A B C D C' D',
Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B /\
Bet_4 A C' D' B /\ congruent A C' C' D' /\ congruent C' D' D' B ->
(C = C' /\ D = D').

Theorem SegmTrisectExistenceUniqueness:
forall A B,
exists! C D, Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B.



Bibliograpy:
============
[1] http://villemin.gerard.free.fr/Pavage/Dissecti/Trissect.htm#classi (14/09/2019).

*)

Require Export GeoCoq.Main.Highschool.sesamath_exercises.

Section Segment_Trisection.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(*************)
(* Existence *)
(*************)

(** If D is the centroid of the triangle A X Y, where B is the midpoint of
    X Y, and C is the midpoint of A D, then D is the midpoint of C B. *)

Theorem SegmTrisectExistence : forall A B,
  exists C D, Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B.
Proof.
intros A B.
destruct (eq_dec_points A B) as [|HAB].
- subst; exists B, B; repeat split; Between; Cong.
- destruct (not_col_exists A B HAB) as [X HNCol].
  destruct (symmetric_point_construction X B) as [Y HY].
  assert (HXY : X <> Y) by (intro; treat_equalities; Col).
  assert (HNCol' : ~ collinear A X Y)
    by (intro; apply HNCol; apply midpoint_col in HY; ColR).
  destruct (is_gravity_center_exist_unique A X Y HNCol') as [D [HD _]].
  destruct (midpoint_existence A D) as [C HC].
  assert (HD' : midpoint D C B)
    by (apply l7_2, (is_gravity_center_third A X Y D C B); assumption).
  assert (HDA := is_gravity_center_diff_1 A X Y D HD).
  assert (HCD : C <> D) by (intro; subst; treat_equalities; auto).
  destruct HC as [HBet1 HCong1]; destruct HD' as [HBet2 HCong2].
  exists C, D; repeat split; [assumption..| | |assumption|assumption].
  + apply outer_transitivity_between2 with C; assumption.
  + apply outer_transitivity_between with D; assumption.
Qed.

(**************)
(* Uniqueness *)
(**************)

Theorem SegmTrisectUniqueness : forall A B C D C' D',
  Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B /\
  Bet_4 A C' D' B /\ congruent A C' C' D' /\ congruent C' D' D' B ->
  (C = C' /\ D = D').
Proof.
assert (HW : forall A B C D C' D', A <> B ->
               midpoint C A D -> midpoint D C B ->
               midpoint C' A D' -> midpoint D' C' B ->
               betweenNonStrict A D B -> betweenNonStrict A D' B ->
               lessEqual A C A C' -> C = C' /\ D = D').
  {
  intros A B C D C' D' HAB HC HD HC' HD' HBet HBet' HLe.
  assert (HAD : A <> D) by (intro; treat_equalities; auto).
  assert (HAD' : A <> D') by (intro; treat_equalities; auto).
  assert (HBD : B <> D) by (intro; treat_equalities; auto).
  assert (HBD' : B <> D') by (intro; treat_equalities; auto).
  assert (HLe1 : lessEqual A D A D')
    by (apply bet2_le2__le1346 with C C'; Between;
        apply l5_6 with A C A C'; Cong).
  assert (HLe2 : lessEqual B D B D')
    by (apply l5_6 with A C A C';
        [auto|apply cong_transitivity with C D
         |apply cong_transitivity with C' D']; Cong).
  assert (HOut1 : onRay A D D')
    by (apply l6_7 with B; [apply bet_out|apply l6_6, bet_out]; auto).
  assert (HOut2 : onRay B D D')
    by (apply l6_7 with A; [apply bet_out|apply l6_6, bet_out]; Between).
  assert (HBet1 : betweenNonStrict A D D') by (apply l6_13_1; auto).
  assert (HBet2 : betweenNonStrict B D D') by (apply l6_13_1; auto).
  assert (HDD' : D = D'); [|subst; split; [apply l7_17 with A D'|]; auto].
  apply between_equality with B; Between.
  apply between_exchange3 with A; auto.
  }
intros A B C D C' D' [[HB1 [HB2 [HB3 HB4]]]
                      [HC1 [HC2 [[HB1' [HB2' [HB3' HB4']]] [HC1' HC2']]]]].
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; auto|].
destruct (le_cases A C A C') as [HLe|HLe].
- apply HW with A B; try split; assumption.
- destruct (HW A B C' D' C D) as [HC HD]; [try split; assumption..|].
  split; symmetry; assumption.
Qed.

(********)
(* Main *)
(********)

Theorem SegmTrisectExistenceUniqueness : forall A B,
  exists! C D, Bet_4 A C D B /\ congruent A C C D /\ congruent C D D B.
Proof.
intros A B.
destruct (SegmTrisectExistence A B) as [C [D HCD]].
exists C; split; [exists D; split; [assumption|]|].
- intros D' HCD'.
  assert (HU := SegmTrisectUniqueness A B C D C D'); tauto.
- intros C' [D' [HCD' _]].
  assert (HU := SegmTrisectUniqueness A B C D C' D'); tauto.
Qed.

(******************************)
(* First Third - Second Third *)
(******************************)

Definition SecondThird S A B :=
  betweenNonStrict A S B /\ (forall M, midpoint M A S -> congruent A M S B).

Definition FirstThird F A B :=
  betweenNonStrict A F B /\ (forall S, SecondThird S A B -> midpoint F A S).

Lemma trisect__SecondThird : forall A B C D,
  Bet_4 A C D B -> congruent A C C D -> congruent C D D B ->
  SecondThird D A B.
Proof.
intros A B C D [HBet1 [_ [HBet3 _]]] HCong1 HCong2.
split; [assumption|intros M HM].
assert (HMC : M = C) by (apply l7_17 with A D; [|split]; assumption).
subst M; apply cong_transitivity with C D; assumption.
Qed.

Lemma SecondThird__trisect : forall A B S,
  SecondThird S A B ->
  exists M, Bet_4 A M S B /\ congruent A M M S /\ congruent M S S B.
Proof.
intros A B S [HBet HS].
destruct (midpoint_existence A S) as [M HM].
assert (HCong := HS M HM).
destruct HM as [HBetM HCongM].
exists M; split; [|split; [assumption|CongR]].
repeat split; [assumption| |assumption|].
- apply between_exchange3 with A; assumption.
- apply between_exchange4 with S; assumption.
Qed.

Lemma SegmTrisectSecondThirdExistence : forall A B,
  exists T, SecondThird T A B.
Proof.
intros A B.
destruct (SegmTrisectExistence A B) as [C [D [HBet [HCong1 HCong2]]]].
exists D; apply trisect__SecondThird with C; assumption.
Qed.

Lemma SegmTrisectSecondThirdUniqueness : forall A B C D,
  SecondThird C A B -> SecondThird D A B -> C = D.
Proof.
intros A B C D HC HD.
destruct (SecondThird__trisect A B C HC) as [M1 HM1].
destruct (SecondThird__trisect A B D HD) as [M2 HM2].
assert (HU := SegmTrisectUniqueness A B M1 C M2 D); tauto.
Qed.

Ltac secondthird S A B :=
  let T := fresh in assert (T := SegmTrisectSecondThirdExistence A B);
  ex_and T S.

Tactic Notation "Name" ident(T) "the" "second_third" "of" ident(A)
  "and" ident(B) :=
  secondthird T A B.

Lemma SegmTrisectFirstThirdExistence : forall A B,
  exists F, FirstThird F A B.
Proof.
intros A B.
destruct (SegmTrisectExistence A B) as [C [D [HBet [HCong1 HCong2]]]].
assert (Hdup := HBet); destruct Hdup as [HBet1 [_ [_ HBet4]]].
exists C; split; [assumption|intros S HS].
assert (HDS : D = S)
  by (apply SegmTrisectSecondThirdUniqueness with A B; [|assumption];
      apply trisect__SecondThird with C; assumption).
subst; split; assumption.
Qed.

Lemma SegmTrisectFirstThirdUniqueness : forall A B C D,
  FirstThird C A B -> FirstThird D A B -> C = D.
Proof.
intros A B C D [_ HC] [_ HD].
destruct (SegmTrisectSecondThirdExistence A B) as [S HS].
apply l7_17 with A S; [apply HC|apply HD]; assumption.
Qed.

End Segment_Trisection.