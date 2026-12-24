(* Roland Coghetto, 29 March 2018,
                    04 April 2018.
   GNU Lesser General Public License v3.0
   See LICENSE GeoCoq 2.3.0

     MOTIVATION:

      - Existence of a rhombus (absolute geometry).
      - Unicity of rhomus with 3 points determinated (absolute geometry).

     TODO:

      29 march 2018 - In Euclidean geometry, construction of a rhombus from
                      3 determined points. DONE
                    - What about rhombus in non-euclidean geometry case ?
      04 april 2018 - MOVE all "Parallelogram"'s lemma in quadrialterals.v
                       (after modify context Tarski_2D by
                      Tarski_neutral_dec
                          in quadrilaterals.v) ?
                    - MOVE all "rhombus"'s lemma in quadrilaterals.v
                       (after modify context Tarski_2D by
                      Tarski_neutral_dec
                          in quadrilaterals.v) ?
                    - DELETE rhombus.v
                    - EXPERIMENTAL: (in quadrilaterals_inter_dec.v)
                        Lemma rmb_cong :
                          forall A B C D,
                          rhombus A B C D ->
                          congruent A B B C /\ congruent A B C D /\
                          congruent A B D A.
                        TRY MODIFY CONTEXT ? Tarski_2D_euclidean -> Tarski_2D or
                      Tarski_neutral_dec

   CHANGES: 04 april 2018, RC
   1) See JNarboux, comments about pull requests Rhombus.
   2) ADD End Rhombus_Existence_Unicity.
   2) MODIFY CONTEXT: Tarski_2D by
      Tarski_neutral_dec.
   3) ADD Existence Parallelogram, Rhombus.

*)

Require Export GeoCoq.Main.Annexes.perp_bisect.

Section Rhombus_Existence_Unicity.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma PlgLeft : forall A B C D, parallelogram A B C D -> (A <> C \/ B <> D).
Proof.
intros A B C D [HNEq _]; exact HNEq.
Qed.

(* Unused in GeoCoq. *)
Lemma PlgEquivDef : forall A B C D, (A <> C \/ B <> D) ->
  ((exists M, onCircle C M A /\ onCircle D M B /\
              betweenNonStrict C M A /\ betweenNonStrict D M B) <->
   parallelogram A B C D).
Proof.
intros A B C D HNEq; unfold onCircle; split.
- intros [M [HCong1 [HCong2 [HBet1 HBet2]]]]; split; [assumption|].
  exists M; split; split; Between; Cong.
- intros [_ [M [[HBet1 HCong1] [HBet2 HCong2]]]].
  exists M; repeat split; Between; Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma PlgAABB : forall A B, A <> B -> parallelogram A A B B.
Proof.
intros A B HAB; split; [left; assumption|].
destruct (midpoint_existence A B) as [M HM].
exists M; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma PlgEx : exists A B C D, parallelogram A B C D.
Proof.
destruct two_distinct_points as [A [B HAB]].
exists A, A, B, B; apply PlgAABB, HAB.
Qed.

(* Unused in GeoCoq. *)
Lemma RhombusEx : exists A B C D, rhombus A B C D.
Proof.
destruct two_distinct_points as [A [B HAB]].
destruct (perp_bisect_existence A B HAB) as [C1 [C2 HPB]].
assert (HCong : congruent A C1 B C1)
  by (apply perp_bisect_cong_1 with C2, HPB).
destruct (midpoint_existence A B) as [M HM].
destruct (symmetric_point_construction C1 M) as [D HD].
exists A, C1, B, D; split; [|Cong].
split; [left; assumption|exists M; split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma RhombusUnicity : forall A B C D E,
  rhombus A B C D -> rhombus A B C E -> D = E.
Proof.
intros A B C D E [[_ [M [HM1 HM2]]] _] [[_ [N [HN1 HN2]]] _].
assert (HMN : M = N) by (apply l7_17 with A C; assumption); subst N.
apply symmetric_point_uniqueness with B M; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma PlgExABC1 : forall A B C,
  A <> C -> collinear A B C -> congruent A B B C ->
  exists D, parallelogram A B C D.
Proof.
intros A B C HAC HCol HCong.
exists B; split; [left; assumption|].
exists B; split; [apply cong_col_mid; assumption|Midpoint].
Qed.

(* Unused in GeoCoq. *)
Lemma PlgExABC2 : forall A B C,
  ~ collinear A B C -> congruent A B B C -> exists D, parallelogram A B C D.
Proof.
intros A B C HNC HCong.
destruct (midpoint_existence A C) as [Y HY].
destruct (symmetric_point_construction B Y) as [D HD].
exists D; split; [left; intro; subst; apply HNC; Col|].
exists Y; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma RhombusExABC1 : forall A B C,
  A <> C -> collinear A B C -> congruent A B B C -> exists D, rhombus A B C D.
Proof.
intros A B C HAC HCol HCong.
exists B; split; [|assumption].
split; [left; assumption|].
exists B; split; [apply cong_col_mid; assumption|Midpoint].
Qed.

(* Unused in GeoCoq. *)
Lemma RhombusExABC2 : forall A B C,
  ~ collinear A B C -> congruent A B B C -> exists D, rhombus A B C D.
Proof.
intros A B C HNC HCong.
destruct (PlgExABC2 A B C HNC HCong) as [D HD].
exists D; split; assumption.
Qed.

End Rhombus_Existence_Unicity.