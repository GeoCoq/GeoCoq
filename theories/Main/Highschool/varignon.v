Require Export GeoCoq.Main.Annexes.vectors.
Require Export GeoCoq.Main.Annexes.midpoint_theorems.

Section Varignon.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** The midpoints of the sides of any quadrilateral ABCD form a (possibly
    degenerate) parallelogram: the segments IK and JL have the same midpoint.
    The composition of the point reflections of centers I and J is a
    translation mapping A to C and so is the composition of the point
    reflections of centers L and K. *)

Lemma varignon_mid : forall A B C D I J K L,
  midpoint I A B -> midpoint J B C -> midpoint K C D -> midpoint L A D ->
  exists N, midpoint N I K /\ midpoint N J L.
Proof.
intros A B C D I J K L HI HJ HK HL.
destruct (symmetric_point_construction I J) as [I' HI'].
destruct (symmetric_point_construction K L) as [K' HK'].
destruct (vector_construction I I' A) as [C' HC'].
destruct (vector_construction K K' C) as [A' HA'].
assert (HC : C' = C).
  {
  apply (symmetric_point_uniqueness B J); [|assumption].
  apply (eqv_mid2__mid I I' A C' B J); assumption.
  }
assert (HA : A' = A).
  {
  apply (symmetric_point_uniqueness D L); [|Midpoint].
  apply (eqv_mid2__mid K K' C A' D L); assumption.
  }
subst C' A'.
assert (HEqV : EqV I I' K' K)
  by (apply eqv_trans with A C; [|apply eqv_sym, eqv_comm]; assumption).
apply eqv_mid_char in HEqV; [destruct HEqV as [N [HN1 HN2]]|..].
destruct (symmetric_point_construction J N) as [L' HL'].
exists N; split; [assumption|].
assert (HLL' : L' = L).
  {
  apply (l7_17 K K'); [|assumption].
  apply (symmetry_preserves_midpoint I J I' K L' K' N); assumption.
  }
subst; assumption.
Qed.

(** The only degenerate case is when both diagonals are reduced to a point. *)

Lemma varignon' : forall A B C D I J K L,
  (A <> C \/ B <> D) ->
  midpoint I A B -> midpoint J B C -> midpoint K C D -> midpoint L A D ->
  parallelogram I J K L.
Proof.
intros A B C D I J K L HNEq HI HJ HK HL.
destruct (varignon_mid A B C D I J K L HI HJ HK HL) as [N [HN1 HN2]].
split; [|exists N; split; assumption].
destruct (eq_dec_points I K) as [|HIK]; [subst K|left; assumption].
destruct (eq_dec_points J L) as [|HJL]; [subst L|right; assumption].
exfalso.
assert (HEqV1 : EqV A C D B)
  by (apply eqv_mid_char; exists I; split; assumption).
assert (HEqV2 : EqV B D A C)
  by (apply eqv_mid_char; exists J; split; Midpoint).
assert (HDB : D = B)
  by (apply eqv_opp_null, eqv_trans with A C; apply eqv_sym; assumption).
subst D; destruct HNEq as [HAC|HBB]; [|apply HBB; reflexivity].
apply HAC, (null_vector B), eqv_sym, HEqV1.
Qed.

(** The usual proof presented in classroom is based on the midpoint theorem
    and needs that I, J and K are not collinear, which is not always the case
    when the quadrilateral is not convex, and that A <> C and B <> D. The
    original proof by Varignon suffers from the same problem. It can be found
    page 138, Corollary IV:
    http://polib.univ-lille3.fr/documents/B590092101_000000011.489_IMT.pdf *)

Lemma varignon : forall A B C D I J K L,
  A <> C -> B <> D -> ~ collinear I J K ->
  midpoint I A B -> midpoint J B C -> midpoint K C D -> midpoint L A D ->
  parallelogram I J K L.
Proof.
intros A B C D I J K L HAC _ _.
apply varignon'; left; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma varignon_aux_aux : forall A B C D I J K L,
  A <> C -> J <> L ->
  midpoint I A B -> midpoint J B C -> midpoint K C D -> midpoint L A D ->
  parallelogram I J K L.
Proof.
intros A B C D I J K L HAC _.
apply varignon'; left; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma varignon_aux : forall A B C D I J K L,
  (A <> C \/ B <> D) -> J <> L ->
  midpoint I A B -> midpoint J B C -> midpoint K C D -> midpoint L A D ->
  parallelogram I J K L.
Proof.
intros A B C D I J K L HNEq _.
apply varignon', HNEq.
Qed.

End Varignon.