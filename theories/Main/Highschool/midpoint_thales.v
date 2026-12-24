(* Exercise done by David Braun under the supervision of Nicolas Magaud,
   cleaned up by Julien Narboux. *)

Require Export GeoCoq.Main.Annexes.midpoint_theorems.

Section T_42.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** If D is the symmetric point of C with respect to the midpoint O of A B,
    then A C B D is a parallelogram whose diagonals are congruent if and only
    if it is a rectangle. *)

Lemma midpoint_thales : forall O A B C : Tpoint,
  ~ collinear A B C -> midpoint O A B -> congruent O A O C ->
  rightAngle A C B.
Proof.
intros O A B C HNCol HO HCong.
destruct (symmetric_point_construction C O) as [D HD].
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
apply (rect_per2 A C B D), plg_cong_rectangle; [|..|assumption|auto].
- apply mid_plg with O; [left|..]; assumption.
- destruct HO as [HBet1 HCong1]; destruct HD as [HBet2 HCong2].
  apply l2_11 with O O; [assumption|assumption|Cong|CongR].
Qed.

Lemma midpoint_thales_reci : forall A B C O,
  rightAngle A C B -> midpoint O A B ->
  congruent O A O B /\ congruent O B O C.
Proof.
intros A B C O HPer HO.
split; [destruct HO; Cong|].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (l8_9 A C B HPer) as [|];
  [Col|subst; destruct HO; Cong|subst; treat_equalities; Cong].
- destruct (symmetric_point_construction C O) as [D HD].
  assert (HAB : A <> B) by (intro; subst; Col).
  assert (HRect : rectangle A C B D).
    {
    apply plg_per_rect;
    [split; [apply mid_plg with O; [left|..]; assumption|Col]|].
    right; left; Perp.
    }
  apply rectangle_plg_cong in HRect; [destruct HRect as [_ HCong]|..].
  assert (HCong' : congruent B O C O)
    by (apply (cong_cong_half_1 B O A C O D); [Midpoint|assumption|Cong]).
  Cong.
Qed.

End T_42.