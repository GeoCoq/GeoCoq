Require Export GeoCoq.Main.Annexes.parallel.

Section Circle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma inc112 : forall A B, insideCircle A A B.
Proof.
unfold insideCircle; Le.
Qed.

Lemma onc212 : forall A B, onCircle B A B.
Proof.
unfold onCircle; Cong.
Qed.

Lemma onc_sym : forall A B P, onCircle P A B -> onCircle B A P.
Proof.
unfold onCircle; Cong.
Qed.

Lemma ninc__outcs : forall X O P,
  ~ insideCircle X O P -> outsideCircleStrict X O P.
Proof.
intros X O P HNIn.
apply nle__lt, HNIn.
Qed.

Lemma inc__outc : forall A B P, insideCircle P A B <-> outsideCircle B A P.
Proof.
split; trivial.
Qed.

Lemma incs__outcs : forall A B P,
  insideCircleStrict P A B <-> outsideCircleStrict B A P.
Proof.
split; trivial.
Qed.

Lemma onc__inc : forall A B P, onCircle P A B -> insideCircle P A B.
Proof.
unfold onCircle, insideCircle; Le.
Qed.

Lemma onc__outc : forall A B P, onCircle P A B -> outsideCircle P A B.
Proof.
unfold onCircle, outsideCircle; Le.
Qed.

Lemma inc_outc__onc : forall A B P,
  insideCircle P A B -> outsideCircle P A B -> onCircle P A B.
Proof.
intros A B P HIn HOut.
apply le_anti_symmetry; assumption.
Qed.

Lemma incs__inc : forall A B P,
  insideCircleStrict P A B -> insideCircle P A B.
Proof.
unfold insideCircleStrict, insideCircle; Le.
Qed.

Lemma outcs__outc : forall A B P,
  outsideCircleStrict P A B -> outsideCircle P A B.
Proof.
unfold outsideCircleStrict, outsideCircle; Le.
Qed.

Lemma incs__noutc : forall A B P,
  insideCircleStrict P A B <-> ~ outsideCircle P A B.
Proof.
intros A B P.
split; intro H; [apply lt__nle|apply nle__lt]; assumption.
Qed.

Lemma outcs__ninc : forall A B P,
  outsideCircleStrict P A B <-> ~ insideCircle P A B.
Proof.
intros A B P.
split; intro H; [apply lt__nle|apply nle__lt]; assumption.
Qed.

Lemma inc__noutcs : forall A B P,
  insideCircle P A B <-> ~ outsideCircleStrict P A B.
Proof.
intros A B P.
split; intro H; [apply le__nlt|apply nlt__le]; assumption.
Qed.

Lemma outc__nincs : forall A B P,
  outsideCircle P A B <-> ~ insideCircleStrict P A B.
Proof.
intros A B P.
split; intro H; [apply le__nlt|apply nlt__le]; assumption.
Qed.

Lemma inc_eq : forall A P, insideCircle P A A -> A = P.
Proof.
intros A P HIn.
apply le_zero with A; assumption.
Qed.

Lemma outc_eq : forall A B, outsideCircle A A B -> A = B.
Proof.
intros A B HOut.
apply le_zero with A; assumption.
Qed.

Lemma onc2__cong : forall O P A B,
  onCircle A O P -> onCircle B O P -> congruent O A O B.
Proof.
intros O P A B HA HB.
apply cong_transitivity with O P; Cong.
Qed.

End Circle.

#[global]
Hint Resolve inc112 onc212 onc_sym inc__outc onc__inc onc__outc
             inc_outc__onc incs__inc outcs__outc : circle.

Ltac Circle := auto with circle.

Ltac treat_equalities_new_circles :=
  match goal with
  | H : onCircle ?A ?A ?B |- _ =>
      apply cong_reverse_identity in H;subst B
  | H : onCircle ?B ?A ?A |- _ =>
      apply cong_identity in H;subst B
  | H : insideCircle ?B ?A ?A |- _ =>
      apply le_zero in H;subst B
  | H : outsideCircle ?A ?A ?B |- _ =>
      apply le_zero in H;subst B
  end.

Ltac treat_equalities_step_circles :=
  first [treat_equalities_step_mid|treat_equalities_new_circles].

Ltac treat_equalities :=
  repeat (first [treat_equalities_eq|treat_equalities_step_circles]; clean).

Ltac CongR :=
 let tpoint := constr:(Tpoint) in
 let cong := constr:(congruent) in
   treat_equalities; unfold onCircle, midpoint in *; spliter; Cong;
   Cong_refl tpoint cong.

Section Circle_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** If a point is strictly inside a segment of a disk, it is strictly inside
    the circle. *)

Lemma bet_inc2__incs : forall O P U V X,
  X <> U -> X <> V -> betweenNonStrict U X V ->
  insideCircle U O P -> insideCircle V O P ->
  insideCircleStrict X O P.
Proof.
intros O P U V X HUX HVX HBet HUIn HVIn.
destruct (le_cases O U O V) as [HLe|HLe].
- apply le3456_lt__lt with O V; trivial.
  apply lt_comm, (bet_le__lt U); Le.
- apply le3456_lt__lt with O U; trivial.
  apply lt_comm, (bet_le__lt V); Between; Le.
Qed.

Lemma bet_incs2__incs : forall O P U V X,
  betweenNonStrict U X V ->
  insideCircleStrict U O P -> insideCircleStrict V O P ->
  insideCircleStrict X O P.
Proof.
intros O P U V X HBet HUIn HVIn.
destruct (eq_dec_points X U) as [|HXU]; [subst; assumption|].
destruct (eq_dec_points X V) as [|HXV]; [subst; assumption|].
apply bet_inc2__incs with U V; Circle.
Qed.

(** If A and B are two points inside the circle, then all points on the segment
    AB are also in the circle, i.e. a circle is a convex figure. *)

Lemma bet_inc2__inc : forall A B U V P,
  insideCircle U A B -> insideCircle V A B -> betweenNonStrict U P V ->
  insideCircle P A B.
Proof.
intros A B U V P HU HV HBet.
destruct (eq_dec_points P U) as [|HPU]; [subst; assumption|].
destruct (eq_dec_points P V) as [|HPV]; [subst; assumption|].
apply incs__inc, bet_inc2__incs with U V; assumption.
Qed.

(** Given two points U and V on a circle, the points of the line UV which are
    inside the circle are between U and V. *)

Lemma col_inc_onc2__bet : forall A B U V P,
  U <> V -> onCircle U A B -> onCircle V A B ->
  collinear U V P -> insideCircle P A B ->
  betweenNonStrict U P V.
Proof.
intros A B U V P HUV HU HV HCol HIn.
destruct (eq_dec_points P U) as [|HPU]; [subst; Between|].
destruct (eq_dec_points P V) as [|HPV]; [subst; Between|].
assert (HCong : congruent A U A V) by (apply (onc2__cong A B); assumption).
apply out2__bet; apply not_bet_out; Col; intro HBet.
- apply (bet_le__lt P V A U); Cong.
  apply (l5_6 A P A B); Cong.
- apply (bet_le__lt P U A V); Between; Cong.
  apply (l5_6 A P A B); Cong.
Qed.

(** Given two points U and V on a circle, all points of line UV which are
    outside the segment UV are outside the circle. *)

Lemma onc2_out__outcs : forall A B U V P,
  U <> V -> onCircle U A B -> onCircle V A B -> onRay P U V ->
  outsideCircleStrict P A B.
Proof.
intros A B U V P HUV HUOn HVOn HOut.
apply outcs__ninc; intro HIn.
apply (not_bet_and_out U P V); split; [|assumption].
apply (col_inc_onc2__bet A B); Col.
Qed.

(** Given two points U and V inside a circle, all points of line UV which are
    outside the circle are outside the segment UV. *)

Lemma col_inc2_outcs__out : forall A B U V P,
  insideCircle U A B -> insideCircle V A B ->
  collinear U V P -> outsideCircleStrict P A B ->
  onRay P U V.
Proof.
intros A B U V P HUIn HVIn HCol HOut.
apply not_bet_out; Col; intro HBet.
apply outcs__ninc in HOut.
apply HOut, bet_inc2__inc with U V; assumption.
Qed.

(** If the center of a circle belongs to a chord, then it is the midpoint of
    the chord. *)

Lemma col_onc2__mid : forall A B U V,
  U <> V -> onCircle U A B -> onCircle V A B -> collinear U V A ->
  midpoint A U V.
Proof.
intros A B U V HUV HU HV HCol.
split; [apply (col_inc_onc2__bet A B); Circle|].
apply cong_transitivity with A B; Cong.
Qed.

(** Given a point U on a circle and a point P inside the circle, there is a
    point V such as UV is a chord of the circle going through P. *)

Lemma chord_completion : forall A B U P,
  onCircle U A B -> insideCircle P A B ->
  exists V, onCircle V A B /\ betweenNonStrict U P V.
Proof.
intros A B U P HOn HIn.
destruct (eq_dec_points U A) as [|HUA];
[unfold onCircle, insideCircle in *|-;
 treat_equalities; exists U; split; Circle; Between|].
assert (HA' : exists A', U <> A' /\ collinear U P A' /\ rightAngle A A' U).
  {
  destruct (col_dec U P A) as [HCol|HNCol]; [exists A; split; Col; Perp|].
  destruct (l8_18_existence U P A) as [A' [HCol HPerp]]; [assumption|].
  assert (HUA' : U <> A').
    {
    intro; treat_equalities; assert_diffs.
    destruct (l11_46 P U A) as [_ HLt]; auto; [left; Perp|].
    apply lt__nle in HLt; apply HLt, (l5_6 A P A B); Cong.
    }
  exists A'; repeat split; trivial.
  apply l8_2, perp_per_1, perp_left_comm, perp_col with P; assumption.
  }
destruct HA' as [A' [HUA' [HCol HPer]]].
destruct (symmetric_point_construction U A') as [V HV].
assert (HCong := per_double_cong A A' U V HPer HV).
assert (HVOn : onCircle V A B)
  by (apply cong_transitivity with A U; Cong).
exists V; split; [assumption|].
apply (col_inc_onc2__bet A B);
[intro; treat_equalities; auto|assumption..|assert_diffs; ColR|assumption].
Qed.

(** Given a circle, there is a point strictly outside the circle. *)

Lemma outcs_exists : forall O P, exists Q, outsideCircleStrict Q O P.
Proof.
intros O P.
destruct (eq_dec_points O P) as [|HOP].
- subst P; destruct (another_point O) as [Q HQ].
  exists Q; apply lt1123; auto.
- destruct (segment_construction O P O P) as [Q [HBet HCong]].
  exists Q; split; [finish|intro HCong'].
  assert (HPQ : P = Q) by eauto using between_cong.
  treat_equalities; intuition.
Qed.

(** Given a circle of center O and a ray OX, there is a point on the ray
    which is also strictly outside the circle. *)

Lemma outcs_exists1 : forall O P X,
  X <> O -> exists Q, onRay O X Q /\ outsideCircleStrict Q O P.
Proof.
intros O P X HOX.
destruct (segment_construction O X O P) as [Q [HQ1 HQ2]].
exists Q; split; [apply bet_out; auto|split].
- apply le_comm; exists X; split; Between; Cong.
- intro HCong; apply HOX, between_cong with Q; Between.
  apply cong_transitivity with O P; Cong.
Qed.

(** Given a circle there is a point which is strictly inside. *)

Lemma incs_exists : forall O P, O <> P -> exists Q, insideCircleStrict Q O P.
Proof.
intros O P HOP.
exists O; apply lt1123; auto.
Qed.

(** Given a circle of center O and a ray OX, there is a point on the ray
    which is also strictly inside the circle. *)

Lemma incs_exists1 : forall O P X,
  X <> O -> P <> O -> exists Q, onRay O X Q /\ insideCircleStrict Q O P.
Proof.
intros O P X HOX HOP.
destruct (midpoint_existence O P) as [M HM].
destruct (segment_construction_3 O X O M) as [Q [HQ1 HQ2]];
[auto|intro; treat_equalities; auto|].
exists Q; split; [assumption|].
apply (cong2_lt__lt O M O P); Cong.
apply mid__lt; auto.
Qed.

(** Given a circle of center O and a ray OX, there is a point on the ray which
    is also on the circle. *)

Lemma onc_exists : forall O P X,
  X <> O -> O <> P -> exists Q, onCircle Q O P /\ onRay O X Q.
Proof.
intros O P X HXO HOP.
destruct (segment_construction_2 X O O P HXO) as [Q [HQ HCong]].
exists Q; split; [Col|].
repeat split; auto.
intro; subst Q; treat_equalities; tauto.
Qed.

(** Given a circle of center O and a line OX, O is between two points of the
    line which are also on the circle. *)

Lemma diam_points : forall O P X, exists Q1 Q2,
  betweenNonStrict Q1 O Q2 /\ collinear Q1 Q2 X /\
  onCircle Q1 O P /\ onCircle Q2 O P.
Proof.
intros O P X.
destruct (eq_dec_points X O) as [|HXO].
- subst X.
  destruct (segment_construction P O O P) as [P' [HP'1 HP'2]].
  exists P, P'; repeat split; Col; Circle.
- destruct (eq_dec_points O P) as [|HOP];
  [subst P; exists O, O; repeat split; finish|].
  destruct (onc_exists O P X HXO HOP) as [Q1 [HQ1 HOut]].
  destruct (segment_construction Q1 O O Q1) as [Q2 [HBet HCong]].
  exists Q1, Q2; repeat split; Col; [ColR|].
  apply cong_transitivity with O Q1; Cong.
Qed.

(** The symmetric of a point on a circle relative to the center is also on the
    circle. *)

Lemma symmetric_oncircle : forall X Y O P,
  midpoint O X Y -> onCircle X O P -> onCircle Y O P.
Proof.
intros X Y O P HMid HOn.
apply cong_transitivity with O X; Cong.
Qed.

(** The middle of a chord together with the center of the circle and one end of
    the chord form a right angle *)

Lemma mid_onc2__per : forall O P U V X,
  onCircle U O P -> onCircle V O P -> midpoint X U V -> rightAngle O X U.
Proof.
intros O P U V X HU HV HMid.
exists V; split; [assumption|].
apply cong_transitivity with O P; Cong.
Qed.

(** Euclid Book III Prop 3 (two lemmas).
    If a straight line passing through the center of a circle bisects a
    straight line not passing through the center, then it also cuts it at
    right angles; and if it cuts it at right angles, then it also bisects it.
*)

(** The line from the center of a circle to the midpoint of a chord is
    perpendicular to the chord. *)

Lemma mid_onc2__perp : forall O P A B X,
  O <> X -> A <> B -> onCircle A O P -> onCircle B O P -> midpoint X A B ->
  perpendicular O X A B.
Proof.
intros O P A B X HOX HAB HA HB HMid.
assert (HPer : rightAngle O X A) by (apply (mid_onc2__per O P A B X); auto).
assert (HXA : X <> A) by (intro; treat_equalities; auto).
apply per_perp_in, l8_14_2_1a in HPer; [|auto..].
apply perp_sym, (perp_col _ X); [auto|Perp|Col].
Qed.

(** If a line passing through the center of a circle is perpendicular to a
    chord, then they intersect at the middle of the chord *)

Lemma col_onc2_perp__mid : forall O P A B X,
  O <> X -> A <> B -> collinear A B X ->
  onCircle A O P -> onCircle B O P -> perpendicular O X A B ->
  midpoint X A B.
Proof.
intros O P A B X HOX HAB HCol HAOn HBOn HPerp.
destruct (midpoint_existence A B) as [M HM].
assert (HXM : X = M); [|subst; assumption].
assert (HNCol : ~ collinear A B O)
  by (destruct (perp_not_col2 A B O X); Perp; Col).
apply (l8_18_uniqueness A B O); Col; Perp.
apply perp_sym, mid_onc2__perp with P; auto.
intro; subst; apply HNCol; Col.
Qed.

(** If two circles intersect at a point which is not on the line joining the
    center, then they intersect on any half-plane delimited by that line. *)

Lemma circle_circle_os : forall A B C D I P,
  onCircle I A B -> onCircle I C D -> ~ collinear A C I -> ~ collinear A C P ->
  exists Z, onCircle Z A B /\ onCircle Z C D /\ sameSide A C P Z.
Proof.
intros A B C D I P HI1 HI2 HNCol1 HNCol2.
destruct (l8_18_existence A C I) as [X [HCol HPerp]]; [assumption|].
destruct (l10_15 A C X P) as [Z0 [HPerp0 HOS0]]; [assumption..|].
assert (HXI : X <> I) by (intro; subst; apply HNCol1; Col).
assert (HXZ0 : X <> Z0)
  by (destruct (perp_distinct _ _ _ _ HPerp0) as [_ HZ0X]; auto).
destruct (l6_11_existence X X I Z0) as [Z [HOut HCong]]; [auto..|].
exists Z.
assert (HPerpZ : perpendicular A C X Z)
  by (assert_diffs; apply perp_sym, perp_col with Z0; Perp; Col).
assert (HOS : sameSide A C P Z).
  {
  apply one_side_transitivity with Z0; [assumption|].
  apply out_one_side_1 with X; [|Col|apply l6_6, HOut].
  apply one_side_not_col124 with P, HOS0.
  }
clear dependent Z0.
repeat split; [..|assumption].
- apply cong_transitivity with A I; [|assumption].
  destruct (eq_dec_points A X) as [|HAX]; [subst; assumption|].
  apply l10_12 with X X; Cong; [apply perp_per_2|apply perp_per_1];
  apply perp_left_comm, perp_col with C; auto.
- apply cong_transitivity with C I; [|assumption].
  destruct (eq_dec_points C X) as [|HCX]; [subst; assumption|].
  apply l10_12 with X X; Cong; [apply perp_per_2|apply perp_per_1];
  apply perp_left_comm, perp_col with A; Perp; Col.
Qed.

(** If two circles intersect, then they intersect on any plane containing the
    centers *)

Lemma circle_circle_cop : forall A B C D I P,
  onCircle I A B -> onCircle I C D ->
  exists Z, onCircle Z A B /\ onCircle Z C D /\ Coplanar A C P Z.
Proof.
intros A B C D I P HI1 HI2.
destruct (col_dec A C P) as [HCol|HNCol1];
[exists I; repeat split; [assumption..|exists P; left; split; Col]|].
destruct (col_dec A C I) as [HCol|HNCol2];
[exists I; repeat split; [assumption..|exists I; left; split; Col]|].
destruct (circle_circle_os A B C D I P) as [Z [HZ1 [HZ2 HOS]]];
[assumption..|].
exists Z; repeat split; Cop.
Qed.

(** A circle does not cut a line at more than two points. *)

Lemma line_circle_two_points : forall O P U V W,
  U <> V -> collinear U V W ->
  onCircle U O P -> onCircle V O P -> onCircle W O P ->
  W = U \/ W = V.
Proof.
intros O P U V W HUV HCol HUOn HVOn HWOn.
destruct (eq_dec_points W U) as [|HWU]; [left; assumption|right].
apply between_equality with U; apply col_inc_onc2__bet with O P; Col; Circle.
Qed.

(** The midpoint of a chord is strictly inside the circle. *)

Lemma onc2_mid__incs : forall O P U V M,
  U <> V -> onCircle U O P -> onCircle V O P -> midpoint M U V ->
  insideCircleStrict M O P.
Proof.
intros O P U V M HUV HUOn HVOn HM.
apply bet_inc2__incs with U V; Between; Circle;
intro; treat_equalities; auto.
Qed.

(** A point is either strictly inside, on or strictly outside a circle. *)

Lemma circle_cases : forall O P X,
  onCircle X O P \/ insideCircleStrict X O P \/ outsideCircleStrict X O P.
Proof.
intros O P X.
destruct (cong_dec O X O P) as [|HNCong]; [left; assumption|right].
destruct (le_cases O P O X); [right|left]; split; Cong.
Qed.

(** If a point is inside a circle, then it lies on a radius. *)

Lemma inc__radius : forall O P X, insideCircle X O P ->
  exists Y, onCircle Y O P /\ betweenNonStrict O X Y.
Proof.
intros O P X HIn.
destruct (eq_dec_points O P) as [|HOP];
[unfold insideCircle in HIn; treat_equalities;
 exists O; split; Circle; Between|].
destruct (eq_dec_points O X) as [|HOX];
[subst; exists P; split; Circle; Between|].
destruct (segment_construction_3 O X O P) as [Y [HY1 HY2]]; auto.
exists Y; split; [assumption|].
apply l6_13_1; [assumption|].
apply (l5_6 O X O P); Cong.
Qed.

Lemma inc_onc2_out__eq : forall O P A B C,
  insideCircle A O P -> onCircle B O P -> onCircle C O P -> onRay A B C ->
  B = C.
Proof.
intros O P A B C HA HB HC HOut.
destruct (chord_completion O P B A) as [B' [HB' HBet]]; [assumption..|].
assert (HAB : A <> B) by (destruct HOut as [HBA _]; auto).
assert (HAB' : B <> B') by (intro; treat_equalities; auto).
destruct (line_circle_two_points O P B B' C) as [|HCB'];
[auto|ColR|assumption..|auto|].
subst C; exfalso.
apply (not_bet_and_out B A B'); split; assumption.
Qed.

Lemma onc_not_center : forall O P A, O <> P -> onCircle A O P -> A <> O.
Proof.
intros O P A HOP HOn HAO.
subst; treat_equalities; auto.
Qed.

Lemma onc2_per__mid : forall O P U V M,
  U <> V -> M <> U -> onCircle U O P -> onCircle V O P ->
  collinear M U V -> rightAngle O M U ->
  midpoint M U V.
Proof.
intros O P U V M HUV HMU HU HV HCol HPer.
destruct (midpoint_existence U V) as [M' HM'].
assert (HPer' := mid_onc2__per O P U V M' HU HV HM').
destruct (col_per2_cases O M U V M') as [HMM'|HNCol];
[assumption|intro; treat_equalities; auto|assumption..|subst; assumption|].
exfalso; apply HNCol; ColR.
Qed.

(** Euclid Book III Prop 14
    Equal straight lines in a circle are equally distant from the center,
    and those which are equally distant from the center equal one another.
*)

Lemma cong_chord_cong_center : forall O P A B C D M N,
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  midpoint M A B -> midpoint N C D -> congruent A B C D ->
  congruent O N O M.
Proof.
intros O P A B C D M N HA HB HC HD HM HN HCong.
assert (HCong' : congruent M B N D)
  by (apply cong_commutativity, (cong_cong_half_1 _ _ A _ _ C); Midpoint; Cong).
destruct HM as [HBetM HCongM]; destruct HN as [HBetN HCongN].
apply cong_commutativity, cong_symmetry, (l4_2 A M B O C N D O).
repeat split; Cong; apply (cong_transitivity _ _ O P); Cong.
Qed.

(** variant *)

Lemma cong_chord_cong_center1 : forall O P A B C D M N,
  A <> B -> C <> D -> M <> A -> N <> C ->
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  collinear M A B -> collinear N C D ->
  rightAngle O M A -> rightAngle O N C -> congruent A B C D ->
  congruent O N O M.
Proof.
intros O P A B C D M N HAB HCD HMA HNC HA HB HC HD HColM HColN HPerM HPerN
       HCong.
apply (cong_chord_cong_center O P A B C D M N); auto;
[apply (onc2_per__mid O P A B M)|apply (onc2_per__mid O P C D N)]; assumption.
Qed.

(** Prop 7 *)

Lemma onc_sym__onc : forall O P A B X Y,
  betweenNonStrict O A B -> onCircle A O P -> onCircle B O P ->
  onCircle X O P -> reflectionStrict X Y A B ->
  onCircle Y O P.
Proof.
intros O P A B X Y HBet HA HB HX HRefl.
assert (HCong : congruent X O Y O)
  by (apply (is_image_spec_col_cong A B X Y O HRefl); Col).
apply cong_transitivity with O X; Cong.
Qed.

Lemma mid_onc__diam : forall O P A B,
  onCircle A O P -> midpoint O A B -> diameter A B O P.
Proof.
intros O P A B HA HMid.
repeat split; Between.
apply (symmetric_oncircle A); assumption.
Qed.

Lemma chord_le_diam : forall O P A B U V,
  diameter A B O P -> onCircle U O P -> onCircle V O P -> lessEqual U V A B.
Proof.
intros O P A B U V [HBet [HA HB]] HU HV.
apply (triangle_inequality_2 U O V A O B); trivial;
apply cong_transitivity with O P; Cong.
Qed.

Lemma chord_lt_diam : forall O P A B U V,
  ~ collinear O U V -> diameter A B O P -> onCircle U O P -> onCircle V O P ->
  lessThan U V A B.
Proof.
intros O P A B U V HNC HDiam HU HV.
split; [apply (chord_le_diam O P); assumption|intro HCong].
apply HNC.
destruct HDiam as [HBet [HA HB]].
destruct (midpoint_existence U V) as [O' HO'].
assert (HMid : midpoint O A B)
  by (split; [assumption|apply cong_transitivity with O P; Cong]).
assert (HCong1 : congruent A O U O')
  by (apply (cong_cong_half_1 A O B U O' V); try assumption; Cong).
assert (HCong2 : congruent B O V O')
  by (apply (cong_cong_half_2 A O B U O' V); try assumption; Cong).
apply (l4_13 O A B); [Col|].
destruct HO' as [HBet' HCong'].
repeat split; Cong; apply cong_transitivity with O P; Cong.
Qed.

Lemma inc2_le_diam: forall O P A B U V,
  diameter A B O P -> insideCircle U O P -> insideCircle V O P ->
  lessEqual U V A B.
Proof.
intros O P A B U V [HBet [HA HB]] HU HV.
destruct (segment_construction U O O V) as [W [HBetW HCongW]].
assert (HLe1 : lessEqual U V U W)
  by (apply (triangle_inequality U O); Between; Cong).
assert (HLe2 : lessEqual U W A B).
  {
  apply (bet2_le2__le O O A B U W); Between.
  - apply (l5_6 O U O P O U O A); Cong.
  - apply (l5_6 O V O P O W O B); Cong.
  }
apply (le_transitivity U V U W A B); assumption.
Qed.

Lemma onc_col_diam__eq : forall O P A B X,
  diameter A B O P -> onCircle X O P -> collinear A B X -> X = A \/ X = B.
Proof.
intros O P A B X [HBet [HA HB]] HX HCol.
destruct (eq_dec_points O P) as [|HOP];
[subst P; treat_equalities; left; reflexivity|].
destruct (eq_dec_points X B) as [|HXB]; [right; assumption|left].
assert (HCong : congruent O A O X) by (apply cong_transitivity with O P; Cong).
assert (HAB : A <> B) by (intro; treat_equalities; auto).
assert (HCol' : collinear A O X) by ColR.
destruct (l7_20 O A X HCol' HCong) as [|HMid]; [auto|exfalso].
assert (HMid' : midpoint O A B)
  by (split; [assumption|apply cong_transitivity with O P; Cong]).
apply HXB, (symmetric_point_uniqueness A O); assumption.
Qed.

Lemma bet_onc_le_a : forall O P A B T X,
  diameter A B O P -> betweenNonStrict B O T -> onCircle X O P ->
  lessEqual T A T X.
Proof.
intros O P A B T X [HBet [HA HB]] HBet' HX.
assert (HCong : congruent O X O A) by (apply cong_transitivity with O P; Cong).
destruct (eq_dec_points P O) as [|HPO]; [treat_equalities; Le|].
destruct (eq_dec_points T O) as [|HTO]; [subst T; apply cong__le; Cong|].
assert (HAO : A <> O) by (intro; treat_equalities; auto).
assert (HBO : B <> O) by (intro; treat_equalities; auto).
apply (triangle_reverse_inequality O T X A); [|Cong].
repeat split; [assumption|assumption|apply (l5_2 B); Between].
Qed.

Lemma bet_onc_lt_a : forall O P A B T X,
  diameter A B O P -> O <> P -> O <> T -> X <> A ->
  betweenNonStrict B O T -> onCircle X O P ->
  lessThan T A T X.
Proof.
intros O P A B T X HDiam HOP HOT HXA HBet HX.
split; [apply (bet_onc_le_a O P A B T X); assumption|intro HCong].
destruct HDiam as [HBetD [HA HB]].
assert (HCongA : congruent O A O X) by (apply cong_transitivity with O P; Cong).
assert (HBO : B <> O) by (intro; treat_equalities; auto).
destruct (l5_2 B O A T) as [HBet'|HBet']; Between.
- assert (HBetX : betweenNonStrict O X T)
    by (apply (l4_6 O A T O X T); [|repeat split]; Cong).
  apply HXA, (between_cong_2 O T); Cong.
- assert (HBetX : betweenNonStrict O T X)
    by (apply (l4_6 O T A O T X); [|repeat split]; Cong).
  apply HXA, (between_cong_3 O T); Cong.
Qed.

Lemma bet_onc_le_b : forall O P A B T X,
  diameter A B O P -> betweenNonStrict A O T -> onCircle X O P ->
  lessEqual T X T A.
Proof.
intros O P A B T X [HBet [HA HB]] HBet' HX.
apply (triangle_inequality T O X A); [Between|].
apply cong_transitivity with O P; Cong.
Qed.

Lemma bet_onc_lt_b : forall O P A B T X,
  diameter A B O P -> T <> O -> X <> A ->
  betweenNonStrict A O T -> onCircle X O P ->
  lessThan T X T A.
Proof.
intros O P A B T X HDiam HTO HXA HBet HX.
split; [apply (bet_onc_le_b O P A B T X); assumption|intro HCong].
destruct HDiam as [HBetD [HA HB]].
assert (HCongA : congruent O A O X) by (apply cong_transitivity with O P; Cong).
assert (HBetX : betweenNonStrict T O X)
  by (apply (l4_6 T O A T O X); [Between|repeat split; Cong]).
apply HXA, (between_cong_3 T O); Between; Cong.
Qed.

Lemma incs2_lt_diam : forall O P A B U V,
  diameter A B O P -> insideCircleStrict U O P -> insideCircleStrict V O P ->
  lessThan U V A B.
Proof.
intros O P A B U V [HBet [HA HB]] HU HV.
destruct (eq_dec_points O P) as [|HOP];
[subst P; exfalso; apply (lt__nle _ _ _ _ HU); Le|].
assert (HMid : midpoint O A B)
  by (split; [assumption|apply cong_transitivity with O P; Cong]).
assert (HAB : A <> B) by (intro; treat_equalities; auto).
assert (HLtA : lessThan A O A B) by (apply mid__lt; auto).
assert (HLtB : lessThan B O A B)
  by (apply lt_right_comm, mid__lt; Midpoint; auto).
destruct (eq_dec_points O U) as [|HOU].
- subst U.
  assert (HLt : lessThan O V O A) by (apply (cong2_lt__lt O V O P); Cong).
  apply (lt_transitivity O V O A A B); [assumption|apply lt_left_comm, HLtA].
- destruct (segment_construction U O O V) as [V' [HBet' HCong']].
  assert (HLe : lessEqual U V U V')
    by (apply (triangle_inequality U O V V' HBet'); Cong).
  assert (HLt : lessThan U V' A B).
    {
    apply (bet2_lt2__lt O O A B U V' HBet' HBet).
    - apply (cong2_lt__lt O U O P O U O A); Cong.
    - apply (cong2_lt__lt O V O P O V' O B); Cong.
    }
  apply (le1234_lt__lt U V U V' A B); assumption.
Qed.

Lemma incs_onc_diam__lt : forall O P A B U V,
  diameter A B O P -> insideCircleStrict U O P -> onCircle V O P ->
  lessThan U V A B.
Proof.
intros O P A B U V [HBet [HA HB]] HU HV.
destruct (segment_construction V O O U) as [U' [HBet' HCong']].
assert (HLt : lessThan V U' A B).
  {
  apply (bet2_lt_le__lt O O A B V U' HBet' HBet).
  - apply cong_transitivity with O P; Cong.
  - apply (cong2_lt__lt O U O P); Cong.
  }
assert (HLe : lessEqual V U V U')
  by (apply (triangle_inequality V O U U' HBet'); Cong).
apply lt_left_comm, (le1234_lt__lt V U V U'); assumption.
Qed.

Lemma diam_cong_incs__outcs : forall O P A B U V,
  diameter A B O P -> congruent A B U V -> insideCircleStrict U O P ->
  outsideCircleStrict V O P.
Proof.
intros O P A B U V HDiam HCong HU.
destruct (eq_dec_points O P) as [|HOP];
[subst P; exfalso; apply (lt__nle _ _ _ _ HU); Le|].
destruct (circle_cases O P V) as [HV|[HV|HV]]; [exfalso..|assumption].
- destruct (incs_onc_diam__lt O P A B U V HDiam HU HV) as [_ HNCong].
  apply HNCong; Cong.
- destruct (incs2_lt_diam O P A B U V HDiam HU HV) as [_ HNCong].
  apply HNCong; Cong.
Qed.

Lemma diam_uniqueness : forall O P A B X,
  diameter A B O P -> congruent A X A B -> onCircle X O P -> X = B.
Proof.
intros O P A B X [HBet [HA HB]] HCong HX.
destruct (eq_dec_points O P) as [|HOP]; [treat_equalities; auto|].
assert (HBet' : betweenNonStrict A O X)
  by (apply (l4_6 A O B A O X); [assumption|repeat split; Cong];
      apply cong_transitivity with O P; Cong).
assert (HAO : A <> O) by (intro; treat_equalities; auto).
apply (between_cong_3 A O); [assumption..|].
apply cong_transitivity with O P; Cong.
Qed.

Lemma onc3__ncol : forall O P A B C,
  A <> B -> A <> C -> B <> C ->
  onCircle A O P -> onCircle B O P -> onCircle C O P ->
  ~ collinear A B C.
Proof.
intros O P A B C HAB HAC HBC HA HB HC.
assert (HCong := onc2__cong O P).
apply (cong2__ncol O); Cong.
Qed.

Lemma diam_exists : forall O P T,
  exists A B, diameter A B O P /\ collinear A B T.
Proof.
intros O P T.
destruct (diam_points O P T) as [A [B [HBet [HCol [HA HB]]]]].
exists A, B; repeat split; assumption.
Qed.

Lemma chord_intersection : forall O P A B X Y,
  onCircle A O P -> onCircle B O P -> onCircle X O P -> onCircle Y O P ->
  oppositeSides A B X Y ->
  oppositeSides X Y A B.
Proof.
intros O P A B X Y HA HB HX HY [HNC1 [HNC2 [T [HCol HBet]]]].
repeat split;
[apply (onc3__ncol O P); Circle; intro; treat_equalities; Col..|].
exists T; split; [Col|].
assert_diffs; apply (col_inc_onc2__bet O P); Col.
apply (bet_inc2__incs O P X Y T); Circle; intro; treat_equalities; Col.
Qed.

Lemma ray_cut_chord : forall O P A B X Y,
  diameter A B O P -> onCircle X O P -> onCircle Y O P ->
  oppositeSides A B X Y -> sameSide X Y O A ->
  oppositeSides X Y O B.
Proof.
intros O P A B X Y [HBet [HA HB]] HX HY HTS HOS.
apply (l9_8_2 X Y A O B); [|Side].
apply (chord_intersection O P); assumption.
Qed.

Lemma center_col__diam : forall O P A B,
  A <> B -> collinear O A B -> onCircle A O P -> onCircle B O P ->
  diameter A B O P.
Proof.
intros O P A B HAB HCol HA HB.
split; [|split; assumption].
assert (HCong : congruent O A O B) by (apply cong_transitivity with O P; Cong).
destruct (l7_20 O A B) as [|HMid]; [Col|assumption|contradiction|Between].
Qed.

Lemma diam__midpoint : forall O P A B, diameter A B O P -> midpoint O A B.
Proof.
intros O P A B [HBet [HA HB]].
split; [assumption|].
apply cong_transitivity with O P; Cong.
Qed.

Lemma diam_sym : forall O P A B, diameter A B O P -> diameter B A O P.
Proof.
intros O P A B [HBet [HA HB]].
repeat split; Between.
Qed.

Lemma diam_end_uniqueness : forall O P A B C,
  diameter A B O P -> diameter A C O P -> B = C.
Proof.
intros O P A B C HB HC.
apply diam__midpoint in HB; apply diam__midpoint in HC.
apply (symmetric_point_uniqueness A O); Midpoint.
Qed.

Lemma center_onc2_mid__ncol : forall O P A B M,
  ~ collinear O A B -> onCircle A O P -> onCircle B O P -> midpoint M A B ->
  ~ collinear A O M.
Proof.
intros O P A B M HNC HA HB [HBet HCong].
destruct (eq_dec_points O P) as [|HOP]; [treat_equalities; finish|].
intro HCol; apply HNC.
assert (HAM : A <> M) by (intro; treat_equalities; Col).
ColR.
Qed.

Lemma bet_chord__diam_or_ncol : forall O P A B T,
  T <> A -> T <> B -> onCircle A O P -> onCircle B O P ->
  betweenNonStrict A T B ->
  diameter A B O P \/ ~ collinear O A T /\ ~ collinear O B T.
Proof.
intros O P A B T HTA HTB HA HB HBet.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; intuition|].
destruct (col_dec O A B) as [HCol|HNC]; [left; apply center_col__diam; Col|].
right; split; intro HCol; apply HNC; ColR.
Qed.

Lemma mid_chord__diam_or_ncol : forall O P A B T,
  A <> B -> onCircle A O P -> onCircle B O P -> midpoint T A B ->
  diameter A B O P \/ ~ collinear O A T /\ ~ collinear O B T.
Proof.
intros O P A B T HAB HA HB [HBet HCong].
apply bet_chord__diam_or_ncol;
[intro; treat_equalities; auto|intro; treat_equalities; auto|assumption..].
Qed.

Lemma cop_mid_onc2_perp__col : forall O P A B X Y,
  A <> B -> onCircle A O P -> onCircle B O P ->
  midpoint X A B -> perpendicular X Y A B -> Coplanar O A B Y ->
  collinear X Y O.
Proof.
intros O P A B X Y HAB HAOn HBOn HX HPerp HCop.
destruct (eq_dec_points O X) as [|HOX]; [subst; Col|].
apply cop_perp2__col with A B; Cop.
apply perp_left_comm, mid_onc2__perp with P; auto.
Qed.

(** The center of the circle circumscribed to a triangle is the only point
    of its plane equidistant from its vertices. *)

Lemma cong2_cop2_onc3__eq : forall O P X A B C,
  A <> B -> A <> C -> B <> C -> inscribedTriangle A B C O P ->
  congruent X A X B -> congruent X A X C -> Coplanar A B C X ->
  X = O.
Proof.
intros O P X A B C HAB HAC HBC [HAOn [HBOn [HCOn HCop]]] HCong1 HCong2 HCop1.
destruct (midpoint_existence A B) as [M1 HM1].
destruct (midpoint_existence A C) as [M2 HM2].
assert (HNCol : ~ collinear C A B) by (apply (onc3__ncol O P); auto).
destruct (l10_15 A B M1 C) as [P1 [HPerp1 HOS1]]; Col.
destruct (l10_15 A C M2 B) as [P2 [HPerp2 HOS2]]; Col.
assert (HColX1 : collinear M1 P1 X)
  by ((apply (cop_mid_onc2_perp__col X A A B); Circle; Perp);
      apply coplanar_perm_12, coplanar_trans_1 with C; Cop).
assert (HColO1 : collinear M1 P1 O)
  by ((apply (cop_mid_onc2_perp__col O P A B); Perp);
      apply coplanar_perm_12, coplanar_trans_1 with C; Cop).
apply not_col_permutation_3 in HNCol.
assert (HColX2 : collinear M2 P2 X)
  by ((apply (cop_mid_onc2_perp__col X A A C); Circle; Perp);
      apply coplanar_perm_12, coplanar_trans_1 with B; Cop).
assert (HColO2 : collinear M2 P2 O)
  by ((apply (cop_mid_onc2_perp__col O P A C); Perp);
      apply coplanar_perm_12, coplanar_trans_1 with B; Cop).
assert (HM1P1 : M1 <> P1)
  by (destruct (perp_distinct _ _ _ _ HPerp1) as [_ HP1M1]; auto).
assert (HM2P2 : M2 <> P2)
  by (destruct (perp_distinct _ _ _ _ HPerp2) as [_ HP2M2]; auto).
destruct (col_dec M1 P1 M2);
[apply (l6_21 M2 P2 M1 P1)|apply (l6_21 M1 P1 M2 P2)]; Col.
intro HCol; apply HBC.
destruct (eq_dec_points M1 M2) as [|HM1M2];
[apply (symmetric_point_uniqueness A M1); subst; assumption|].
apply l10_2_uniqueness_spec with M1 P1 A; [split; Perp; exists M1; Col|].
split; [exists M2; auto|left].
apply perp_col2 with P2 M2; Perp; ColR.
Qed.

Lemma tree_points_onc_cop : forall O P, O <> P -> exists A B C,
  A <> B /\ A <> C /\ B <> C /\ inscribedTriangle A B C O P.
Proof.
intros O P HOP.
destruct (not_col_exists O P) as [X HNCol]; [auto|].
destruct (diam_points O P X) as [B [C [HBet [HCol [HB HC]]]]].
exists P, B, C.
repeat split; Circle.
- intro; subst; apply HNCol; ColR.
- intro; subst; apply HNCol; ColR.
- intro; treat_equalities; auto.
- exists B; left; split; Col.
Qed.

Lemma tree_points_onc_cop2 : forall O P Q, O <> P -> exists A B C,
  A <> B /\ A <> C /\ B <> C /\ inscribedTriangle A B C O P /\
  Coplanar A B C Q.
Proof.
intros O P Q HOP.
destruct (eq_dec_points O Q) as [|HOQ].
- subst Q.
  destruct (tree_points_onc_cop O P HOP)
    as [A [B [C [HAB [HAC [HBC [HA [HB [HC HCop]]]]]]]]].
  exists A, B, C; repeat split; assumption.
- destruct (not_col_exists O Q) as [X HNCol]; [auto|].
  destruct (diam_points O P X) as [B [C [HBet [HCol [HB HC]]]]].
  destruct (l6_11_existence O O P Q) as [A [HOut HCong]]; [auto..|].
  exists A, B, C.
  assert (HNCol' : ~ collinear O A B)
    by (intro; unfold onCircle in *; assert_diffs; apply HNCol; ColR).
  assert_diffs; repeat split; Circle.
  + intro; subst; apply HNCol; ColR.
  + exists B; left; split; Col.
  + exists O; right; right; split; Col.
Qed.

Lemma tree_points_onc : forall O P, O <> P -> exists A B C,
  A <> B /\ A <> C /\ B <> C /\
  onCircle A O P /\ onCircle B O P /\ onCircle C O P.
Proof.
intros O P HOP.
destruct (tree_points_onc_cop O P HOP)
  as [A [B [C [HAB [HAC [HBC [HA [HB [HC _]]]]]]]]].
exists A, B, C; repeat split; assumption.
Qed.

Lemma bet_cop_onc2__ex_onc_os_out : forall O P A B C I,
  A <> I -> B <> I -> ~ collinear A B C -> ~ collinear A B O ->
  onCircle A O P -> onCircle B O P -> betweenNonStrict A I B ->
  Coplanar A B C O ->
  exists C1, onRay C1 O I /\ onCircle C1 O P /\ sameSide A B C C1.
Proof.
intros O P A B C I HAI HBI HNCol HNCol1 HA HB HBet HCop.
destruct (diam_points O P I) as [C1 [C2 [HBet1 [HCol [HC1 HC2]]]]].
assert (HTS : oppositeSides A B C1 C2).
  {
  apply (chord_intersection O P); [assumption..|].
  unfold onCircle in *; assert_diffs;
  repeat split; [intro; apply HNCol1; ColR..|exists I; split; Col].
  }
assert (HBet2 : betweenNonStrict C1 I C2).
  {
  assert_diffs; apply (col_inc_onc2__bet O P); auto.
  apply bet_inc2__inc with A B; Circle.
  }
assert (HNCol2 : ~ collinear C1 A B) by (destruct HTS; assumption).
assert (HCop1 : Coplanar A B C C1).
  {
  apply coplanar_trans_1 with O; Col; [Cop|].
  exists I; right; right; split; ColR.
  }
destruct (cop__one_or_two_sides A B C C1) as [HTS'|HOS]; Col.
- exists C2; split; [|split; [assumption|exists C1; Side]].
  apply bet2__out with C1; Between.
  + intro; treat_equalities; auto.
  + destruct HTS as [_ [HNCol3 _]]; intro; subst; apply HNCol3; Col.
- exists C1; split; [|split; assumption].
  apply bet2__out with C2; [|intro; subst; apply HNCol2; Col|assumption..].
  intro; treat_equalities; auto.
Qed.

(** Two circles are equal if and only if they have the same center and the
    same radius *)

Lemma eqc_chara : forall A B C D, EqC A B C D <-> A = C /\ congruent A B C D.
Proof.
intros A B C D; split.
- intro HEq; unfold EqC in HEq.
  assert (HCA : C = A).
    {
    destruct (eq_dec_points A B) as [|HAB].
    - subst B; unfold onCircle in HEq.
      assert (HCong : congruent A D A A) by (rewrite HEq; Cong).
      treat_equalities.
      destruct (segment_construction A C A C) as [A' [HBet HCong]].
      assert (HCong' : congruent A A' A A) by (rewrite HEq; Cong).
      treat_equalities; auto.
    - destruct (tree_points_onc_cop2 A B C HAB)
        as [B0 [B1 [B2 [HB01 [HB02 [HB12 [HIns HCop]]]]]]].
      assert (Hdup := HIns); destruct Hdup as [HB0 [HB1 [HB2 HCop']]].
      assert (HCong := onc2__cong C D).
      apply cong2_cop2_onc3__eq with B B0 B1 B2;
      try (apply HCong; apply HEq); auto.
    }
  subst C; split; [reflexivity|].
  unfold onCircle in HEq; rewrite <- (HEq B); Cong.
- intros [HAC HCong]; subst C; intro X.
  split; intro HX;
  [apply cong_transitivity with A B|apply cong_transitivity with A D]; Cong.
Qed.

(** Two circles are distinct if and only if there is a point
    belonging to the first and not to the second *)

Lemma neqc_chara : forall A B C D, A <> B ->
  ~ EqC A B C D <-> (exists X, onCircle X A B /\ ~ onCircle X C D).
Proof.
intros A B C D HAB; split.
- intro HNEq.
  destruct (eq_dec_points C A) as [|HCA].
  + subst C.
    destruct (cong_dec A B A D) as [HCong|HNCong];
    [exfalso; apply HNEq, eqc_chara; split; auto|].
    exists B; split; Circle.
  + destruct (tree_points_onc_cop2 A B C HAB)
      as [B0 [B1 [B2 [HB01 [HB02 [HB12 [HIns HCop]]]]]]].
    assert (Hdup := HIns); destruct Hdup as [HB0 [HB1 [HB2 HCop']]].
    destruct (cong_dec C B0 C D) as [HC0|HC0]; [|exists B0; auto].
    destruct (cong_dec C B1 C D) as [HC1|HC1]; [|exists B1; auto].
    destruct (cong_dec C B2 C D) as [HC2|HC2]; [|exists B2; auto].
    exfalso; apply HCA, cong2_cop2_onc3__eq with B B0 B1 B2; auto;
    apply cong_transitivity with C D; Cong.
- intros [X [HX HNX]] HEq; apply HNX, HEq, HX.
Qed.

(** The EqC predicate is an equivalence relation on ordered pairs of points *)

Lemma eqc_refl : forall A B, EqC A B A B.
Proof.
unfold EqC; tauto.
Qed.

Lemma eqc_sym : forall A B C D, EqC A B C D -> EqC C D A B.
Proof.
unfold EqC; intros A B C D HEq X.
rewrite HEq; apply eqc_refl.
Qed.

Lemma eqc_trans : forall A B C D E F,
  EqC A B C D -> EqC C D E F -> EqC A B E F.
Proof.
unfold EqC; intros A B C D E F HEq HEq' X.
rewrite HEq; apply HEq'.
Qed.

(** If two circles have three common points, then they are equal *)

(** The circle circumscribed to a triangle is unique. *)

Lemma cop2_onc6__eqc : forall A B C O P O' P',
  A <> B -> B <> C -> A <> C ->
  inscribedTriangle A B C O P -> inscribedTriangle A B C O' P' ->
  EqC O P O' P'.
Proof.
intros A B C O P O' P' HAB HBC HAC [HA [HB [HC HCop]]]
       [HA' [HB' [HC' HCop']]].
assert (HCong := onc2__cong O P).
assert (HCong' := onc2__cong O' P').
assert (HOO' : O = O') by (apply (cong4_cop2__eq A B C); Cong).
apply eqc_chara; split; [assumption|].
subst O'; apply cong_transitivity with O A; Cong.
Qed.

(** If four coplanar points belong to a same sphere, then they belong to a
    same circle. This lemma justifies our definition of Concyclic. *)

Lemma concyclic_aux : forall A B C D, concyclic A B C D -> exists O P,
  inscribedTriangle A B C O P /\ onCircle D O P.
Proof.
intros A B C D [HCop [O1 [P1 [HA [HB [HC HD]]]]]].
destruct (col_dec A B C) as [HCol|HNCol];
[exists O1, P1; repeat split; Cop|].
destruct (l11_62_existence A B C O1) as [O [HCop' HPer]].
exists O, A.
assert (HCong := onc2__cong O1 P1).
repeat split; [Circle|apply cong2_per2__cong with O1 O1; finish..|assumption|].
apply cong2_per2__cong with O1 O1; finish.
Qed.

Lemma concyclic_perm_9 : forall A B C D,
  concyclic A B C D -> concyclic B C D A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_1 : forall A B C D,
  concyclic A B C D -> concyclic A B D C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_2 : forall A B C D,
  concyclic A B C D -> concyclic A C B D.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_3 : forall A B C D,
  concyclic A B C D -> concyclic A C D B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_4 : forall A B C D,
  concyclic A B C D -> concyclic A D B C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_5 : forall A B C D,
  concyclic A B C D -> concyclic A D C B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_7 : forall A B C D,
  concyclic A B C D -> concyclic B A D C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_8 : forall A B C D,
  concyclic A B C D -> concyclic B C A D.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_10 : forall A B C D,
  concyclic A B C D -> concyclic B D A C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_11 : forall A B C D,
  concyclic A B C D -> concyclic B D C A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_12 : forall A B C D,
  concyclic A B C D -> concyclic C A B D.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_13 : forall A B C D,
  concyclic A B C D -> concyclic C A D B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_14 : forall A B C D,
  concyclic A B C D -> concyclic C B A D.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_15 : forall A B C D,
  concyclic A B C D -> concyclic C B D A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_16 : forall A B C D,
  concyclic A B C D -> concyclic C D A B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_17 : forall A B C D,
  concyclic A B C D -> concyclic C D B A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_18 : forall A B C D,
  concyclic A B C D -> concyclic D A B C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_19 : forall A B C D,
  concyclic A B C D -> concyclic D A C B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_20 : forall A B C D,
  concyclic A B C D -> concyclic D B A C.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_21 : forall A B C D,
  concyclic A B C D -> concyclic D B C A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_22 : forall A B C D,
  concyclic A B C D -> concyclic D C A B.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_perm_23 : forall A B C D,
  concyclic A B C D -> concyclic D C B A.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_gen_perm_1 : forall A B C D,
  Concyclic_gen A B C D -> Concyclic_gen B C D A.
Proof.
intros A B C D [HConc|[HCol1 [HCol2 [HCol3 HCol4]]]];
[left; apply concyclic_perm_9, HConc|right; repeat split; Col].
Qed.

Lemma concyclic_perm_6 : forall A B C D,
  concyclic A B C D -> concyclic B A C D.
Proof.
intros A B C D [HCop [O [P [HA [HB [HC HD]]]]]].
split; [Cop|exists O, P; repeat split; assumption].
Qed.

Lemma concyclic_gen_perm_2 : forall A B C D,
  Concyclic_gen A B C D -> Concyclic_gen B A C D.
Proof.
intros A B C D [HConc|[HCol1 [HCol2 [HCol3 HCol4]]]];
[left; apply concyclic_perm_6, HConc|right; repeat split; Col].
Qed.

Lemma concyclic_trans_1 : forall P Q R A B,
  ~ collinear P Q R -> concyclic P Q R A -> concyclic P Q R B ->
  concyclic Q R A B.
Proof.
intros P Q R A B HNC HConcA HConcB.
split;
[destruct HConcA as [HCopA _]; destruct HConcB as [HCopB _];
 apply coplanar_trans_1 with P; assumption|].
destruct (concyclic_aux P Q R A HConcA) as [O [M [HIns HA]]].
destruct (concyclic_aux P Q R B HConcB) as [O' [M' [HIns' HB]]].
assert (Hdup := HIns); destruct Hdup as [HP [HQ [HR _]]].
exists O, M; repeat split; trivial.
assert_diffs; apply (cop2_onc6__eqc P Q R O' M'); auto.
Qed.

Lemma concyclic_gen_trans_1 : forall P Q R A B,
  ~ collinear P Q R ->
  Concyclic_gen P Q R A -> Concyclic_gen P Q R B ->
  Concyclic_gen Q R A B.
Proof.
intros P Q R A B HNC [HConcA|HColA] [HConcB|HColB];
[|spliter; exfalso; apply HNC; Col..].
left; apply (concyclic_trans_1 P); assumption.
Qed.

Lemma concyclic_pseudo_trans : forall A B C D P Q R,
  ~ collinear P Q R ->
  concyclic P Q R A -> concyclic P Q R B -> concyclic P Q R C ->
  concyclic P Q R D ->
  concyclic A B C D.
Proof.
intros A B C D P Q R HNCol HA HB HC HD.
split;
[unfold concyclic in *; spliter;
 apply coplanar_pseudo_trans with P Q R; assumption|].
destruct (concyclic_aux P Q R A HA) as [OA [MA [HInsA HA']]].
destruct (concyclic_aux P Q R B HB) as [OB [MB [HInsB HB']]].
destruct (concyclic_aux P Q R C HC) as [OC [MC [HInsC HC']]].
destruct (concyclic_aux P Q R D HD) as [OD [MD [HInsD HD']]].
assert_diffs; exists OA, MA; repeat split;
[|apply (cop2_onc6__eqc P Q R OB MB)|apply (cop2_onc6__eqc P Q R OC MC)
 |apply (cop2_onc6__eqc P Q R OD MD)]; auto.
Qed.

Lemma concyclic_gen_pseudo_trans : forall A B C D P Q R,
  ~ collinear P Q R ->
  Concyclic_gen P Q R A ->
  Concyclic_gen P Q R B ->
  Concyclic_gen P Q R C ->
  Concyclic_gen P Q R D ->
  Concyclic_gen A B C D.
Proof.
intros A B C D P Q R HNC [HA|HA] [HB|HB] [HC|HC] [HD|HD];
[|spliter; exfalso; apply HNC; Col..].
left; apply concyclic_pseudo_trans with P Q R; assumption.
Qed.

End Circle_2.

Section Circle_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

(** The center of a circle belongs to the perpendicular bisector of each
    chord *)

Lemma mid_onc2_perp__col : forall O P A B X Y,
  A <> B -> onCircle A O P -> onCircle B O P -> midpoint X A B ->
  perpendicular X Y A B ->
  collinear X Y O.
Proof.
intros O P A B X Y HAB HAOn HBOn HX HPerp.
apply cop_mid_onc2_perp__col with P A B; [assumption..|apply all_coplanar].
Qed.

(** Euclid Book III Prop 4.
    If in a circle two straight lines which do not pass through the center
    cut one another, then they do not bisect one another. *)

Lemma mid2_onc4__eq : forall O P A B C D X,
  B <> C -> A <> B ->
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  midpoint X A C -> midpoint X B D ->
  X = O.
Proof.
intros O P A B C D X HBC HAB HA HB HC HD HMid1 HMid2.
assert (HPer1 := mid_onc2__per O P A C X HA HC HMid1).
assert (HPer2 := mid_onc2__per O P B D X HB HD HMid2).
destruct (eq_dec_points X O) as [|HXO]; [assumption|].
assert (HCol : collinear A B X) by (apply (per2__col A B O X); Perp).
destruct HMid1 as [HBet1 HCong1]; destruct HMid2 as [HBet2 HCong2].
assert (HCol1 : collinear B X D) by (apply bet_col; auto).
assert (HCol2 : collinear A X C) by ColR.
destruct (eq_dec_points A X) as [|HAX].
- subst X; treat_equalities.
  assert (HOut : outsideCircleStrict D O P)
    by (apply (onc2_out__outcs O P A B D); auto; assert_diffs; finish).
  exfalso; destruct HOut as [_ HNCong]; apply HNCong; Cong.
- assert (HCol3 : collinear A B C) by ColR.
  destruct (line_circle_two_points O P A B C) as [|]; Col;
  treat_equalities; tauto.
Qed.

(** Euclid Book III Prop 9.
    If a point is taken within a circle, and more than two equal straight
    lines fall from the point on the circle, then the point taken is the
    center of the circle. *)

Lemma cong2_onc3__eq : forall O P X A B C,
  A <> B -> A <> C -> B <> C ->
  onCircle A O P -> onCircle B O P -> onCircle C O P ->
  congruent X A X B -> congruent X A X C ->
  X = O.
Proof.
intros O P X A B C HAB HAC HBC HAOn HBOn HCOn HCong1 HCong2.
apply cong2_cop2_onc3__eq with P A B C;
[assumption..|repeat split; [assumption..|apply all_coplanar]
|assumption|assumption|apply all_coplanar].
Qed.

Lemma onc2_mid_cong_col : forall O P U V M X,
  U <> V -> onCircle U O P -> onCircle V O P -> midpoint M U V ->
  congruent U X V X ->
  collinear O X M.
Proof.
intros O P U V M X HUV HU HV HM HCong.
assert (HPer1 := mid_onc2__per O P U V M HU HV HM).
assert (HPer2 : rightAngle X M U) by (exists V; split; Cong).
apply (per2__col _ _ U); [assumption|intro; treat_equalities; auto|assumption].
Qed.

Lemma cong_onc3_cases : forall O P A X Y,
  congruent A X A Y ->
  onCircle A O P -> onCircle X O P -> onCircle Y O P ->
  X = Y \/ reflectionStrict X Y O A.
Proof.
intros O P A X Y HCong HA HX HY.
destruct (eq_dec_points X Y) as [|HXY]; [left; assumption|right].
destruct (midpoint_existence X Y) as [M HM].
assert (HPer1 : rightAngle O M X) by (apply (mid_onc2__per O P X Y M); Circle).
assert (HPer2 : rightAngle A M X) by (exists Y; split; Cong).
assert (HMX : M <> X) by (intro; treat_equalities; auto).
assert (HCol : collinear A O M) by (apply (per2__col _ _ X); assumption).
split; [exists M; finish|left].
destruct HM as [HBet HCong'].
destruct (eq_dec_points M O) as [|HMO].
- subst M.
  apply per_perp_in, perp_in_comm, l8_14_2_1a, perp_sym in HPer2;
  [|intro; treat_equalities; finish..].
  apply (perp_col X O O A Y) in HPer2; Col; Perp.
- assert (HOA : O <> A) by (intro; treat_equalities; auto).
  apply per_perp_in in HPer1; auto.
  apply perp_in_comm, l8_14_2_1a, perp_sym in HPer1.
  apply (perp_col X M M O Y) in HPer1; Col.
  apply (perp_col O M Y X A); Col; Perp.
Qed.

Lemma bet_cong_onc3_cases : forall O P A X Y T,
  T <> O -> betweenNonStrict A O T -> congruent T X T Y ->
  onCircle A O P -> onCircle X O P -> onCircle Y O P ->
  X = Y \/ reflectionStrict X Y O A.
Proof.
intros O P A X Y T HTO HBet HCong HA HX HY.
destruct (eq_dec_points O P) as [|HOP];
[subst P; treat_equalities; left; reflexivity|].
destruct (eq_dec_points T X) as [|HTX];
[subst T; treat_equalities; left; reflexivity|].
assert (HTY : T <> Y) by (intro; treat_equalities; auto).
assert (HOX : O <> X) by (intro; treat_equalities; auto).
destruct (l11_51 O T X O T Y) as [HCongA1 [HCongA2 HCongA3]];
[auto|assumption..|Cong|apply cong_transitivity with O P; Cong|assumption|].
assert (HAT : A <> T) by (intro; treat_equalities; auto).
assert (HOut : onRay T A O) by (repeat split; auto; Between).
assert (HCong' : congruent A X A Y).
  {
  apply (cong2_conga_cong A T X A T Y); Cong.
  apply (l11_10 O T X O T Y); [assumption|assumption|Out|assumption|Out].
  }
apply (cong_onc3_cases O P); assumption.
Qed.

Lemma prop_7_8 : forall O P A B T X Y,
  diameter A B O P -> betweenNonStrict A O T ->
  onCircle X O P -> onCircle Y O P -> lessEqualAngles A O X A O Y ->
  lessEqual T Y T X.
Proof.
intros O P A B T X Y HDiam HBet HX HY HLeA.
assert (Hdup := HDiam); destruct Hdup as [HBetD [HA HB]].
destruct (eq_dec_points O P) as [|HOP]; [subst P; treat_equalities; Le|].
destruct (eq_dec_points O T) as [|HOT];
[treat_equalities; apply cong__le, cong_transitivity with O P; Cong|].
destruct (cong_dec A X A Y) as [HCong|HNCong].
- destruct (cong_onc3_cases O P A X Y) as [|HRefl]; Circle;
  [treat_equalities; Le|].
  apply cong__le, cong_symmetry, cong_commutativity.
  apply (is_image_spec_col_cong O A X Y T); [assumption|Col].
- assert (HLe : lessEqual T X T A)
    by (apply (bet_onc_le_b O P A B T X HDiam HBet); Circle).
  assert (HAO : A <> O) by (intro; treat_equalities; auto).
  assert (HXO : X <> O) by (intro; treat_equalities; auto).
  assert (HYO : Y <> O) by (intro; treat_equalities; auto).
  assert (HLeA' : lessEqualAngles Y O T X O T)
    by (apply lea_comm, (l11_36 A O X A O Y T T); auto).
  apply lt__le.
  assert (HCongXY : congruent O X O Y)
    by (apply cong_transitivity with O P; Cong).
  apply (t18_18 O T X O T Y); Cong.
  split; [assumption|intro HCongA].
  assert (HCongA' : congruentAngles A O X A O Y)
    by ((apply (l11_13 T O X T O Y A A); Between); CongA).
  apply HNCong, (cong2_conga_cong A O X A O Y); Cong.
Qed.

Lemma Prop_7_8_uniqueness : forall O P A X Y Z T,
  T <> O -> X <> Y ->
  betweenNonStrict A O T -> congruent T X T Y -> congruent T X T Z ->
  onCircle A O P -> onCircle X O P -> onCircle Y O P -> onCircle Z O P ->
  Z = X \/ Z = Y.
Proof.
intros O P A X Y Z T HTO HXY HBet HCongY HCongZ HA HX HY HZ.
destruct (eq_dec_points O P) as [|HOP]; [treat_equalities; auto|].
destruct (bet_cong_onc3_cases O P A X Y T) as [|HRefl1];
[assumption..|contradiction|].
destruct (bet_cong_onc3_cases O P A X Z T) as [|HRefl2];
[assumption..|left; auto|].
destruct (bet_cong_onc3_cases O P A Y Z T) as [|HRefl3];
[assumption|assumption|apply cong_transitivity with T X; Cong
|assumption..|right; auto|].
exfalso; apply HXY, (l10_2_uniqueness_spec O A Z X Y HRefl2 HRefl3).
Qed.

Lemma chords_midpoints_col_par : forall O P A M B C N D,
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  midpoint M A B -> midpoint N C D ->
  collinear O M N -> ~ collinear O A B -> ~ collinear O C D ->
  parallel A B C D.
Proof.
intros O P A M B C N D HA HB HC HD HM HN HCol HNC1 HNC2.
destruct (eq_dec_points O P) as [|HOP]; [treat_equalities; finish|].
assert (HPerp1 : perpendicular O M A B).
  {
  apply (mid_onc2__perp O P A B M); Circle.
  - intro; treat_equalities; finish.
  - intro; treat_equalities; apply HNC1; Col.
  }
assert (HPerp2 : perpendicular O N C D).
  {
  apply (mid_onc2__perp O P C D N); Circle.
  - intro; treat_equalities; finish.
  - intro; treat_equalities; apply HNC2; Col.
  }
assert (HPerp3 : perpendicular O M C D).
  {
  apply (perp_col O N C D M); Col.
  intro; treat_equalities; apply HNC1; Col.
  }
apply (l12_9_2D A B C D O M); Perp.
Qed.

Lemma onc3_mid2__ncol : forall O P A B C A' B',
  onCircle A O P -> onCircle B O P -> onCircle C O P ->
  midpoint A' A C -> midpoint B' B C -> ~ collinear A B C ->
  ~ collinear O A' B' \/ A' = O \/ B' = O.
Proof.
intros O P A B C A' B' HA HB HC HA' HB' HNC.
destruct (eq_dec_points O P) as [|HOP]; [treat_equalities; finish|].
destruct (col_dec O A C) as [HCol1|HNC1].
- destruct (l7_20 O A C) as [HAC|HMid];
  [Col|apply cong_transitivity with O P; Cong
  |subst; exfalso; apply HNC; Col|].
  right; left; apply (l7_17 A C); assumption.
- destruct (col_dec O B C) as [HCol2|HNC2].
  + destruct (l7_20 O B C) as [HBC|HMid];
    [Col|apply cong_transitivity with O P; Cong
    |subst; exfalso; apply HNC; Col|].
    right; right; apply (l7_17 B C); assumption.
  + left; intro HCol.
    destruct (chords_midpoints_col_par O P A A' C B B' C)
      as [HPars|[HAC [HBC [HCol' _]]]]; [assumption..| |].
    * destruct HPars as [_ HNI]; apply HNI; exists C; split; Col.
    * apply HNC; Col.
Qed.

(** If the center of a circle is distinct from a point equidistant from the
    ends of a chord, then the line joining them is perpendicular to the
    chord. *)

Lemma onc2_cong__perp : forall O P A B X,
  O <> X -> A <> B -> onCircle A O P -> onCircle B O P ->
  congruent A X B X ->
  perpendicular O X A B.
Proof.
intros O P A B X HOX HAB HA HB HCong.
destruct (midpoint_existence A B) as [M HM].
assert (HCol := onc2_mid_cong_col O P A B M X HAB HA HB HM HCong).
destruct (cong_perp_or_mid A B M X) as [|[HNC HPerpAt]]; [assumption..| |].
- subst X; apply (mid_onc2__perp O P); assumption.
- apply l8_14_2_1a in HPerpAt.
  apply perp_col2 with X M; Col.
Qed.

(** Euclid Book III Prop 9.
    If a point is taken within a circle, and more than two equal straight
    lines fall from the point on the circle, then the point taken is the
    center of the circle. *)

Lemma onc4_cong2__eq : forall A B C D O P X,
  A <> B -> C <> D -> ~ parallel A B C D ->
  onCircle A O P -> onCircle B O P -> onCircle C O P -> onCircle D O P ->
  congruent A X B X -> congruent C X D X ->
  O = X.
Proof.
intros A B C D O P X HAB HCD HNPar HA HB HC HD HCong1 HCong2.
destruct (eq_dec_points O X) as [|HOX]; [assumption|exfalso].
apply HNPar, (l12_9_2D A B C D O X); apply perp_sym;
[apply (onc2_cong__perp O P)|apply (onc2_cong__perp O P)]; assumption.
Qed.

End Circle_2D.

#[global]
Hint Resolve diam_sym eqc_sym : circle.