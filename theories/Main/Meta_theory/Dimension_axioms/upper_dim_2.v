Require Export GeoCoq.Main.Annexes.plane.

Section Upper_dim.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition upper_dim_axiom := forall A B C P Q : Tpoint,
  P <> Q -> congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).

Definition all_coplanar_axiom := forall A B C D, Coplanar A B C D.

Lemma upper_dim_implies_per2__col :
  upper_dim_axiom ->
  forall A B C X,
    rightAngle A X C -> X <> C -> rightAngle B X C -> collinear A B X.
Proof.
intros HUD A B C X [C' [HMid1 HCong1]] HXC [C'' [HMid2 HCong2]].
assert (C' = C'') by (apply symmetric_point_uniqueness with C X; assumption).
subst C''.
assert (HCC' : C <> C') by (intro; treat_equalities; auto).
destruct HMid1 as [_ HCong3].
apply HUD with C C'; Cong.
Qed.

Lemma upper_dim_implies_col_perp2__col :
  upper_dim_axiom ->
  forall A B X Y P,
    collinear A B P -> perpendicular A B X P -> perpendicular P A Y P ->
    collinear Y X P.
Proof.
intros HUD A B X Y P HCol HPerp1 HPerp2.
assert (HPA : P <> A) by (apply perp_distinct in HPerp2; tauto).
apply upper_dim_implies_per2__col with A; [assumption| |assumption|].
- apply perp_per_1, perp_comm; Perp.
- apply perp_per_1, perp_sym, (perp_col2 A B); Col; Perp.
Qed.

Lemma upper_dim_implies_not_two_sides_one_side_aux :
  upper_dim_axiom ->
  forall A B X Y PX,
    A <> B -> PX <> A ->
    perpendicular A B X PX -> collinear A B PX ->
    ~ collinear X A B -> ~ collinear Y A B -> ~ oppositeSides A B X Y ->
    sameSide A B X Y.
Proof.
intros HUD A B X Y PX HAB HPXA HPerp HCol HNCol1 HNCol2 HNTS.
destruct (l8_21 PX A Y) as [P [T [HPerp' [HCol' HBet]]]]; [auto|].
assert (HCol'' : collinear P X PX)
  by (apply (upper_dim_implies_col_perp2__col HUD A B); assumption).
assert (HNCol3 : ~ collinear P A B)
  by (apply perp_not_col in HPerp'; intro; apply HPerp'; ColR).
assert (HTS : oppositeSides PX A P Y)
  by (repeat split; [intro; apply HNCol3; ColR|intro; apply HNCol2; ColR|
                     exists T; split; [Col|Between]]).
assert (HXPX : X <> PX) by (intro; subst; apply HNCol1; Col).
assert (HPPX : P <> PX) by (intro; subst; apply HNCol3; Col).
destruct (or_bet_out X PX P) as [HBet'|[HOut|HNCol]].
- assert (HTS' : oppositeSides PX A P X)
    by (repeat split; [intro; apply HNCol3; ColR|intro; apply HNCol1; ColR|
                       exists PX; split; [Col|Between]]).
  apply l9_8_1 with P.
  + apply (col_two_sides A PX); [Col|auto|Side].
  + apply (col_two_sides A PX); [Col|auto|Side].
- exfalso; apply HNTS.
  apply (out_two_sides_two_sides A B X Y P PX); [auto|assumption|assumption|].
  apply (col_two_sides A PX); [Col|auto|Side].
- exfalso; apply HNCol; Col.
Qed.

Lemma upper_dim_implies_not_two_sides_one_side :
  upper_dim_axiom ->
  forall A B X Y,
    ~ collinear X A B -> ~ collinear Y A B -> ~ oppositeSides A B X Y ->
    sameSide A B X Y.
Proof.
intros HUD A B X Y HNCol1 HNCol2 HNTS.
assert (HAB : A <> B) by (intro; subst; apply HNCol1; Col).
destruct (l8_18_existence A B X) as [PX [HCol HPerp]]; [Col|].
destruct (eq_dec_points PX A) as [|HPXA].
- subst PX; apply invert_one_side.
  apply (upper_dim_implies_not_two_sides_one_side_aux HUD B A X Y A);
  [auto|auto|Perp|Col|Col|Col|].
  intro; apply HNTS; Side.
- apply (upper_dim_implies_not_two_sides_one_side_aux HUD A B X Y PX);
  assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma upper_dim_implies_not_one_side_two_sides :
  upper_dim_axiom ->
  forall A B X Y,
    ~ collinear X A B -> ~ collinear Y A B -> ~ sameSide A B X Y ->
    oppositeSides A B X Y.
Proof.
intros HUD A B X Y HNCol1 HNCol2 HNOS.
destruct (two_sides_dec A B X Y) as [|HNTS]; [assumption|].
exfalso; apply HNOS, upper_dim_implies_not_two_sides_one_side; assumption.
Qed.

Lemma upper_dim_implies_one_or_two_sides :
  upper_dim_axiom ->
  forall A B X Y,
    ~ collinear X A B -> ~ collinear Y A B ->
    oppositeSides A B X Y \/ sameSide A B X Y.
Proof.
intros HUD A B X Y HNCol1 HNCol2.
destruct (two_sides_dec A B X Y) as [|HNTS]; [left; assumption|right].
apply upper_dim_implies_not_two_sides_one_side; assumption.
Qed.

Lemma upper_dim_implies_all_coplanar : upper_dim_axiom -> all_coplanar_axiom.
Proof.
intros HUD A B C D.
destruct (col_dec A B C) as [|HNCol1]; [Cop|].
destruct (col_dec A B D) as [|HNCol2]; [Cop|].
destruct (upper_dim_implies_one_or_two_sides HUD A B C D) as [HTS|HOS];
[Col|Col|apply ts__coplanar, HTS|apply os__coplanar, HOS].
Qed.

(* Unused in GeoCoq. *)
Lemma upper_dim_implies_perp2__col :
  upper_dim_axiom ->
  forall X Y Z A B,
    perpendicular X Y A B -> perpendicular X Z A B -> collinear X Y Z.
Proof.
intros HUD X Y Z A B.
apply cop_perp2__col, upper_dim_implies_all_coplanar, HUD.
Qed.

Lemma all_coplanar_implies_upper_dim : all_coplanar_axiom -> upper_dim_axiom.
Proof.
intros HAC A B C P Q.
apply cong3_cop2__col; apply HAC.
Qed.

(* Unused in GeoCoq. *)
Lemma all_coplanar_upper_dim : all_coplanar_axiom <-> upper_dim_axiom.
Proof.
split; [apply all_coplanar_implies_upper_dim|
        apply upper_dim_implies_all_coplanar].
Qed.

Lemma upper_dim_stab : ~ ~ upper_dim_axiom -> upper_dim_axiom.
Proof.
intros HNNUD A B C P Q HPQ HCong1 HCong2 HCong3.
destruct (col_dec A B C) as [|HNCol]; [assumption|exfalso].
apply HNNUD; intro HUD; apply HNCol, HUD with P Q; assumption.
Qed.

End Upper_dim.