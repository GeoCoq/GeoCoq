Require Export GeoCoq.Main.Tarski_dev.Ch15_lengths.

Section T16.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma grid_exchange_axes : forall O E S U1 U2,
  Cs O E S U1 U2 -> Cs O E S U2 U1.
Proof.
intros O E S U1 U2 HCs.
destruct HCs as [HDiff [HCong1 [HCong2 HPer]]].
repeat (split; Perp).
Qed.

(** Lemma 16.2 in dimension 2. *)

Lemma Cs_not_Col : forall O E S U1 U2, Cs O E S U1 U2 -> ~ collinear U1 S U2.
Proof.
intros O E S U1 U2 [HOE [HC1 [HC2 HPer]]].
assert_diffs; apply per_not_col; Perp.
Qed.

(** As we are in dimension 2, we skip 16.3
    which is only needed to prove 16.4 in dimension n. *)

(** Lemma 16.4 in dimension 2. *)
Lemma exists_grid : exists O E E' S U1 U2, ~ collinear O E E' /\ Cs O E S U1 U2.
Proof.
destruct lower_dim_ex as [O [I [X HNC]]].
assert (HNC' : ~ collinear O I X) by auto.
assert_diffs; destruct (ex_per_cong I O O X O I) as [J HJ]; Col; spliter.
exists O, I, X, O, I, J; repeat (split; finish).
Qed.

Lemma exists_grid_spec : exists S U1 U2, Cs PA PB S U1 U2.
Proof.
assert (HNC : ~ collinear PA PB PC) by (apply lower_dim).
assert_diffs.
destruct (ex_per_cong PB PA PA PC PA PB) as [J [HP [HCong HOS]]];
[auto|auto|Col|Col|].
exists PA, PB, J; split; [|split; [|split]]; [auto|Cong..|Perp].
Qed.

Lemma coord_exchange_axes : forall O E S U1 U2 P X Y,
  Cd O E S U1 U2 P X Y -> Cd O E S U2 U1 P Y X.
Proof.
intros O E S U1 U2 P X Y [HCs [_ [HPX HPY]]].
split; [apply grid_exchange_axes; assumption|].
split; [apply all_coplanar|split; assumption].
Qed.

(** Lemma 16.6 in dimension 2. *)
Lemma Cd_Col : forall O E S U1 U2 P X Y,
  Cd O E S U1 U2 P X Y -> collinear O E X /\ collinear O E Y.
Proof.
intros O E S U1 U2 P X Y [_ [_ [[PX [HPX HCong1]] [PY [HPY HCong2]]]]].
split; [apply l4_13 with S U1 PX|apply l4_13 with S U2 PY]; Cong;
apply projp_col with P; assumption.
Qed.

Lemma exists_coord : forall O E S U P,
  S <> U -> congruent O E S U ->
  exists PX, exists X, Projp P PX S U /\ congruentTriangles O E X S U PX.
Proof.
intros O E S U P HSU HCong.
destruct (projp_existence S U P HSU) as [PX HPX].
destruct (l4_14 S U PX O E) as [X HCong'];
[apply projp_col with P; assumption|Cong|].
exists PX, X; split; [assumption|apply cong_3_sym; assumption].
Qed.

(** Lemma 16.7 in dimension 2. *)
Lemma coordinates_of_point : forall O E S U1 U2 P,
  Cs O E S U1 U2 -> exists X, exists Y, Cd O E S U1 U2 P X Y.
Proof.
intros O E S U1 U2 P HCs.
assert (Hdup := HCs); destruct Hdup as [HOE [HCong1 [HCong2 _]]].
assert (HSU1 : S <> U1) by (intro; treat_equalities; auto).
assert (HSU2 : S <> U2) by (intro; treat_equalities; auto).
destruct (exists_coord O E S U1 P HSU1 HCong1) as [PX [X HX]].
destruct (exists_coord O E S U2 P HSU2 HCong2) as [PY [Y HY]].
exists X, Y; split; [assumption|].
split; [apply all_coplanar|split; [exists PX|exists PY]; assumption].
Qed.

Lemma point_of_coordinates_origin : forall O E S U1 U2,
  Cs O E S U1 U2 -> Cd O E S U1 U2 S O O.
Proof.
intros O E S U1 U2 HCs.
assert (Hdup := HCs); destruct Hdup as [HOE [HCong1 [HCong2 _]]].
split; [assumption|split; [apply all_coplanar|]].
assert_diffs; split; exists S; repeat (split; Col; Cong).
Qed.

Lemma point_of_coordinates_on_an_axis : forall O E S U1 U2 X,
  Cs O E S U1 U2 -> collinear O E X -> O <> X -> exists P, Cd O E S U1 U2 P X O.
Proof.
intros O E S U1 U2 X HCs HCol HOX.
assert (Hdup := HCs); destruct Hdup as [HOE [HCong1 [HCong2 HPer]]].
destruct (l4_14 O E X S U1 HCol HCong1) as [P HP].
assert (HColP : collinear S U1 P) by (apply l4_13 with O E X; Col).
assert (HSP : S <> P)
  by (intro HE; rewrite <- HE in HP; destruct HP as [_ [HC _]];
      treat_equalities; auto).
exists P; split; [assumption|split; [apply all_coplanar|]].
assert_diffs; split; [exists P|exists S]; repeat (split; Cong).
left; split; [Col|]; apply per_perp in HPer; [|auto..].
apply perp_col0 with S U1; Col; Perp.
Qed.

Lemma point_of_coordinates : forall O E S U1 U2 X Y,
  Cs O E S U1 U2 -> collinear O E X -> collinear O E Y ->
  exists P, Cd O E S U1 U2 P X Y.
Proof.
intros O E S U1 U2 X Y HCs HCol1 HCol2.
destruct (eq_dec_points O X) as [|HOX]; destruct (eq_dec_points O Y) as [|HOY];
treat_equalities.
- exists S; apply point_of_coordinates_origin; assumption.
- destruct (point_of_coordinates_on_an_axis O E S U2 U1 Y) as [P HP];
  [apply grid_exchange_axes; assumption|assumption..|].
  exists P; apply coord_exchange_axes; assumption.
- apply point_of_coordinates_on_an_axis; assumption.
- assert (Hdup := HCs); destruct Hdup as [HOE [HCong1 [HCong2 HPer]]].
  destruct (l4_14 O E X S U1 HCol1 HCong1) as [PX HPX].
  destruct (l4_14 O E Y S U2 HCol2 HCong2) as [PY HPY].
  assert (HColX : collinear S U1 PX) by (apply l4_13 with O E X; Col).
  assert (HColY : collinear S U2 PY) by (apply l4_13 with O E Y; Col).
  destruct (perp_exists PX S U1) as [PX' HPerp1]; [assert_diffs; auto|].
  destruct (perp_exists PY S U2) as [PY' HPerp2]; [assert_diffs; auto|].
  assert (HPerp3 : perpendicular PX PX' PY PY').
    {
    apply par_perp__perp with S U2; Perp.
    apply l12_9_2D with S U1; Perp.
    assert_diffs; apply per_perp in HPer; Perp.
    }
  destruct HPerp3 as [P [_ [_ [HColP1 [HColP2 _]]]]].
  exists P; split; [assumption|split; [apply all_coplanar|]].
  split; [exists PX|exists PY]; split; [|assumption| |assumption];
  (split; [assert_diffs; auto|]).
  + destruct (eq_dec_points P PX) as [|HPPX];
    [right; subst; split; [Col|reflexivity]|left; split; [assumption|]].
    apply perp_col0 with PX PX'; Col.
  + destruct (eq_dec_points P PY) as [|HPPY];
    [right; subst; split; [Col|reflexivity]|left; split; [assumption|]].
    apply perp_col0 with PY PY'; Col.
Qed.

Lemma eq_points_coordinates : forall O E S U1 U2 P1 X1 Y1 P2 X2 Y2,
  Cd O E S U1 U2 P1 X1 Y1 -> Cd O E S U1 U2 P2 X2 Y2 ->
  (P1 = P2 <-> (X1 = X2 /\ Y1 = Y2)).
Proof.
intros O E S U1 U2 P1 X1 Y1 P2 X2 Y2 HCd1 HCd2.
destruct (Cd_Col O E S U1 U2 P1 X1 Y1 HCd1) as [HColX HColY].
destruct HCd1 as [HCs [_ [[PX1 [HPX1 HCX1]] [PY1 [HPY1 HCY1]]]]].
destruct HCd2 as [_ [_ [[PX2 [HPX2 HCX2]] [PY2 [HPY2 HCY2]]]]].
destruct HCs as [HOE [HC1 [HC2 HPer]]].
assert (HSU1 : S <> U1) by (intro; treat_equalities; auto).
assert (HSU2 : S <> U2) by (intro; treat_equalities; auto).
split.
- intro; subst P2.
  assert (PX1 = PX2) by (apply projp_id with P1 S U1; assumption).
  assert (PY1 = PY2) by (apply projp_id with P1 S U2; assumption).
  subst PX2 PY2; split.
  + apply col_cong_3_cong_3_eq with S U1 PX1 O E;
    [auto|apply projp_col with P1; assumption|apply cong_3_sym; assumption..].
  + apply col_cong_3_cong_3_eq with S U2 PY1 O E;
    [auto|apply projp_col with P1; assumption|apply cong_3_sym; assumption..].
- intros [HX HY]; subst X2 Y2.
  assert (PX1 = PX2)
    by (apply col_cong_3_cong_3_eq with O E X1 S U1; assumption).
  assert (PY1 = PY2)
    by (apply col_cong_3_cong_3_eq with O E Y1 S U2; assumption).
  subst PX2 PY2.
  destruct (eq_dec_points P1 P2) as [|HP1P2]; [assumption|exfalso].
  assert (HPar : parallel S U1 S U2).
    {
    apply l12_9_2D with P1 P2; apply perp_sym;
    [apply projp_projp_perp with PX1|apply projp_projp_perp with PY1];
    assumption.
    }
  apply par_id in HPar; apply (per_not_col U1 S U2); Col.
Qed.

(** As we are in dimension 2, we skip 16.8 which is only needed to prove 16.11
  in dimension n. *)
Lemma l16_9_1 : forall O E E' X Y XY XMY,
  collinear O E X -> collinear O E Y -> Is_length O E E' X Y XY ->
  LeP O E E' Y X -> Diff O E E' X Y XMY ->
  XY = XMY.
Proof.
intros O E E' X Y XY XMY HCol1 HCol2 HXY HLe1 HXMY.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
assert (HCol3 : collinear O E XMY) by Ar2.
assert (HCong1 := HXMY); apply diff_sum, l15_3 in HCong1.
destruct HXY as [[_ [HCol4 [HLe2 HCong2]]]|[HF _]]; [|contradiction].
destruct (l7_20 O XY XMY) as [|HMid];
[ColR|apply cong_transitivity with X Y; Cong|assumption|].
destruct HLe1 as [HLt1|]; [|treat_equalities; auto].
destruct HLe2 as [HLt2|]; [|treat_equalities; auto].
exfalso; apply not_pos_and_neg with O E XMY.
split; [apply lt_diff_ps with E' X Y; auto|].
apply opp_pos_neg with E' XY; [apply ltP_pos with E'; auto|].
apply midpoint_opp; repeat (Col; split).
Qed.

Lemma length_eq_or_opp : forall O E E' A B L1 L2,
  Length O E E' A B L1 -> Diff O E E' A B L2 -> L1 = L2 \/ Opp O E E' L1 L2.
Proof.
intros O E E' A B L1 L2 HL1 HL2.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HColA : collinear O E A) by Ar2.
assert (HColB : collinear O E B) by Ar2.
elim (col_2_le_or_ge O E E' A B); auto; intro HLe;
[right|left; apply l16_9_1 with O E E' A B; auto; left; auto].
apply diff_opp with B A; auto.
destruct (diff_exists O E E' B A) as [D HD]; Col.
assert (L1 = D)
  by (apply l16_9_1 with O E E' B A; auto; left; apply length_sym; auto).
treat_equalities; auto.
Qed.

Lemma l16_9_2 : forall O E E' X Y XY XMY XY2 XMY2,
  collinear O E X -> collinear O E Y -> Is_length O E E' X Y XY ->
  Diff O E E' X Y XMY -> Prod O E E' XY XY XY2 -> Prod O E E' XMY XMY XMY2 ->
  XY2 = XMY2.
Proof.
intros O E E' X Y XY XMY XY2 XMY2 HCol1 HCol2 HXY HXMY HXY2 HXMY2.
destruct (diff_ar2 O E E' X Y XMY HXMY) as [HNC _].
destruct HXY as [HXY|[HOE _]]; [|subst E; exfalso; apply HNC; Col].
destruct (length_eq_or_opp O E E' X Y XY XMY HXY HXMY) as [|HOpp].
- subst XMY; apply (prod_uniqueness O E E' XY XY); assumption.
- apply (prod_uniqueness O E E' XMY XMY);
    [apply (prod_opp2 O E E' XY XY XY2)|]; assumption.
Qed.

(** Lemma 16.10 for k  = 2. *)
Lemma cong_3_2_cong_4 : forall O E I J S U X Y,
  O <> E -> collinear O E I -> collinear O E J ->
  congruentTriangles O E I S U X -> congruentTriangles O E J S U Y ->
  Cong_4 O E I J S U X Y.
Proof.
intros O E I J S U X Y HOE HCol1 HCol2 HCong1 HCong4.
destruct HCong1 as [HCong1 [HCong2 HCong3]].
destruct HCong4 as [HCong4 [HCong5 HCong6]].
repeat (split; Cong).
apply l4_16 with O E S U; Col.
repeat (split; Cong).
Qed.

(** Lemma 16.10 for k  = 3. *)
Lemma cong_3_3_cong_5: forall O E I J K S U X Y Z,
  O <> E -> collinear O E I -> collinear O E J -> collinear O E K ->
  congruentTriangles O E I S U X -> congruentTriangles O E J S U Y ->
    congruentTriangles O E K S U Z ->
  Cong_5 O E I J K S U X Y Z.
Proof.
intros O E I J K S U X Y Z HOE HCol1 HCol2 HCol3 HCong1 HCong4 HCong7.
destruct HCong1 as [HCong1 [HCong2 HCong3]].
destruct HCong4 as [HCong4 [HCong5 HCong6]].
destruct HCong7 as [HCong7 [HCong8 HCong9]].
repeat (split; Cong);
apply l4_16 with O E S U; Col; repeat (split; Cong).
Qed.

Lemma square_distance_formula_aux : forall O E E' S U1 U2 P PX PY Q QX PXQX,
  Cd O E S U1 U2 P PX PY -> Cd O E S U1 U2 Q QX PY ->
  Length O E E' PX QX PXQX -> Length O E E' Q P PXQX.
Proof.
intros O E E' S U1 U2 P PX PY Q QX PXQX HCd1 HCd2 HPXQX.
assert (HOE : O <> E) by (destruct HPXQX; assumption).
destruct (eq_dec_points P Q) as [|HPQ].
  {
  subst Q.
  assert (PX = QX)
    by (apply (eq_points_coordinates O E S U1 U2 P PX PY P QX PY); auto).
  subst QX.
  assert (O = PXQX)
    by (apply length_uniqueness with O E E' PX PX; [apply length_id_2|]; auto).
  subst PXQX; apply length_id_2; assumption.
  }
apply length_eq_cong_2 with PX QX; [assumption|].
destruct (Cd_Col O E S U1 U2 P PX PY HCd1) as [HCol1 HCol3].
destruct (Cd_Col O E S U1 U2 Q QX PY HCd2) as [HCol2 _].
destruct HCd1 as [HCs [_ [[PX' [HProjp1 HCong1]] [PY' [HProjp2 HCong2]]]]].
destruct HCd2 as [_ [_ [[QX' [HProjp3 HCong3]] [QY' [HProjp4 HCong4]]]]].
assert (HPY' : PY' = QY')
  by (apply col_cong_3_cong_3_eq with O E PY S U2; assumption).
subst QY'.
assert (HPerp1 : perpendicular P Q S U2)
  by (apply projp_projp_perp with PY'; assumption).
assert (HPerp2 : perpendicular U1 S S U2)
  by (unfold Cs in HCs; spliter; assert_diffs; apply per_perp; Perp).
assert (HPar : parallel P Q S U1) by (apply l12_9_2D with S U2; Perp).
assert (HCong : congruent PX' QX' P Q)
  by (apply (col_2_par_projp2_cong PX' P QX' Q P Q S U1); Col).
destruct (cong_3_2_cong_4 O E PX QX S U1 PX' QX')
  as [_ [_ [_ [_ [_ HCong5]]]]]; [assumption..|].
apply cong_transitivity with PX' QX'; Cong.
Qed.

Lemma square_distance_formula :
  forall O E E' S U1 U2 P Q PX PY QX QY PQ PQ2 PXMQX PYMQY PXMQX2 PYMQY2 F,
  Cd O E S U1 U2 P PX PY -> Cd O E S U1 U2 Q QX QY -> Is_length O E E' P Q PQ ->
  Prod O E E' PQ PQ PQ2 -> Diff O E E' PX QX PXMQX ->
  Prod O E E' PXMQX PXMQX PXMQX2 -> Diff O E E' PY QY PYMQY ->
  Prod O E E' PYMQY PYMQY PYMQY2 -> Sum O E E' PXMQX2 PYMQY2 F ->
  PQ2 = F.
Proof.
intros O E E' S U1 U2 P Q PX PY QX QY PQ PQ2 PXMQX PYMQY PXMQX2 PYMQY2 F.
intros HCd1 HCd2 HPQ HPQ2 HPXMQX HPXMQX2 HPYMQY HPYMQY2 HF.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (Cd_Col O E S U1 U2 P PX PY HCd1) as [HCol1 HCol3].
destruct (Cd_Col O E S U1 U2 Q QX QY HCd2) as [HCol2 HCol4].
destruct HPQ as [HPQ|[]]; [|contradiction].
destruct (is_length_exists O E E' PX QX HNC) as [PXQX [HPXQX|[]]];
[|contradiction].
destruct (is_length_exists O E E' PY QY HNC) as [PYQY [HPYQY|[]]];
[|contradiction].
destruct (prod_exists O E E' HNC PXQX PXQX) as [PXQX2 HPXQX2];
[destruct HPXQX as [_ []]; assumption..|].
destruct (prod_exists O E E' HNC PYQY PYQY) as [PYQY2 HPYQY2];
[destruct HPYQY as [_ []]; assumption..|].
assert (PXQX2 = PXMQX2)
  by (apply l16_9_2 with O E E' PX QX PXQX PXMQX; [..|left| | |]; assumption).
assert (PYQY2 = PYMQY2)
  by (apply l16_9_2 with O E E' PY QY PYQY PYMQY; [..|left| | |]; assumption).
subst PXMQX2 PYMQY2.
assert (HCs : Cs O E S U1 U2) by (destruct HCd1; assumption).
destruct (point_of_coordinates O E S U1 U2 PX QY) as [R HCd3]; [assumption..|].
apply sum_uniqueness with O E E' PXQX2 PYQY2; [|assumption].
apply sum_comm; [assumption|apply pythagoras with P Q R PYQY PXQX PQ];
[assumption| |assumption| | |assumption..].
- destruct (eq_dec_points P R) as [|HPR]; [subst; apply l8_2, l8_5|].
  destruct (eq_dec_points Q R) as [|HQR]; [subst; apply l8_5|].
  destruct HCd1 as [_ [_ [[PX' [HProjp1 HCong1]] _]]].
  destruct HCd2 as [_ [_ [_ [QY' [HProjp4 HCong4]]]]].
  destruct HCd3 as [_ [_ [[RX' [HProjp5 HCong5]] [RY' [HProjp6 HCong6]]]]].
  assert (RX' = PX')
    by (apply col_cong_3_cong_3_eq with O E PX S U1; assumption).
  assert (RY' = QY')
    by (apply col_cong_3_cong_3_eq with O E QY S U2; assumption).
  subst RX' RY'.
  assert (HPerp1 : perpendicular P R S U1)
    by (apply projp_projp_perp with PX'; assumption).
  assert (HPerp2 : perpendicular Q R S U2)
    by (apply projp_projp_perp with QY'; assumption).
  assert (HPerp3 : perpendicular U1 S S U2)
    by (unfold Cs in HCs; spliter; assert_diffs; apply per_perp; Perp).
  apply perp_per_2, perp_sym, par_perp__perp with S U1; Perp.
  apply l12_9_2D with S U2; Perp.
- apply (square_distance_formula_aux O E E' S U2 U1 R QY PX P PY);
  [apply coord_exchange_axes..|apply length_sym]; assumption.
- apply (square_distance_formula_aux O E E' S U1 U2 R PX QY Q QX); assumption.
Qed.

(** Lemma 16.12 in dimension 2. *)
Lemma characterization_of_congruence :
  forall O E E' S U1 U2
         A AX AY B BX BY C CX CY D DX DY
         AXMBX AXMBX2 AYMBY AYMBY2 AB2
         CXMDX CXMDX2 CYMDY CYMDY2 CD2,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY ->
  Cd O E S U1 U2 C CX CY -> Cd O E S U1 U2 D DX DY ->
  Diff O E E' AX BX AXMBX -> Prod O E E' AXMBX AXMBX AXMBX2 ->
  Diff O E E' AY BY AYMBY -> Prod O E E' AYMBY AYMBY AYMBY2 ->
  Sum O E E' AXMBX2 AYMBY2 AB2 ->
  Diff O E E' CX DX CXMDX -> Prod O E E' CXMDX CXMDX CXMDX2 ->
  Diff O E E' CY DY CYMDY -> Prod O E E' CYMDY CYMDY CYMDY2 ->
  Sum O E E' CXMDX2 CYMDY2 CD2 ->
  (congruent A B C D <-> AB2 = CD2).
Proof.
intros O E E' S U1 U2 A AX AY B BX BY C CX CY D DX DY.
intros AXMBX AXMBX2 AYMBY AYMBY2 AB2' CXMDX CXMDX2 CYMDY CYMDY2 CD2'.
intros HCdA HCdB HCdC HCdD HAXMBX HAXMBX2 HAYMBY HAYMBY2 HAB2.
intros HCXMDX HCXMDX2 HCYMDY HCYMDY2 HCD2.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (length_existence O E E' A B HNC) as [AB HAB].
destruct (length_existence O E E' C D HNC) as [CD HCD].
assert (HColAB : collinear O E AB) by (destruct HAB as [_ []]; assumption).
assert (HColCD : collinear O E CD) by (destruct HCD as [_ []]; assumption).
destruct (prod_exists O E E' HNC AB AB) as [AB2 HAB2']; [assumption..|].
destruct (prod_exists O E E' HNC CD CD) as [CD2 HCD2']; [assumption..|].
assert (AB2 = AB2')
  by (apply (square_distance_formula O E E' S U1 U2 A B AX AY BX BY AB AB2
                                     AXMBX AYMBY AXMBX2 AYMBY2 AB2');
      try left; assumption).
assert (CD2 = CD2')
  by (apply (square_distance_formula O E E' S U1 U2 C D CX CY DX DY CD CD2
                                     CXMDX CYMDY CXMDX2 CYMDY2 CD2');
      try left; assumption).
subst AB2' CD2'.
split.
- intro HCong.
  assert (HCong' : congruent O AB O CD).
    {
    destruct HAB as [_ [_ [_ HC1]]]; destruct HCD as [_ [_ [_ HC2]]].
    apply cong_transitivity with A B; [assumption|].
    apply cong_transitivity with C D; Cong.
    }
  destruct (l7_20 O AB CD) as [|HMid]; [ColR|assumption| |].
  + subst CD; apply prod_uniqueness with O E E' AB AB; assumption.
  + apply (prod_uniqueness O E E' CD CD); [|assumption].
    assert (HOpp : Opp O E E' AB CD)
      by (apply midpoint_opp; [repeat split; Col|assumption]).
    apply (prod_opp2 O E E' AB AB AB2); assumption.
- intro HE; subst CD2.
  destruct (eq_squares_eq_or_opp O E E' AB CD AB2) as [|HOpp];
  [assumption..| |].
  + subst CD; apply length_eq_cong_1 with O E E' AB; assumption.
  + apply opp_midpoint in HOpp; destruct HOpp as [_ HC].
    destruct HAB as [_ [_ [_ HC1]]]; destruct HCD as [_ [_ [_ HC2]]].
    apply cong_transitivity with O AB; [Cong|].
    apply cong_transitivity with O CD; Cong.
Qed.

Lemma bet_betCood_aux : forall O E S U1 U2 A AX AY B BX BY C CX CY,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  betweenNonStrict A B C ->
  betweenNonStrict AX BX CX.
Proof.
intros O E S U1 U2 A AX AY B BX BY C CX CY HCdA HCdB HCdC HBet.
destruct (Cd_Col O E S U1 U2 A AX AY HCdA) as [HColAX _].
destruct (Cd_Col O E S U1 U2 B BX BY HCdB) as [HColBX _].
destruct (Cd_Col O E S U1 U2 C CX CY HCdC) as [HColCX _].
destruct HCdA as [HCs [_ [[AX' [HProjpAX' HCongAX']] _]]].
destruct HCdB as [_ [_ [[BX' [HProjpBX' HCongBX']] _]]].
destruct HCdC as [_ [_ [[CX' [HProjpCX' HCongCX']] _]]].
assert (HOE : O <> E) by (destruct HCs; auto).
apply l4_6 with AX' BX' CX'; [apply projp_preserves_bet with A B C S U1; auto|].
assert (Cong_5 O E AX BX CX S U1 AX' BX' CX')
  by (apply cong_3_3_cong_5; assert_diffs; auto).
unfold Cong_5 in *; spliter; repeat (split; Cong).
Qed.

Lemma bet_betCood : forall O E S U1 U2 A AX AY B BX BY C CX CY,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  betweenNonStrict A B C ->
  betweenNonStrict AX BX CX /\ betweenNonStrict AY BY CY.
Proof.
intros O E S U1 U2 A AX AY B BX BY C CX CY HCdA HCdB HCdC HBet.
split; [apply bet_betCood_aux with O E S U1 U2 A AY B BY C CY|]; auto.
apply bet_betCood_aux with O E S U2 U1 A AX B BX C CX; auto;
apply coord_exchange_axes; auto.
Qed.

Lemma prod_opp_opp : forall O E E' T X MX Y MY,
  Prod O E E' T X Y -> Opp O E E' X MX -> Opp O E E' Y MY -> Prod O E E' T MX
    MY.
Proof.
intros O E E' T X MX Y MY HP HX HY.
apply (prod_opp_r O E E' T X Y); assumption.
Qed.

(** If T.|CX-AX| = |BX-AX| and betweenNonStrict AX BX CX, then T.(CX-AX) =
  BX-AX. *)
Lemma bet_length_prod : forall O E E' AX BX CX LB LC T BXMAX CXMAX,
  collinear O E AX -> collinear O E BX -> collinear O E CX -> betweenNonStrict
    AX BX CX ->
  Length O E E' AX BX LB -> Length O E E' AX CX LC -> Prod O E E' T LC LB ->
  Diff O E E' BX AX BXMAX -> Diff O E E' CX AX CXMAX ->
  Prod O E E' T CXMAX BXMAX.
Proof.
intros O E E' AX BX CX LB LC T BXMAX CXMAX HColA HColB HColC HBet HLB HLC HT
       HB HC.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HColT : collinear O E T)
  by (unfold Prod, Ar2 in HT; spliter; assumption).
assert (HColCXMAX : collinear O E CXMAX) by Ar2.
destruct (diff_exists O E E' AX BX) as [AXMBX HAXMBX]; [assumption..|].
destruct (diff_exists O E E' AX CX) as [AXMCX HAXMCX]; [assumption..|].
destruct (eq_dec_points AX BX) as [|HAB].
- subst BX.
  assert (BXMAX = O)
    by (apply diff_uniqueness with O E E' AX AX; [|apply diff_null]; auto).
  assert (LB = O)
    by (apply length_uniqueness with O E E' AX AX;
        [|apply length_id_2; assert_diffs]; auto).
  subst BXMAX LB; apply prod_null in HT.
  destruct HT; [subst T; apply prod_0_l; Col|subst LC].
  apply length_id_1 in HLC; subst CX.
  assert (CXMAX = O)
    by (apply diff_uniqueness with O E E' AX AX; [|apply diff_null]; auto).
  subst CXMAX; apply prod_0_r; Col.
- destruct (col_2_le_or_ge O E E' AX BX) as [[HLt|]|[HLt|]]; Col;
  try (subst; tauto).
  + assert (HLe := bet_lt12_le13 O E E' AX BX CX HBet HLt).
    assert (LB = BXMAX)
      by (apply l16_9_1 with O E E' BX AX; auto; left;
          [apply length_sym|]; auto).
    assert (LC = CXMAX)
      by (apply l16_9_1 with O E E' CX AX; auto; left; apply length_sym; auto).
    subst LB LC; auto.
  + assert (HLe := bet_lt21_le31 O E E' AX BX CX HBet HLt).
    assert (LB = AXMBX)
      by (apply l16_9_1 with O E E' AX BX; auto; left; auto).
    assert (LC = AXMCX)
      by (apply l16_9_1 with O E E' AX CX; auto; left; auto).
    subst LB LC; apply prod_opp_opp with AXMCX AXMBX; auto;
    [apply diff_opp with AX CX|apply diff_opp with AX BX]; auto.
Qed.

(** The projection on B1B2 of the projection of P on a parallel line A1A2
    is the projection of P on B1B2. *)
Lemma characterization_of_betweenness_aux : forall O E E' S U1 U2
                                                   A AX AY B BX BY C CX CY
                                                   BXMAX CXMAX AB AC T,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  Diff O E E' BX AX BXMAX -> Diff O E E' CX AX CXMAX ->
  Length O E E' A B AB -> Length O E E' A C AC ->
  Prod O E E' T AC AB ->
  betweenNonStrict A B C ->
  Prod O E E' T CXMAX BXMAX.
Proof.
intros O E E' S U1 U2 A AX AY B BX BY C CX CY BXMAX CXMAX AB AC T.
intros HCdA HCdB HCdC HBXMAX HCXMAX HAB HAC HT HBet.
assert (HNC : ~ collinear O E E') by Ar2.
destruct (Cd_Col O E S U1 U2 A AX AY HCdA) as [HColAX _].
destruct (Cd_Col O E S U1 U2 B BX BY HCdB) as [HColBX _].
destruct (Cd_Col O E S U1 U2 C CX CY HCdC) as [HColCX _].
destruct (length_existence O E E' AX BX HNC) as [LB HLB].
destruct (length_existence O E E' AX CX HNC) as [LC HLC].
apply bet_length_prod with AX BX CX LB LC; try assumption;
[apply bet_betCood_aux with O E S U1 U2 A AY B BY C CY; assumption|].
destruct HCdA as [HCs [_ [[AX' [HProjpAX' HCongAX']] _]]].
destruct HCdB as [_ [_ [[BX' [HProjpBX' HCongBX']] _]]].
destruct HCdC as [_ [_ [[CX' [HProjpCX' HCongCX']] _]]].
assert (HOE : O <> E) by (destruct HCs; auto).
destruct (cong_3_2_cong_4 O E AX BX S U1 AX' BX')
  as [_ [_ [_ [_ [_ HCong1]]]]]; [assumption..|].
destruct (cong_3_2_cong_4 O E AX CX S U1 AX' CX')
  as [_ [_ [_ [_ [_ HCong2]]]]]; [assumption..|].
apply projp_length_prod with A B C AX' BX' CX' S U1 AB AC; try assumption;
[apply length_eq_cong_2 with AX BX|apply length_eq_cong_2 with AX CX];
assumption.
Qed.


Lemma characterization_of_betweenness :
  forall O E E' S U1 U2
         A AX AY B BX BY C CX CY
         BXMAX BYMAY CXMAX CYMAY,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  Diff O E E' BX AX BXMAX -> Diff O E E' BY AY BYMAY ->
  Diff O E E' CX AX CXMAX -> Diff O E E' CY AY CYMAY ->
  (betweenNonStrict A B C <-> exists T, O <> E /\ collinear O E T /\
                           LeP O E E' O T /\ LeP O E E' T E /\
                           Prod O E E' T CXMAX BXMAX /\
                           Prod O E E' T CYMAY BYMAY).
Proof.
intros O E E' S U1 U2 A AX AY B BX BY C CX CY BXMAX BYMAY CXMAX CYMAY.
intros HCdA HCdB HCdC HBXMAX HBYMAY HCXMAX HCYMAY.
assert (HNC : ~ collinear O E E') by Ar2.
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (Cd_Col O E S U1 U2 A AX AY HCdA) as [HColAX HColAY].
destruct (length_existence O E E' A C HNC) as [AC HAC].
assert (HColAC : collinear O E AC) by (destruct HAC as [_ []]; assumption).
assert (HLe1 : LeP O E E' O AC) by (apply length_pos with A C; auto).
split; [intro HBet|intro HT].
- destruct (eq_dec_points A C) as [|HDiff2].
  + subst C; apply between_identity in HBet; subst B.
    destruct (proj1 (eq_points_coordinates O E S U1 U2 A AX AY A BX BY
                                           HCdA HCdB) eq_refl).
    subst BX BY.
    assert (BXMAX = O)
      by (apply diff_uniqueness with O E E' AX AX; [|apply diff_null]; auto).
    assert (BYMAY = O)
      by (apply diff_uniqueness with O E E' AY AY; [|apply diff_null]; auto).
    subst BXMAX BYMAY; exists O.
    split; [assumption|split; [Col|split; [apply leP_refl|]]].
    split; [apply ps_le; [assumption|left; Between]|split; apply prod_0_l; Ar2].
  + destruct (length_existence O E E' A B HNC) as [AB HAB].
    assert (HColAB : collinear O E AB) by (destruct HAB as [_ []]; assumption).
    assert (HAC0 : AC <> O)
      by (intro; subst; apply HDiff2, length_id_1 with O E E'; assumption).
    assert (HLe2 : LeP O E E' AB AC)
      by (apply length_leP_le_2 with A B A C; [..|apply l5_5_2; exists C];
          Cong).
    destruct (inv_exists O E E' AC) as [IAC HIAC]; [assumption..|].
    assert (HColIAC : collinear O E IAC)
      by (unfold Prod, Ar2 in HIAC; spliter; assumption).
    assert (HLe3 : LeP O E E' O IAC) by (apply pos_inv_pos with AC; auto).
    destruct (prod_exists O E E' HNC AB IAC) as [T HT]; [assumption..|].
    assert (HColT : collinear O E T)
      by (unfold Prod, Ar2 in HT; spliter; assumption).
    assert (HT' : Prod O E E' T AC AB)
      by (apply prod_assoc1 with AB IAC E; auto; apply prod_1_r; Col).
    exists T; split; [assumption|split; [assumption|split; [|split; [|split]]]].
    * apply compatibility_of_prod_with_order with AB IAC; auto.
      apply length_pos with A B; auto.
    * apply le_pos_prod_le with AB AC IAC; auto; apply prod_comm; auto.
    * apply characterization_of_betweenness_aux
        with S U1 U2 A AX AY B BX BY C CX CY AB AC; assumption.
    * apply characterization_of_betweenness_aux
        with S U2 U1 A AY AX B BY BX C CY CX AB AC;
      try apply coord_exchange_axes; assumption.
- destruct HT as [T [_ [HColT [HOLeT [HTLeE [HX HY]]]]]].
  destruct (prod_exists O E E' HNC T AC) as [AB HT]; [assumption..|].
  assert (HColAB : collinear O E AB)
    by (unfold Prod, Ar2 in HT; spliter; assumption).
  assert (HLe2 : LeP O E E' O AB)
    by (apply compatibility_of_prod_with_order with T AC; auto).
  assert (HLe : lessEqual O AB A C).
    {
    apply length_leP_le_1 with O E E' AB AC; [repeat split; Cong|assumption|].
    apply le_pos_prod_le with T E AC; auto; apply prod_1_l; Col.
    }
  destruct (le_bet A C O AB HLe) as [B' [HBet HCong]].
  assert (HAB : Length O E E' A B' AB) by (repeat split; Cong).
  destruct (coordinates_of_point O E S U1 U2 B') as [B'X [B'Y HCdB']];
  [destruct HCdA; assumption|].
  destruct (Cd_Col O E S U1 U2 B' B'X B'Y HCdB') as [HColB'X HColB'Y].
  destruct (diff_exists O E E' B'X AX) as [B'XMAX HB'XMAX]; [assumption..|].
  destruct (diff_exists O E E' B'Y AY) as [B'YMAY HB'YMAY]; [assumption..|].
  assert (B'XMAX = BXMAX).
    {
    apply prod_uniqueness with O E E' T CXMAX; [|assumption].
    apply characterization_of_betweenness_aux
      with S U1 U2 A AX AY B' B'X B'Y C CX CY AB AC; assumption.
    }
  assert (B'YMAY = BYMAY).
    {
    apply prod_uniqueness with O E E' T CYMAY; [|assumption].
    apply characterization_of_betweenness_aux
      with S U2 U1 A AY AX B' B'Y B'X C CY CX AB AC;
    try apply coord_exchange_axes; assumption.
    }
  subst B'XMAX B'YMAY.
  assert (B'X = BX) by (apply diff_uniquenessA with O E E' AX BXMAX; auto).
  assert (B'Y = BY) by (apply diff_uniquenessA with O E E' AY BYMAY; auto).
  subst B'X B'Y.
  assert (B' = B)
    by (rewrite eq_points_coordinates; [|apply HCdB'|apply HCdB]; auto).
  subst B'; assumption.
Qed.

Lemma same_abscissa_col : forall O E S U1 U2 A AX AY B BY C CY,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B AX BY -> Cd O E S U1 U2 C AX CY ->
  collinear A B C.
Proof.
intros O E S U1 U2 A AX AY B BY C CY HCdA HCdB HCdC.
destruct HCdA as [HCs [_ [[PXA [HProjpA HCongA]] _]]].
destruct HCdB as [_ [_ [[PXB [HProjpB HCongB]] _]]].
destruct HCdC as [_ [_ [[PXC [HProjpC HCongC]] _]]].
assert (HOE : O <> E) by (destruct HCs; assumption).
assert (HColAX : collinear O E AX)
  by (apply l4_13 with S U1 PXA; Cong; apply projp_col with A; auto).
assert (PXA = PXB)
  by (apply col_cong_3_cong_3_eq with O E AX S U1; assumption).
assert (PXA = PXC)
  by (apply col_cong_3_cong_3_eq with O E AX S U1; assumption).
subst PXB PXC.
destruct (eq_dec_points A PXA) as [|HAPXA];
[subst; apply projp2_col with S U1; assumption|].
assert (HCol1 : collinear PXA A B) by (apply projp2_col with S U1; assumption).
assert (HCol2 : collinear PXA A C) by (apply projp2_col with S U1; assumption).
ColR.
Qed.

(** If U = S.D and W = R.D, then UX.WY = UY.WX. *)
Lemma prod_cross : forall O E E' S R DX DY UX UY WX WY P Q,
  Prod O E E' S DX UX -> Prod O E E' S DY UY ->
  Prod O E E' R DX WX -> Prod O E E' R DY WY ->
  Prod O E E' UX WY P -> Prod O E E' UY WX Q -> P = Q.
Proof.
intros O E E' S R DX DY UX UY WX WY P Q HUX HUY HWX HWY HP HQ.
assert (HNC : ~ collinear O E E')
  by (unfold Prod, Ar2 in HUX; spliter; assumption).
assert (HCols : collinear O E S /\ collinear O E R /\ collinear O E DX /\
                collinear O E DY)
  by (unfold Prod, Ar2 in HUX, HUY, HWX; spliter; repeat split; assumption).
destruct HCols as [HColS [HColR [HColDX HColDY]]].
destruct (prod_exists O E E' HNC DX DY) as [D2 HD2]; [assumption..|].
assert (HColD2 : collinear O E D2)
  by (unfold Prod, Ar2 in HD2; spliter; assumption).
destruct (prod_exists O E E' HNC R D2) as [K HK]; [assumption..|].
assert (HColK : collinear O E K)
  by (unfold Prod, Ar2 in HK; spliter; assumption).
destruct (prod_exists O E E' HNC S K) as [L HL]; [assumption..|].
transitivity L; [|symmetry].
- apply prod_uniqueness with O E E' UX WY; [assumption|].
  apply prod_assoc1 with S DX K; auto.
  apply prod_assoc2 with DY R D2; auto; apply prod_comm; auto.
- apply prod_uniqueness with O E E' UY WX; [assumption|].
  apply prod_assoc1 with S DY K; auto.
  apply prod_assoc2 with DX R D2; auto; apply prod_comm; auto.
Qed.

Lemma perp_same_abscissa : forall O E S U1 U2 P PX PY Q QX QY,
  Cd O E S U1 U2 P PX PY -> Cd O E S U1 U2 Q QX QY -> perpendicular P Q S U1 ->
    PX = QX.
Proof.
intros O E S U1 U2 P PX PY Q QX QY HCdP HCdQ HPerp.
destruct HCdP as [HCs [_ [[P1 [HP1 HCong1]] _]]].
destruct HCdQ as [_ [_ [[Q1 [HQ1 HCong2]] _]]].
assert (P1 = Q1) by (apply perp_projp2_eq with P Q S U1; auto); subst Q1.
apply col_cong_3_cong_3_eq with S U1 P1 O E; try apply cong_3_sym; auto;
[assert_diffs|apply projp_col with P]; auto.
Qed.

Lemma characterization_of_collinearity_aux :
  forall O E E' S U1 U2
         A AX AY B BX BY C CX CY
         AXMBX AYMBY BXMCX BYMCY XProd YProd,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  Diff O E E' AX BX AXMBX -> Diff O E E' AY BY AYMBY ->
  Diff O E E' BX CX BXMCX -> Diff O E E' BY CY BYMCY ->
  Prod O E E' AXMBX BYMCY XProd -> Prod O E E' AYMBY BXMCX YProd ->
  collinear A B C -> XProd = YProd.
Proof.
intros O E E' S U1 U2 A AX AY B BX BY C CX CY AXMBX AYMBY BXMCX BYMCY XProd
       YProd.
intros HCdA HCdB HCdC HAXMBX HAYMBY HBXMCX HBYMCY HXProd HYProd HCol.
assert (HNC : ~ collinear O E E') by Ar2.
destruct (Cd_Col O E S U1 U2 A AX AY HCdA) as [HColAX HColAY].
destruct (Cd_Col O E S U1 U2 B BX BY HCdB) as [HColBX HColBY].
destruct (Cd_Col O E S U1 U2 C CX CY HCdC) as [HColCX HColCY].
destruct (diff_exists O E E' BX AX) as [BXMAX HBXMAX]; [assumption..|].
destruct (diff_exists O E E' BY AY) as [BYMAY HBYMAY]; [assumption..|].
destruct (diff_exists O E E' CX AX) as [CXMAX HCXMAX]; [assumption..|].
destruct (diff_exists O E E' CY AY) as [CYMAY HCYMAY]; [assumption..|].
destruct (diff_exists O E E' AX CX) as [AXMCX HAXMCX]; [assumption..|].
destruct (diff_exists O E E' AY CY) as [AYMCY HAYMCY]; [assumption..|].
destruct (diff_exists O E E' CX BX) as [CXMBX HCXMBX]; [assumption..|].
destruct (diff_exists O E E' CY BY) as [CYMBY HCYMBY]; [assumption..|].
destruct (opp_exists O E E' HNC E) as [ME HME]; [Col|].
destruct HCol as [HBet|[HBet|HBet]].
- assert (HBet' := between_symmetry A B C HBet).
  apply (characterization_of_betweenness O E E' S U1 U2 A AX AY B BX BY C CX
           CY BXMAX BYMAY CXMAX CYMAY) in HBet; auto.
  apply (characterization_of_betweenness O E E' S U1 U2 C CX CY B BX BY A AX
           AY BXMCX BYMCY AXMCX AYMCY) in HBet'; auto.
  destruct HBet as [T [_ [_ [_ [_ [HTX HTY]]]]]].
  destruct HBet' as [T' [_ [_ [_ [_ [HT'X HT'Y]]]]]].
  apply prod_cross with O E E' T T' AXMCX AYMCY AXMBX AYMBY BXMCX BYMCY; auto;
  [apply prod_opp_opp with CXMAX BXMAX|apply prod_opp_opp with CYMAY BYMAY];
  auto; [apply diff_opp with CX AX|apply diff_opp with BX AX
        |apply diff_opp with CY AY|apply diff_opp with BY AY]; auto.
- apply (characterization_of_betweenness O E E' S U1 U2 B BX BY C CX CY A AX
           AY CXMBX CYMBY AXMBX AYMBY) in HBet; auto.
  destruct HBet as [T [_ [_ [_ [_ [HTX HTY]]]]]].
  apply prod_cross with O E E' ME T BXMAX BYMAY AXMBX AYMBY BXMCX BYMCY; auto;
  [apply prod_comm, opp_prod; auto; apply diff_opp with BX AX
  |apply prod_comm, opp_prod; auto; apply diff_opp with BY AY
  |apply prod_opp_opp with AXMBX CXMBX; auto;
   [apply diff_opp with AX BX|apply diff_opp with CX BX]
  |apply prod_opp_opp with AYMBY CYMBY; auto;
   [apply diff_opp with AY BY|apply diff_opp with CY BY]]; auto.
- apply between_symmetry in HBet.
  apply (characterization_of_betweenness O E E' S U1 U2 B BX BY A AX AY C CX
           CY AXMBX AYMBY CXMBX CYMBY) in HBet; auto.
  destruct HBet as [T [_ [_ [_ [_ [HTX HTY]]]]]].
  apply prod_cross with O E E' T ME CXMBX CYMBY AXMBX AYMBY BXMCX BYMCY; auto;
  apply prod_comm, opp_prod; auto;
  [apply diff_opp with CX BX|apply diff_opp with CY BY]; auto.
Qed.

Lemma characterization_of_collinearity :
  forall O E E' S U1 U2
         A AX AY B BX BY C CX CY
         AXMBX AYMBY BXMCX BYMCY XProd YProd,
  Cd O E S U1 U2 A AX AY -> Cd O E S U1 U2 B BX BY -> Cd O E S U1 U2 C CX CY ->
  Diff O E E' AX BX AXMBX -> Diff O E E' AY BY AYMBY ->
  Diff O E E' BX CX BXMCX -> Diff O E E' BY CY BYMCY ->
  Prod O E E' AXMBX BYMCY XProd -> Prod O E E' AYMBY BXMCX YProd ->
  (collinear A B C <-> XProd = YProd).
Proof.
intros O E E' S U1 U2 A AX AY B BX BY C CX CY AXMBX AYMBY BXMCX BYMCY XProd
       YProd.
intros HCdA HCdB HCdC HAXMBX HAYMBY HBXMCX HBYMCY HXProd HYProd.
split; [apply characterization_of_collinearity_aux with O E E' S U1 U2
          AX AY BX BY CX CY AXMBX AYMBY BXMCX BYMCY; auto|].
intro; subst YProd.
assert (HNC : ~ collinear O E E') by Ar2.
destruct (Cd_Col O E S U1 U2 A AX AY HCdA) as [HColAX HColAY].
destruct (Cd_Col O E S U1 U2 B BX BY HCdB) as [HColBX HColBY].
destruct (Cd_Col O E S U1 U2 C CX CY HCdC) as [HColCX HColCY].
destruct (eq_dec_points AXMBX O) as [|HDiff].
- subst AXMBX.
  apply diff_null_eq in HAXMBX; apply prod_O_l_eq in HXProd; subst BX XProd.
  apply prod_null in HYProd; destruct HYProd; [subst AYMBY|subst BXMCX].
  + apply diff_null_eq in HAYMBY; subst BY.
    assert (A = B)
      by (rewrite eq_points_coordinates; [|apply HCdA|apply HCdB]; auto).
    subst; Col.
  + apply diff_null_eq in HBXMCX; subst CX.
    apply same_abscissa_col with O E S U1 U2 AX AY BY CY; auto.
- assert (HCs : Cs O E S U1 U2) by (destruct HCdA; auto).
  assert (HSU1 : S <> U1)
    by (destruct HCs as [HOE [HCong _]]; assert_diffs; auto).
  destruct (perp_exists C S U1 HSU1) as [C' HPerp].
  destruct (par_dec A B C C') as [HPar|HNPar].
  + exfalso; apply HDiff, diff_uniqueness with O E E' AX AX;
    [|apply diff_null; Col].
    assert (AX = BX); [|treat_equalities; auto].
    apply perp_same_abscissa with O E S U1 U2 A AY B BY; auto.
    apply par_perp__perp with C C'; Par.
  + destruct (not_par_inter_exists A B C C' HNPar) as [D [HCol1 HCol2]].
    destruct (coordinates_of_point O E S U1 U2 D HCs) as [DX [DY HCdD]].
    assert (CX = DX); [|subst DX].
      {
      destruct (eq_dec_points C D) as [|HCD]; [subst D|].
      - destruct (eq_points_coordinates O E S U1 U2 C CX CY C DX DY HCdC HCdD);
        tauto.
      - apply perp_same_abscissa with O E S U1 U2 C CY D DY; auto.
        apply perp_col with C'; Col.
      }
    destruct (Cd_Col O E S U1 U2 D CX DY HCdD) as [_ HColDY].
    destruct (diff_exists O E E' BY DY) as [BYMDY HBYMDY]; [assumption..|].
    assert (HColAXMBX : collinear O E AXMBX) by Ar2.
    assert (HColBYMDY : collinear O E BYMDY) by Ar2.
    destruct (prod_exists O E E' HNC AXMBX BYMDY) as [XProd' HXProd'];
    [assumption..|].
    assert (XProd' = XProd); [|subst XProd'].
      {
      apply characterization_of_collinearity_aux with O E E' S U1 U2
        A AX AY B BX BY D CX DY AXMBX AYMBY BXMCX BYMDY; Col.
      }
    assert (BYMDY = BYMCY)
      by (apply prod_uniquenessB with O E E' AXMBX XProd; auto).
    subst BYMDY.
    assert (DY = CY) by (apply diff_uniquenessB with O E E' BY BYMCY; auto).
    subst DY.
    assert (D = C)
      by (rewrite eq_points_coordinates; [|apply HCdD|apply HCdC]; auto).
    subst D; Col.
Qed.

End T16.