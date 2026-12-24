(** * Theorems on triangles, circles and midpoints

    The theorems whose statement does not use [equalLineAngles],
    [equalRatios] or [sameRelativePosition]; they follow from the existing
    theorems of GeoCoq. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.

Section triangle_circle_theorems.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** ** Auxiliary lemmas *)

(** Equality case of the triangle inequality. *)
Lemma sums__col : forall A B C,
  sumSegments A B B C A C -> collinear A B C.
Proof.
intros A B C HS.
destruct (bet_dec A B C) as [HBet|HNBet]; [Col|].
exfalso.
assert (HLt : lessThan A C A C) by (apply (prop_20 B A C A C); [Between|]; apply sums_left_comm, HS).
apply (nlt A C), HLt.
Qed.

(** ** hypotenuse_is_diameter: Hypotenuse is diameter *)
Lemma hypotenuse_is_diameter : forall A B C M,
  perpendicular A B B C -> midpoint M A C -> A <> B -> A <> C -> B <> C ->
  congruent A M B M.
Proof.
intros A B C M HPerp HM HAB HAC HBC.
assert (HPer : rightAngle A B C) by (apply perp_per_2, perp_left_comm, HPerp).
assert (HC : congruent M A M B) by (apply (thales_converse_theorem A C B M); assumption).
Cong.
Qed.

(** ** diameter_is_hypotenuse: Diameter is hypotenuse *)
Lemma diameter_is_hypotenuse : forall O A B C,
  circumcenter O A B C -> collinear O A C -> ~ collinear A B C ->
  A <> O -> B <> O -> C <> O ->
  perpendicular A B B C.
Proof.
intros O A B C [HC1 [HC2 _]] HCol HNCol HAO HBO HCO.
assert_diffs.
destruct (l7_20 O A C) as [|HM]; [Col|CongR|contradiction|].
apply per_perp; auto.
apply (midpoint_thales O A C B); [Col|assumption|CongR].
Qed.

(** ** diagonals_of_parallelogram_1: Diagonals of parallelogram I *)
Lemma diagonals_of_parallelogram_1 : forall M A B C D,
  midpoint M A B -> midpoint M C D -> A <> B -> A <> C -> B <> D -> C <> D ->
  parallel A C B D.
Proof.
intros M A B C D HM1 HM2 HAB HAC HBD HCD.
destruct (col_dec A B C) as [HCol|HNCol].
- assert (HMA : M <> A)
    by (intro; subst; apply HAB, is_midpoint_id, HM1).
  destruct (eq_dec_points C M) as [|HCM];
    [subst; exfalso; apply HCD, is_midpoint_id, HM2|].
  assert (HCol1 : collinear M A B) by (apply midpoint_col, HM1).
  assert (HCol2 : collinear M C D) by (apply midpoint_col, HM2).
  right; repeat split; auto; ColR.
- apply (mid_plgs_aux A C B D M); [Col|assumption|assumption].
Qed.

(** ** diagonals_of_parallelogram_2: Diagonals of parallelogram II *)
Lemma diagonals_of_parallelogram_2 : forall M A B C D,
  midpoint M A B -> parallel A C B D -> parallel A D B C -> ~ collinear A B C ->
  A <> D -> B <> D ->
  midpoint M C D.
Proof.
intros M A B C D HM HPar1 HPar2 HNCol HAD HBD.
assert (HPlg : parallelogram A C B D) by (apply par_2_plg; [Col|Par|Par]).
destruct (plg_mid A C B D HPlg) as [M' [HM1 HM2]].
assert (M = M') by (apply (l7_17 A B); assumption).
subst; assumption.
Qed.

(** ** overlapping_parallels: Overlapping parallels *)
Lemma overlapping_parallels : forall A B C,
  parallel A B A C -> A <> B -> A <> C ->
  collinear A B C.
Proof. intros A B C HPar _ _; apply par_id, HPar. Qed.

(** ** orthocenter_theorem: Orthocenter theorem *)
Lemma orthocenter_theorem : forall A B C D,
  perpendicular A B C D -> perpendicular A C B D ->
  A <> B -> A <> C -> A <> D -> B <> C -> B <> D -> C <> D ->
  perpendicular A D B C.
Proof.
intros A B C D HPerp1 HPerp2 HAB HAC HAD HBC HBD HCD.
destruct (col_dec A B C) as [HCol|HNCol].
- exfalso.
  assert (HPerp3 : perpendicular B D A B) by (apply perp_col0 with A C; Col; Perp).
  assert (HPar : parallel C D B D) by (apply l12_9 with A B; try apply all_coplanar; Perp).
  assert (HCol' : collinear D C B) by (apply par_id; Par).
  destruct (perp_not_col2 A B C D HPerp1) as [HN|HN]; apply HN; ColR.
- apply perp_right_comm, (third_altitude C B A D); Col; Perp.
Qed.

(** ** recognize_center_of_circle_cyclic: Recognize center of circle (cyclic) *)
Lemma recognize_center_of_circle_cyclic : forall O A B C D,
  circumcenter O A B C -> concyclic A B C D -> ~ collinear A B C ->
  A <> D -> A <> O -> B <> D -> B <> O -> C <> D -> C <> O ->
  congruent O A O D.
Proof.
intros O A B C D HO HCyc HNCol _ _ _ _ _ _.
destruct (concyclic_aux A B C D HCyc) as [O' [P [HIns HD]]].
assert (HO' := inscribedTriangle__circumcenter A B C O' P HIns).
assert_diffs.
assert (O = O') by (apply (is_circumcenter_uniqueness A B C); auto).
subst O'; destruct HIns as [HA _]; unfold onCircle in *; CongR.
Qed.

(** ** recognize_center_of_cyclic_cong: Recognize center of cyclic (cong) *)
Lemma recognize_center_of_cyclic_cong : forall A B C D O,
  concyclic A B C D -> congruent O A O B -> congruent O C O D ->
  ~ parallel A B C D -> ~ collinear A B C ->
  A <> D -> A <> O -> B <> D -> B <> O -> C <> D -> C <> O -> D <> O ->
  congruent O A O C.
Proof.
intros A B C D O HCyc HC1 HC2 HNPar HNCol _ _ _ _ HCD _ _.
destruct (concyclic_aux A B C D HCyc) as [O' [P [[HA [HB [HC _]]] HD]]].
unfold onCircle in *.
destruct (eq_dec_points O O') as [|HOO']; [subst; CongR|].
exfalso; apply HNPar.
assert_diffs.
assert (HP1 : perpendicular O O' A B).
  {
  apply perp_bisect_perp, cong_cop_perp_bisect; auto.
  - apply all_coplanar.
  - Cong.
  - CongR.
  }
assert (HP2 : perpendicular O O' C D).
  {
  apply perp_bisect_perp, cong_cop_perp_bisect; auto.
  - apply all_coplanar.
  - Cong.
  - CongR.
  }
apply l12_9 with O O'; try apply all_coplanar; Perp.
Qed.

(** ** midpoint_splits_in_two: Midpoint splits in two *)
Lemma midpoint_splits_in_two : forall M A B,
  midpoint M A B -> A <> B ->
  sumSegments M A M A A B.
Proof.
intros M A B [HBet HCong] _.
exists A, M, B; repeat split; [assumption|Cong|Cong|Cong].
Qed.

(** ** definition_of_midpoint: Definition of midpoint *)
Lemma definition_of_midpoint : forall M A B,
  congruent M A M B -> collinear M A B -> A <> B -> A <> M -> B <> M ->
  midpoint M A B.
Proof.
intros M A B HCong HCol HAB _ _.
destruct (l7_20 M A B) as [|HM]; [Col|assumption|contradiction|assumption].
Qed.

(** ** midpoint_coll_properties: Properties of midpoint (coll) *)
Lemma midpoint_coll_properties : forall M A B,
  midpoint M A B -> A <> B ->
  collinear M A B.
Proof. intros M A B HM _; apply midpoint_col, HM. Qed.

(** ** para_of_coll: Parallel from collinear *)
Lemma para_of_coll : forall A B C,
  collinear A B C -> A <> B -> A <> C -> B <> C ->
  parallel A B B C /\ parallel A B A C.
Proof.
intros A B C HCol HAB HAC HBC.
split; right; repeat split; Col.
Qed.

(** ** betweenness_condition_1: Betweeness condition I *)
Lemma betweenness_condition_1 : forall A B C,
  collinear A B C -> obtuse A B C -> A <> B -> A <> C -> B <> C ->
  sumSegments A B B C A C.
Proof.
intros A B C HCol HObt _ _ _.
apply bet__sums, col_obtuse__bet; assumption.
Qed.

(** ** betweenness_condition_2: Betweeness condition II *)
Lemma betweenness_condition_2 : forall A B C,
  sumSegments A B B C A C -> A <> B -> A <> C -> B <> C ->
  collinear A B C.
Proof. intros A B C HS _ _ _; apply sums__col, HS. Qed.

(** ** diameter_crosses_center: Any diameter of a circle crosses the center *)
Lemma diameter_crosses_center : forall O A B C D,
  midpoint O A B -> circumcenter O A B C -> concyclic A B C D ->
  congruent A B C D -> ~ collinear A B C ->
  A <> D -> A <> O -> B <> D -> B <> O -> C <> D -> C <> O ->
  collinear O C D.
Proof.
intros O A B C D HM HO HCyc HCong HNCol HAD HAO HBD HBO HCD HCO.
assert (HOD : congruent O A O D) by (apply (recognize_center_of_circle_cyclic O A B C D); assumption).
destruct HO as [HC1 [HC2 _]].
destruct HM as [HBet HM].
assert (HS : sumSegments C O O D C D).
  {
  apply (cong3_sums__sums A O O B A B); [CongR|CongR|assumption|].
  apply bet__sums, HBet.
  }
assert (HCol := sums__col C O D HS); Col.
Qed.

(** ** sss_congruence_of_triangles_direct, sss_congruence_of_triangles_reverse: SSS Congruence of triangles *)
Lemma sss_congruence_of_triangles_direct : forall A B C P Q R,
  congruent A B P Q -> congruent B C Q R -> congruent C A R P ->
  sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesDirect A B C P Q R.
Proof.
intros A B C P Q R HC1 HC2 HC3 HO _ _ _ _ _ _.
split; [repeat split; Cong|assumption].
Qed.

Lemma sss_congruence_of_triangles_reverse : forall A B C P Q R,
  congruent A B P Q -> congruent B C Q R -> congruent C A R P ->
  sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesReverse A B C P Q R.
Proof.
intros A B C P Q R HC1 HC2 HC3 HO _ _ _ _ _ _.
split; [repeat split; Cong|assumption].
Qed.

(** ** congruent_triangles_direct_properties, congruent_triangles_reverse_properties: Properties of congruent triangles *)
Lemma congruent_triangles_direct_properties : forall A B C P Q R,
  congruentTrianglesDirect A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesDirect A B C P Q R /\ congruent A B P Q.
Proof.
intros A B C P Q R [HC HO] HAB HAC HBC _ _ _.
split; [split; [apply cong3__similar|]; assumption|apply HC].
Qed.

Lemma congruent_triangles_reverse_properties : forall A B C P Q R,
  congruentTrianglesReverse A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesReverse A B C P Q R /\ congruent A B P Q.
Proof.
intros A B C P Q R [HC HO] HAB HAC HBC _ _ _.
split; [split; [apply cong3__similar|]; assumption|apply HC].
Qed.

(** ** similar_direct_cong__congruent_direct, similar_reverse_cong__congruent_reverse: Similarity without scaling *)
Lemma similar_direct_cong__congruent_direct : forall A B C P Q R,
  similarTrianglesDirect A B C P Q R -> congruent A B P Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesDirect A B C P Q R.
Proof.
intros A B C P Q R [HS HO] HC _ _ _ _ _ _.
split; [|assumption].
apply cong_conga3_cong3; [apply HO|assumption|assumption].
Qed.

Lemma similar_reverse_cong__congruent_reverse : forall A B C P Q R,
  similarTrianglesReverse A B C P Q R -> congruent A B P Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesReverse A B C P Q R.
Proof.
intros A B C P Q R [HS HO] HC _ _ _ _ _ _.
split; [|assumption].
apply cong_conga3_cong3; [apply HO|assumption|assumption].
Qed.

End triangle_circle_theorems.

(** The coordinates are only imported here: they are not used by the synthetic
    proofs above. *)
Require Import GeoCoq.Main.Annexes.coordinates_with_functions.
From Stdlib Require Import NsatzTactic Ring.

Declare Scope PappusScope.
Local Open Scope PappusScope.
Local Notation "0" := OF : PappusScope.
Local Infix "+" := AddF : PappusScope.
Local Infix "*" := MulF : PappusScope.
Local Infix "-" := SubF : PappusScope.
Local Infix "=F=" := EqF (at level 70) : PappusScope.

Section Pappus.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRingPappus : ringF.

Lemma cancelF_pappus : forall x y : F, ~ x =F= 0 -> x * y =F= 0 -> y =F= 0.
Proof. intros x y Hx Hxy; destruct (Fmult_integral x y Hxy); tauto. Qed.

(** Pappus's theorem in the frame where A = (0, 0), C = (e, 0), P = (0, e),
    B = (b, 0), Q = (q, t) and R = (r, s). *)
Lemma alg_pappus_frame : forall e b q t r s x1 x2 y1 y2 z1 z2 : F,
  ~ e =F= 0 -> ~ b =F= 0 -> ~ e - b =F= 0 -> ~ s =F= 0 -> ~ t =F= 0 ->
  q * (s - e) - r * (t - e) =F= 0 ->
  x1 * t - x2 * q =F= 0 -> e * x1 + b * x2 - b * e =F= 0 ->
  y1 * s - y2 * r =F= 0 -> y1 + y2 - e =F= 0 ->
  (z1 - b) * s - z2 * (r - b) =F= 0 -> (z1 - e) * t - z2 * (q - e) =F= 0 ->
  (y1 - x1) * (z2 - x2) - (y2 - x2) * (z1 - x1) =F= 0.
Proof.
intros e b q t r s x1 x2 y1 y2 z1 z2 He Hb Heb Hs Ht HPQR HX1 HX2 HY1 HY2 HZ1 HZ2.
assert (HDX1 : (e * q + b * t) * x1 =F= b * e * q) by nsatz.
assert (HDX2 : (e * q + b * t) * x2 =F= b * e * t) by nsatz.
assert (HDY1 : (r + s) * y1 =F= e * r) by nsatz.
assert (HDY2 : (r + s) * y2 =F= e * s) by nsatz.
assert (HDZ1 : ((r - b) * t - (q - e) * s) * z1 =F=
               e * t * (r - b) - b * s * (q - e)) by nsatz.
assert (HDZ2 : ((r - b) * t - (q - e) * s) * z2 =F= (e - b) * s * t) by nsatz.
assert (HDX : ~ e * q + b * t =F= 0).
  {
  intro H; rewrite H in HDX2.
  apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Hb He) Ht); rewrite <- HDX2; ring.
  }
assert (HDY : ~ r + s =F= 0).
  {
  intro H; rewrite H in HDY2.
  apply (neqO_mul_neqO _ _ He Hs); rewrite <- HDY2; ring.
  }
assert (HDZ : ~ (r - b) * t - (q - e) * s =F= 0).
  {
  intro H; rewrite H in HDZ2.
  apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Heb Hs) Ht); rewrite <- HDZ2; ring.
  }
clear HX1 HX2 HY1 HY2 HZ1 HZ2.
apply (cancelF_pappus _ _ HDX), (cancelF_pappus _ _ HDY), (cancelF_pappus _ _ HDZ).
clear HDX HDY HDZ He Hb Heb Hs Ht.
nsatz.
Qed.


(** Pappus's theorem when A, C, P are not collinear and neither Q nor R is on
    the line AC. *)
Lemma pappus_generic : forall A C B P Q R X Y Z,
  ~ collinear A C P -> ~ collinear A C Q -> ~ collinear A C R ->
  ~ collinear A B P -> ~ collinear C B P ->
  collinear A B C -> collinear P Q R -> collinear X A Q -> collinear X P B ->
  collinear Y A R -> collinear Y P C -> collinear Z B R -> collinear Z C Q ->
  collinear X Y Z.
Proof.
intros A C B P Q R X Y Z HNP HNQ HNR HNB HNB' HABC HPQR HXAQ HXPB HYAR HYPC HZBR
       HZCQ.
destruct exists_grid_spec as [SS [U1 [U2 og]]].
assert (Hc := characterization_of_collinearity_F SS U1 U2 og).
rewrite Hc in *; clear Hc.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[ax ay] HA].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[bx by'] HB].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[cx cy] HC].
destruct (coordinates_of_point_F SS U1 U2 og P) as [[px py] HP].
destruct (coordinates_of_point_F SS U1 U2 og Q) as [[qx qy] HQ].
destruct (coordinates_of_point_F SS U1 U2 og R) as [[rx ry] HR].
destruct (coordinates_of_point_F SS U1 U2 og X) as [[xx xy] HX].
destruct (coordinates_of_point_F SS U1 U2 og Y) as [[yx yy] HY].
destruct (coordinates_of_point_F SS U1 U2 og Z) as [[zx zy] HZ].
simpl in *; clear HA HB HC HP HQ HR HX HY HZ og.
pose (m1 := fun x y => (x - ax) * (py - ay) - (y - ay) * (px - ax)).
pose (m2 := fun x y => (cx - ax) * (y - ay) - (cy - ay) * (x - ax)).
assert (He : ~ m1 cx cy =F= 0)
  by (intro H; apply HNP; unfold m1 in H; clear - H; nsatz).
assert (Hb : m2 bx by' =F= 0) by (unfold m2; clear - HABC; nsatz).
assert (HG := alg_pappus_frame (m1 cx cy) (m1 bx by') (m1 qx qy) (m2 qx qy)
                (m1 rx ry) (m2 rx ry) (m1 xx xy) (m2 xx xy) (m1 yx yy) (m2 yx yy)
                (m1 zx zy) (m2 zx zy) He).
enough (H : m1 cx cy * ((xx - yx) * (yy - zy) - (xy - yy) * (yx - zx)) =F= 0)
  by (apply (cancelF_pappus _ _ He) in H; clear - H; nsatz).
assert (HG' : (m1 yx yy - m1 xx xy) * (m2 zx zy - m2 xx xy) -
              (m2 yx yy - m2 xx xy) * (m1 zx zy - m1 xx xy) =F= 0).
  {
  apply HG; clear HG He;
    [unfold m1, m2|unfold m1, m2|unfold m1, m2|unfold m1, m2|unfold m1, m2|
     unfold m1, m2| |unfold m1, m2|unfold m1, m2| |unfold m1, m2].
  - intro H; apply HNB; clear - H; nsatz.
  - intro H; apply HNB'; clear - H HABC; nsatz.
  - intro H; apply HNR; clear - H; nsatz.
  - intro H; apply HNQ; clear - H; nsatz.
  - clear - HPQR; nsatz.
  - clear - HXAQ; nsatz.
  - setoid_replace (m1 cx cy * m1 xx xy + m1 bx by' * m2 xx xy - m1 bx by' * m1 cx cy)
      with (m1 cx cy * ((xx - px) * (py - by') - (xy - py) * (px - bx)) +
            m1 xx xy * m2 bx by') by (unfold m1, m2; ring).
    rewrite HXPB, Hb; ring.
  - clear - HYAR; nsatz.
  - clear - HYPC; nsatz.
  - setoid_replace ((m1 zx zy - m1 bx by') * m2 rx ry -
                    m2 zx zy * (m1 rx ry - m1 bx by'))
      with (m2 bx by' * (m1 zx zy - m1 rx ry) -
            m1 cx cy * ((zx - bx) * (by' - ry) - (zy - by') * (bx - rx)))
      by (unfold m1, m2; ring).
    rewrite HZBR, Hb; ring.
  - clear - HZCQ; nsatz.
  }
clear - HG'; unfold m1, m2 in *; nsatz.
Qed.

(** ** pappus_theorem: Pappus's theorem

    Once the degenerate cases are excluded, the side conditions imply that
    either the lines ABC and PQR are equal, or A, C, P are not collinear and
    neither Q nor R is on the line AC: the theorem is then proved with
    coordinates. *)
Lemma pappus_theorem : forall A B C P Q R X Y Z,
  collinear A B C -> collinear P Q R -> collinear X A Q -> collinear X P B ->
  collinear Y A R -> collinear Y P C -> collinear Z B R -> collinear Z C Q ->
  A <> B -> A <> C -> A <> Q -> A <> R -> A <> X -> A <> Y -> B <> C ->
  B <> P -> B <> R -> B <> X -> B <> Z -> C <> P -> C <> Q -> C <> Y ->
  C <> Z -> P <> Q -> P <> R -> P <> X -> P <> Y -> Q <> R -> Q <> X ->
  Q <> Z -> R <> Y -> R <> Z -> X <> Y ->
  collinear X Y Z.
Proof.
intros A B C P Q R X Y Z HABC HPQR HXAQ HXPB HYAR HYPC HZBR HZCQ
       HAB HAC HAQ HAR HAX HAY HBC HBP HBR HBX HBZ HCP HCQ HCY HCZ
       HPQ HPR HPX HPY HQR HQX HQZ HRY HRZ HXY.
destruct (col_dec A C P) as [HPg|HPg].
- destruct (col_dec A C Q) as [HQg|HQg].
  + assert (HRg : collinear A C R) by ColR.
    assert (HXg : collinear A C X) by ColR.
    assert (HYg : collinear A C Y) by ColR.
    assert (HZg : collinear A C Z) by ColR.
    ColR.
  + exfalso; apply HQg.
    assert (HXg : collinear A C X) by ColR.
    ColR.
- destruct (col_dec A C Q) as [HQg|HQg].
  + exfalso; apply HPg.
    assert (HXg : collinear A C X) by ColR.
    ColR.
  + destruct (col_dec A C R) as [HRg|HRg].
    * exfalso; apply HPg.
      assert (HYg : collinear A C Y) by ColR.
      ColR.
    * assert (HAh : ~ collinear P R A) by (intro; apply HPg; ColR).
      assert (HCh : ~ collinear P R C).
        {
        intro HCh; apply HAh.
        assert (HYh : collinear P R Y) by ColR.
        ColR.
        }
      assert (HXg : ~ collinear A C X) by (intro; apply HQg; ColR).
      assert (HXh : ~ collinear P R X).
        {
        intro HXh; apply HAh.
        ColR.
        }
      apply (pappus_generic A C B P Q R X Y Z); Col;
        intro; apply HPg; ColR.
Qed.

End Pappus.
