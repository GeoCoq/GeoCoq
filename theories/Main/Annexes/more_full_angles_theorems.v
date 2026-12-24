(** * More theorems about full angles, ratios, circles and centers

    The theorems which follow from GeoCoq or from the theorems already
    proved are proved directly; the others are proved in coordinates, as in
    [full_angles_theorems.v]: the algebraic part is stated with one of
    the points at the origin, so that [nsatz] stays fast. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.circles.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.triangle_circle_theorems.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.full_angles_ratios_properties.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section more_full_angles_theorems.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRingR : ringF.

Ltac grid := destruct exists_grid_spec as [SS [U1 [U2 og]]].

Ltac neqs := solve [auto | apply not_eq_sym; auto].

Ltac alg := assert (NU := neq20); assert (NU4 := neq40); assert (NU8 := neq80);
  unfold TwoF in *; unfold FAeqF, dotF, crossF, sqnF in *; nsatz.

(** ** Properties of full angles which only exchange the ends of a line *)

Lemma eLA_perm_2134 : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles B A C D E F G H.
Proof.
intros A B C D E F G H HE; grid.
assert (HD := HE); destruct HD as [HAB [HCD [HEF [HGH _]]]].
apply (FAeqF_FA SS U1 U2 og); try neqs.
apply (FA_FAeqF SS U1 U2 og) in HE; clear - HE; revert HE; unfold FAeqF, dotF, crossF; intro; nsatz.
Qed.

Lemma eLA_perm_1243 : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles A B D C E F G H.
Proof.
intros A B C D E F G H HE; grid.
assert (HD := HE); destruct HD as [HAB [HCD [HEF [HGH _]]]].
apply (FAeqF_FA SS U1 U2 og); try neqs.
apply (FA_FAeqF SS U1 U2 og) in HE; clear - HE; revert HE; unfold FAeqF, dotF, crossF; intro; nsatz.
Qed.

Lemma eLA_perm_5 : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles A B C D F E G H.
Proof.
intros A B C D E F G H HE; apply equalLineAngles_sym, eLA_perm_2134, equalLineAngles_sym, HE.
Qed.

Lemma eLA_perm_7 : forall A B C D E F G H,
  equalLineAngles A B C D E F G H -> equalLineAngles A B C D E F H G.
Proof.
intros A B C D E F G H HE; apply equalLineAngles_sym, eLA_perm_1243, equalLineAngles_sym, HE.
Qed.

(** ** The algebraic part *)

(** same_arc_same_chord: the center of the circle is the origin; s1 and s2 are the squares
    of the chords, X1, X2, D1 and D2 the cross and dot products giving the
    inscribed angles, L1 and L2 the products of the squares of their sides
    and R the square of the radius. *)
Lemma alg_r05 : forall s1 s2 L1 L2 X1 X2 D1 D2 R : F,
  s1 * L1 =F= (1 + 1) * (1 + 1) * R * (X1 * X1) ->
  s2 * L2 =F= (1 + 1) * (1 + 1) * R * (X2 * X2) ->
  D1 * X2 =F= X1 * D2 -> D1 * D1 + X1 * X1 =F= L1 -> D2 * D2 + X2 * X2 =F= L2 ->
  L1 * L2 * (s1 - s2) =F= 0.
Proof. intros; nsatz. Qed.

(** isosceles_triangle_equal_angles: O is the origin. *)
Lemma alg_r13 : forall ax ay bx by',
  sqnF ax ay =F= sqnF bx by' -> FAeqF ax ay (bx-ax) (by'-ay) (bx-ax) (by'-ay) bx by'.
Proof. intros; alg. Qed.

(** equal_base_angles_imply_isosceles: A is the origin. *)
Lemma alg_r14 : forall ox oy bx by',
  FAeqF ox oy bx by' (0-bx) (0-by') (ox-bx) (oy-by') ->
  crossF ox oy bx by' * (sqnF ox oy - sqnF (ox-bx) (oy-by')) =F= 0.
Proof. intros; alg. Qed.

(** arc_determines_inscribed_angles_tangent and same_arc_giving_tangent: O is the origin and u = AX. *)
Lemma alg_r15 : forall ax ay bx by' cx cy ux uy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy -> dotF ax ay ux uy =F= 0 ->
  sqnF ax ay *
  (dotF ux uy (bx-ax) (by'-ay) * crossF (ax-cx) (ay-cy) (bx-cx) (by'-cy) -
   crossF ux uy (bx-ax) (by'-ay) * dotF (ax-cx) (ay-cy) (bx-cx) (by'-cy)) =F= 0.
Proof. intros; alg. Qed.

Lemma alg_r16_1 : forall ax ay bx by' cx cy ux uy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  dotF ux uy (bx-ax) (by'-ay) * crossF (ax-cx) (ay-cy) (bx-cx) (by'-cy) -
  crossF ux uy (bx-ax) (by'-ay) * dotF (ax-cx) (ay-cy) (bx-cx) (by'-cy) =F= 0 ->
  (dotF ax ay (bx-ax) (by'-ay) * crossF (ax-cx) (ay-cy) (bx-cx) (by'-cy) -
   crossF ax ay (bx-ax) (by'-ay) * dotF (ax-cx) (ay-cy) (bx-cx) (by'-cy)) *
  dotF ax ay ux uy =F= 0.
Proof. intros; alg. Qed.

Lemma alg_r16_2 : forall ax ay bx by' cx cy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  (dotF ax ay (bx-ax) (by'-ay) * crossF (ax-cx) (ay-cy) (bx-cx) (by'-cy) -
   crossF ax ay (bx-ax) (by'-ay) * dotF (ax-cx) (ay-cy) (bx-cx) (by'-cy)) *
  (dotF ax ay (bx-ax) (by'-ay) * crossF (ax-cx) (ay-cy) (bx-cx) (by'-cy) -
   crossF ax ay (bx-ax) (by'-ay) * dotF (ax-cx) (ay-cy) (bx-cx) (by'-cy))
  =F= sqnF ax ay * sqnF (bx-ax) (by'-ay) * sqnF (ax-cx) (ay-cy) * sqnF (bx-cx) (by'-cy).
Proof. intros; alg. Qed.

(** central_angle_vs_inscribed_angle_1 and central_angle_vs_inscribed_angle_2: O is the origin. *)
Lemma alg_r17 : forall ax ay bx by' cx cy mx my,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  (1 + 1) * mx =F= bx + cx -> (1 + 1) * my =F= by' + cy ->
  FAeqF (bx-ax) (by'-ay) (cx-ax) (cy-ay) bx by' mx my.
Proof. intros; alg. Qed.

Lemma alg_r18_1 : forall ax ay bx by' cx cy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  FAeqF (bx-ax) (by'-ay) (cx-ax) (cy-ay) bx by' (bx+cx) (by'+cy).
Proof. intros; alg. Qed.

Lemma alg_r18_2 : forall bx by' mx my nx ny,
  FAeqF bx by' mx my bx by' nx ny -> sqnF bx by' * crossF mx my nx ny =F= 0.
Proof. intros; alg. Qed.

Lemma alg_r18_3 : forall ax ay bx by' cx cy mx my,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy ->
  FAeqF (bx-ax) (by'-ay) (cx-ax) (cy-ay) bx by' mx my ->
  crossF mx my (bx+cx) (by'+cy) =F= 0 ->
  crossF (mx-bx) (my-by') (cx-bx) (cy-by') =F= 0 ->
  crossF (bx-ax) (by'-ay) (cx-ax) (cy-ay) * sqnF bx by' * (mx + mx - bx - cx) =F= 0 /\
  crossF (bx-ax) (by'-ay) (cx-ax) (cy-ay) * sqnF bx by' * (my + my - by' - cy) =F= 0.
Proof. intros; split; alg. Qed.

(** cyclic_trapezoid: O is the origin. *)
Lemma alg_r21 : forall ax ay bx by' cx cy dx dy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF cx cy -> sqnF ax ay =F= sqnF dx dy ->
  crossF (bx-ax) (by'-ay) (dx-cx) (dy-cy) =F= 0 ->
  sqnF (bx-ax) (by'-ay) *
  (dotF (dx-ax) (dy-ay) (dx-cx) (dy-cy) * crossF (dx-cx) (dy-cy) (bx-cx) (by'-cy) -
   crossF (dx-ax) (dy-ay) (dx-cx) (dy-cy) * dotF (dx-cx) (dy-cy) (bx-cx) (by'-cy)) =F= 0.
Proof. intros; alg. Qed.

(** cyclic_kite: O is the origin. *)
Lemma alg_r24 : forall ax ay bx by' px py qx qy,
  sqnF ax ay =F= sqnF bx by' -> sqnF ax ay =F= sqnF px py -> sqnF ax ay =F= sqnF qx qy ->
  sqnF (ax-px) (ay-py) =F= sqnF (bx-px) (by'-py) ->
  sqnF (ax-qx) (ay-qy) =F= sqnF (bx-qx) (by'-qy) ->
  sqnF (ax-bx) (ay-by') * sqnF (px-qx) (py-qy) * dotF (px-ax) (py-ay) (qx-ax) (qy-ay) =F= 0.
Proof. intros; alg. Qed.

(** simson_line_theorem (Simson's line): P is the origin; al, be and ga are the squares of
    AC, BC and AB, and al * L, be * M and ga * N are the feet L, M and N of
    the perpendiculars from P, multiplied by al, be and ga. *)
Lemma alg_simson_circle : forall ax ay bx by' cx cy ox oy,
  sqnF (ax-ox) (ay-oy) =F= sqnF ox oy -> sqnF (bx-ox) (by'-oy) =F= sqnF ox oy ->
  sqnF (cx-ox) (cy-oy) =F= sqnF ox oy ->
  sqnF ax ay * crossF bx by' cx cy + sqnF bx by' * crossF cx cy ax ay +
  sqnF cx cy * crossF ax ay bx by' =F= 0.
Proof. intros; alg. Qed.

Lemma alg_simson_foot : forall ax ay cx cy lx ly,
  crossF (lx-ax) (ly-ay) (cx-ax) (cy-ay) =F= 0 -> dotF lx ly (cx-ax) (cy-ay) =F= 0 ->
  sqnF (cx-ax) (cy-ay) * lx =F= sqnF (cx-ax) (cy-ay) * ax - dotF ax ay (cx-ax) (cy-ay) * (cx-ax) /\
  sqnF (cx-ax) (cy-ay) * ly =F= sqnF (cx-ax) (cy-ay) * ay - dotF ax ay (cx-ax) (cy-ay) * (cy-ay).
Proof. intros; split; alg. Qed.

Lemma alg_simson_sub : forall al be ga lx ly mx my nx ny Lx Ly Mx My Nx Ny,
  al * lx =F= Lx -> al * ly =F= Ly -> be * mx =F= Mx -> be * my =F= My ->
  ga * nx =F= Nx -> ga * ny =F= Ny ->
  al * al * be * ga * crossF (mx-lx) (my-ly) (nx-lx) (ny-ly) =F=
  crossF (al * Mx - be * Lx) (al * My - be * Ly) (al * Nx - ga * Lx) (al * Ny - ga * Ly).
Proof. intros; alg. Qed.

Lemma alg_simson : forall ax ay bx by' cx cy,
  sqnF ax ay * crossF bx by' cx cy + sqnF bx by' * crossF cx cy ax ay +
  sqnF cx cy * crossF ax ay bx by' =F= 0 ->
  let al := sqnF (cx-ax) (cy-ay) in let be := sqnF (cx-bx) (cy-by') in
  let ga := sqnF (bx-ax) (by'-ay) in
  let lx := al * ax - dotF ax ay (cx-ax) (cy-ay) * (cx-ax) in
  let ly := al * ay - dotF ax ay (cx-ax) (cy-ay) * (cy-ay) in
  let mx := be * bx - dotF bx by' (cx-bx) (cy-by') * (cx-bx) in
  let my := be * by' - dotF bx by' (cx-bx) (cy-by') * (cy-by') in
  let nx := ga * ax - dotF ax ay (bx-ax) (by'-ay) * (bx-ax) in
  let ny := ga * ay - dotF ax ay (bx-ax) (by'-ay) * (by'-ay) in
  crossF (al * mx - be * lx) (al * my - be * ly) (al * nx - ga * lx) (al * ny - ga * ly) =F= 0.
Proof. intros H; cbv zeta; alg. Qed.

(** centroid_theorem: the points are doubled to avoid the halves. *)
Lemma alg_r48 : forall ax ay bx by' cx cy xx xy,
  crossF (xx+xx-ax-bx) (xy+xy-ay-by') (cx+cx-ax-bx) (cy+cy-ay-by') =F= 0 ->
  crossF (xx+xx-bx-cx) (xy+xy-by'-cy) (ax+ax-bx-cx) (ay+ay-by'-cy) =F= 0 ->
  sqnF (cx+cx-ax-bx) (cy+cy-ay-by') * sqnF (ax+ax-bx-cx) (ay+ay-by'-cy) *
  crossF (cx+ax-xx-xx) (cy+ay-xy-xy) (bx-xx) (by'-xy) =F= 0.
Proof. intros; alg. Qed.

(** center_dia: A is the origin. *)
Lemma alg_r76 : forall bx by' cx cy mx my,
  dotF bx by' cx cy =F= 0 -> sqnF mx my =F= sqnF (bx-mx) (by'-my) ->
  crossF (mx-bx) (my-by') (cx-bx) (cy-by') =F= 0 ->
  sqnF bx by' * sqnF (cx-bx) (cy-by') * (sqnF (mx-cx) (my-cy) - sqnF (mx-bx) (my-by')) =F= 0.
Proof. intros; alg. Qed.

(** ** The theorems proved in coordinates *)

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cX := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cY := (full_angles_coordinates.cy SS U1 U2 og).
Local Notation D2 := (d2 SS U1 U2 og).

Ltac unf := unfold d2, FAeqF, dotF, crossF, sqnF, TwoF in *.

Lemma dotF_perpendicular : forall A B C D, A <> B -> C <> D ->
  dotF (cX B - cX A) (cY B - cY A) (cX D - cX C) (cY D - cY C) =F= 0 ->
  perpendicular A B C D.
Proof.
intros A B C D HAB HCD H; apply (perpendicular_fdot SS U1 U2 og).
split; [exact HAB|split; [exact HCD|exact H]].
Qed.

Lemma crossF_collinear : forall A B C,
  crossF (cX B - cX A) (cY B - cY A) (cX C - cX A) (cY C - cY A) =F= 0 ->
  collinear A B C.
Proof. intros A B C H; apply (collinear_fcross SS U1 U2 og); exact H. Qed.

Lemma d2_cong : forall A B C D, D2 A B =F= D2 C D -> congruent A B C D.
Proof. intros A B C D H; apply (cong_d2 SS U1 U2 og), H. Qed.

Lemma mid_coords : forall M A B, midpoint M A B ->
  (1 + 1) * cX M =F= cX A + cX B /\ (1 + 1) * cY M =F= cY A + cY B.
Proof.
intros M A B HM; destruct (midpoint_coords SS U1 U2 og M A B HM) as [H1 H2].
unfold TwoF in *; split; [revert H1|revert H2]; intro; nsatz.
Qed.

(** *** same_arc_same_chord: Same arc same chord *)
Lemma same_arc_same_chord_grid : forall A B C P Q R,
  concyclic A B C P -> concyclic A B C Q -> concyclic A B C R ->
  equalLineAngles C A C B R P R Q -> ~ collinear A B C ->
  A <> P -> A <> Q -> A <> R -> B <> P -> B <> Q -> B <> R -> C <> P ->
  C <> Q -> C <> R -> P <> Q -> P <> R -> Q <> R ->
  congruent A B P Q.
Proof.
intros A B C P Q R HP HQ HR HE HNCol _ _ _ _ _ _ _ _ HCR _ HPR HQR.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
destruct (exists_circumcenter A B C HNCol) as [O HO].
assert (HOP := circumcenter_radius O A B C P HNCol HO HP).
assert (HOQ := circumcenter_radius O A B C Q HNCol HO HQ).
assert (HOR := circumcenter_radius O A B C R HNCol HO HR).
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HOB HOC].
apply (cong_d2 SS U1 U2 og) in HOP; apply (cong_d2 SS U1 U2 og) in HOQ;
apply (cong_d2 SS U1 U2 og) in HOR.
apply (FA_FAeqF SS U1 U2 og) in HE.
apply d2_cong.
unfold d2 in HOB, HOC, HOP, HOQ, HOR.
assert (S1 := alg_law_of_sines (cX A - cX O) (cY A - cY O) (cX B - cX O) (cY B - cY O)
                               (cX C - cX O) (cY C - cY O) HOB HOC).
assert (S2 := alg_law_of_sines (cX P - cX O) (cY P - cY O) (cX Q - cX O) (cY Q - cY O)
                               (cX R - cX O) (cY R - cY O)
                               ltac:(rewrite <- HOP, <- HOQ; reflexivity)
                               ltac:(rewrite <- HOP, <- HOR; reflexivity)).
assert (H := alg_r05
  (sqnF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O)))
  (sqnF (cX Q - cX O - (cX P - cX O)) (cY Q - cY O - (cY P - cY O)))
  (sqnF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O)) *
   sqnF (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)))
  (sqnF (cX P - cX O - (cX R - cX O)) (cY P - cY O - (cY R - cY O)) *
   sqnF (cX Q - cX O - (cX R - cX O)) (cY Q - cY O - (cY R - cY O)))
  (crossF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O))
          (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)))
  (crossF (cX P - cX O - (cX R - cX O)) (cY P - cY O - (cY R - cY O))
          (cX Q - cX O - (cX R - cX O)) (cY Q - cY O - (cY R - cY O)))
  (dotF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O))
        (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)))
  (dotF (cX P - cX O - (cX R - cX O)) (cY P - cY O - (cY R - cY O))
        (cX Q - cX O - (cX R - cX O)) (cY Q - cY O - (cY R - cY O)))
  (sqnF (cX A - cX O) (cY A - cY O)) S1
  ltac:(rewrite S2, HOP; ring)
  ltac:(clear - HE; revert HE; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
  (lagrangeF _ _ _ _) (lagrangeF _ _ _ _)).
assert (Hn : ~ sqnF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O)) *
               sqnF (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)) *
             (sqnF (cX P - cX O - (cX R - cX O)) (cY P - cY O - (cY R - cY O)) *
              sqnF (cX Q - cX O - (cX R - cX O)) (cY Q - cY O - (cY R - cY O))) =F= 0).
  {
  assert (H1 := d2_neq SS U1 U2 og C A (not_eq_sym HAC)).
  assert (H2 := d2_neq SS U1 U2 og C B (not_eq_sym HBC)).
  assert (H3 := d2_neq SS U1 U2 og R P (not_eq_sym HPR)).
  assert (H4 := d2_neq SS U1 U2 og R Q (not_eq_sym HQR)).
  unfold d2 in H1, H2, H3, H4.
  repeat apply neqO_mul_neqO;
    match goal with
    | Hn : ~ sqnF ?x ?y =F= 0 |- ~ sqnF _ _ =F= 0 =>
        let Hz := fresh in intro Hz; apply Hn; rewrite <- Hz; unfold sqnF; ring
    end.
  }
apply (cancelF _ _ Hn) in H.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** isosceles_triangle_equal_angles: Isosceles triangle equal angles *)
Lemma isosceles_triangle_equal_angles_grid : forall O A B,
  congruent O A O B -> A <> B -> A <> O -> B <> O ->
  equalLineAngles O A A B A B O B.
Proof.
intros O A B HC HAB HAO HBO.
apply (cong_d2 SS U1 U2 og) in HC; unfold d2 in HC.
assert (H := alg_r13 _ _ _ _ HC).
apply (FAeqF_FA SS U1 U2 og); try neqs.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** equal_base_angles_imply_isosceles: Equal base angles imply isosceles *)
Lemma equal_base_angles_imply_isosceles_grid : forall A O B,
  equalLineAngles A O A B B A B O -> ~ collinear O A B ->
  congruent O A O B.
Proof.
intros A O B HE HNCol.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (H := alg_r14 (cX O - cX A) (cY O - cY A) (cX B - cX A) (cY B - cY A)
                     ltac:(clear - HE; revert HE; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (Hn : ~ collinear A O B) by Col.
apply (ncol_crossF SS U1 U2 og) in Hn.
apply (cancelF _ _ Hn) in H.
apply d2_cong; clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** arc_determines_inscribed_angles_tangent: Arc determines inscribed angles (tangent) *)
Lemma arc_determines_inscribed_angles_tangent_grid : forall O A B C X,
  circumcenter O A B C -> perpendicular O A A X -> ~ collinear A B C ->
  A <> O -> A <> X -> B <> O -> C <> O ->
  equalLineAngles A X A B C A C B.
Proof.
intros O A B C X HO HP HNCol HAO HAX HBO HCO.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2]; unfold d2 in HO1, HO2.
assert (HPd := perpendicular_dotF SS U1 U2 og O A A X HP).
assert (H := alg_r15 _ _ _ _ _ _ (cX X - cX A) (cY X - cY A) HO1 HO2 HPd).
apply (cancelF _ _ (d2_neq SS U1 U2 og O A (not_eq_sym HAO))) in H.
apply (FAeqF_FA SS U1 U2 og); try neqs.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** same_arc_giving_tangent: Same arc giving tangent *)
Lemma same_arc_giving_tangent_grid : forall O A B C X,
  circumcenter O A B C -> equalLineAngles A X A B C A C B -> ~ collinear A B C ->
  A <> O -> A <> X -> B <> O -> C <> O ->
  perpendicular O A A X.
Proof.
intros O A B C X HO HE HNCol HAO HAX HBO HCO.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2]; unfold d2 in HO1, HO2.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (H := alg_r16_1 _ _ _ _ _ _ (cX X - cX A) (cY X - cY A) HO1 HO2
                       ltac:(clear - HE; revert HE; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (H2 := alg_r16_2 _ _ _ _ _ _ HO1 HO2).
assert (Hn : ~ sqnF (cX A - cX O) (cY A - cY O) *
               sqnF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O)) *
               sqnF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O)) *
               sqnF (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)) =F= 0).
  {
  assert (H3 := d2_neq SS U1 U2 og O A (not_eq_sym HAO)).
  assert (H4 := d2_neq SS U1 U2 og A B HAB).
  assert (H5 := d2_neq SS U1 U2 og C A (not_eq_sym HAC)).
  assert (H6 := d2_neq SS U1 U2 og C B (not_eq_sym HBC)).
  unfold d2 in H3, H4, H5, H6.
  repeat apply neqO_mul_neqO;
    match goal with
    | Hn : ~ sqnF ?x ?y =F= 0 |- ~ sqnF _ _ =F= 0 =>
        let Hz := fresh in intro Hz; apply Hn; rewrite <- Hz; unfold sqnF; ring
    end.
  }
rewrite <- H2 in Hn.
assert (Hg : ~ dotF (cX A - cX O) (cY A - cY O) (cX B - cX O - (cX A - cX O))
                    (cY B - cY O - (cY A - cY O)) *
               crossF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O))
                      (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)) -
               crossF (cX A - cX O) (cY A - cY O) (cX B - cX O - (cX A - cX O))
                      (cY B - cY O - (cY A - cY O)) *
               dotF (cX A - cX O - (cX C - cX O)) (cY A - cY O - (cY C - cY O))
                    (cX B - cX O - (cX C - cX O)) (cY B - cY O - (cY C - cY O)) =F= 0)
  by (intro Hz; apply Hn; rewrite Hz; ring).
apply (cancelF _ _ Hg) in H.
apply dotF_perpendicular; try neqs.
Qed.

(** *** central_angle_vs_inscribed_angle_1: Central angle vs inscribed angle I *)
Lemma central_angle_vs_inscribed_angle_1_grid : forall O A B C M,
  circumcenter O A B C -> midpoint M B C -> ~ collinear A B C ->
  A <> O -> B <> O -> C <> O -> M <> O ->
  equalLineAngles A B A C O B O M.
Proof.
intros O A B C M HO HM HNCol HAO HBO HCO HMO.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2]; unfold d2 in HO1, HO2.
destruct (mid_coords M B C HM) as [HM1 HM2].
assert (H := alg_r17 _ _ _ _ _ _ (cX M - cX O) (cY M - cY O) HO1 HO2
                     ltac:(clear - HM1; revert HM1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz) ltac:(clear - HM2; revert HM2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
apply (FAeqF_FA SS U1 U2 og); try neqs.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** central_angle_vs_inscribed_angle_2: Central angle vs inscribed angle II *)
Lemma central_angle_vs_inscribed_angle_2_grid : forall O A B C M,
  circumcenter O A B C -> collinear M B C -> equalLineAngles A B A C O B O M ->
  ~ collinear A B C ->
  A <> O -> B <> M -> B <> O -> C <> M -> C <> O -> M <> O ->
  midpoint M B C.
Proof.
intros O A B C M HO HCol HE HNCol HAO HBM HBO HCM HCO HMO.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2]; unfold d2 in HO1, HO2.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HE' : FAeqF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O))
                    (cX C - cX O - (cX A - cX O)) (cY C - cY O - (cY A - cY O))
                    (cX B - cX O) (cY B - cY O) (cX M - cX O) (cY M - cY O))
  by (clear - HE; revert HE; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz).
assert (H1 := alg_r18_1 _ _ _ _ _ _ HO1 HO2).
assert (HAB' : ~ sqnF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O)) =F= 0).
  {
  intro Hz; apply (d2_neq SS U1 U2 og A B HAB); clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
assert (HAC' : ~ sqnF (cX C - cX O - (cX A - cX O)) (cY C - cY O - (cY A - cY O)) =F= 0).
  {
  intro Hz; apply (d2_neq SS U1 U2 og A C HAC); clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
assert (H2 := FAeqF_trans _ _ _ _ _ _ _ _ _ _ _ _ HAB' HAC' (FAeqF_sym _ _ _ _ _ _ _ _ HE') H1).
assert (H3 := alg_r18_2 _ _ _ _ _ _ H2).
apply (cancelF _ _ (d2_neq SS U1 U2 og O B (not_eq_sym HBO))) in H3.
assert (HCol' := col_crossF SS U1 U2 og M B C HCol).
destruct (alg_r18_3 _ _ _ _ _ _ (cX M - cX O) (cY M - cY O) HO1 HO2 HE' H3
                    ltac:(clear - HCol'; revert HCol'; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)) as [H4 H5].
assert (Hn : ~ crossF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O))
                      (cX C - cX O - (cX A - cX O)) (cY C - cY O - (cY A - cY O)) *
               sqnF (cX B - cX O) (cY B - cY O) =F= 0).
  {
  apply neqO_mul_neqO; [|apply (d2_neq SS U1 U2 og O B (not_eq_sym HBO))].
  intro Hz; apply (ncol_crossF SS U1 U2 og A B C HNCol); clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
apply (cancelF _ _ Hn) in H4; apply (cancelF _ _ Hn) in H5.
destruct (l7_20 M B C) as [|HM]; [Col| |contradiction|exact HM].
apply d2_cong; clear - H4 H5; revert H4 H5; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** cyclic_trapezoid: Cyclic trapezoid *)
Lemma cyclic_trapezoid_grid : forall A B C D,
  concyclic A B C D -> parallel A B C D -> ~ collinear A B C ->
  A <> D -> B <> D -> C <> D ->
  equalLineAngles A D C D C D C B.
Proof.
intros A B C D HCyc HPar HNCol HAD HBD HCD.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
destruct (concyclic_center SS U1 U2 og A B C D HCyc) as [O [HO1 [HO2 HO3]]].
unfold d2 in HO1, HO2, HO3.
assert (HPc := parallel_crossF' SS U1 U2 og A B C D HPar).
assert (H := alg_r21 _ _ _ _ _ _ _ _ HO1 HO2 HO3 ltac:(clear - HPc; revert HPc; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (Hn : ~ sqnF (cX B - cX O - (cX A - cX O)) (cY B - cY O - (cY A - cY O)) =F= 0).
  {
  intro Hz; apply (d2_neq SS U1 U2 og A B HAB); clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
apply (cancelF _ _ Hn) in H.
apply (FAeqF_FA SS U1 U2 og); try neqs.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** bisector_construction: Bisector construction *)
Lemma bisector_construction_grid : forall M A B O,
  midpoint M A B -> perpendicular O M A B -> A <> B -> M <> O ->
  congruent O A O B.
Proof.
intros M A B O HM HP HAB HMO.
destruct (mid_coords M A B HM) as [HM1 HM2].
assert (HPd := perpendicular_dotF SS U1 U2 og O M A B HP).
apply d2_cong; clear - HM1 HM2 HPd; revert HM1 HM2 HPd; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** bisector_is_perpendicular: Bisector is perpendicular *)
Lemma bisector_is_perpendicular_grid : forall A P B Q,
  congruent A P B P -> congruent A Q B Q ->
  A <> B -> A <> P -> A <> Q -> B <> P -> B <> Q -> P <> Q ->
  perpendicular A B P Q.
Proof.
intros A P B Q HP HQ HAB _ _ _ _ HPQ.
apply (cong_d2 SS U1 U2 og) in HP; apply (cong_d2 SS U1 U2 og) in HQ.
apply dotF_perpendicular; try neqs.
apply subF__eq0, (cancelF ((1 + 1) * (1 + 1))); [exact neq40|].
clear - HP HQ; revert HP HQ; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** cyclic_kite: Cyclic kite *)
Lemma cyclic_kite_grid : forall A B P Q,
  congruent A P B P -> congruent A Q B Q -> concyclic A B P Q -> ~ collinear A B P ->
  A <> Q -> B <> Q -> P <> Q ->
  perpendicular P A A Q.
Proof.
intros A B P Q HP HQ HCyc HNCol HAQ HBQ HPQ.
destruct (ncoll_diff A B P HNCol) as [HAB [HAP HBP]].
destruct (concyclic_center SS U1 U2 og A B P Q HCyc) as [O [HO1 [HO2 HO3]]].
unfold d2 in HO1, HO2, HO3.
apply (cong_d2 SS U1 U2 og) in HP; apply (cong_d2 SS U1 U2 og) in HQ.
assert (H := alg_r24 _ _ _ _ _ _ _ _ HO1 HO2 HO3
                     ltac:(clear - HP; revert HP; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz) ltac:(clear - HQ; revert HQ; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (Hn : ~ sqnF (cX A - cX O - (cX B - cX O)) (cY A - cY O - (cY B - cY O)) *
               sqnF (cX P - cX O - (cX Q - cX O)) (cY P - cY O - (cY Q - cY O)) =F= 0).
  {
  apply neqO_mul_neqO; intro Hz;
    [apply (d2_neq SS U1 U2 og A B HAB)|apply (d2_neq SS U1 U2 og P Q HPQ)];
    clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
apply (cancelF _ _ Hn) in H.
apply dotF_perpendicular; try neqs.
clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** midpoint_is_an_eqratio: Midpoint is an eqratio *)
Lemma midpoint_is_an_eqratio_grid : forall M A B N C D,
  midpoint M A B -> midpoint N C D -> A <> B -> C <> D ->
  equalRatios M A A B N C C D.
Proof.
intros M A B N C D HM HN HAB HCD.
destruct (mid_coords M A B HM) as [HM1 HM2].
destruct (mid_coords N C D HN) as [HN1 HN2].
apply (equalRatios_ER SS U1 U2 og); split; [exact HAB|split; [exact HCD|]].
apply subF__eq0, (cancelF ((1 + 1) * (1 + 1))); [exact neq40|].
clear - HM1 HM2 HN1 HN2; revert HM1 HM2 HN1 HN2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** simson_line_theorem: Simson's line theorem *)
Lemma simson_line_theorem_grid : forall A B C P L M N,
  concyclic A B C P -> collinear A L C -> perpendicular P L A C ->
  collinear M B C -> perpendicular P M B C -> collinear N A B ->
  perpendicular P N A B -> ~ collinear A B C ->
  collinear L M N.
Proof.
intros A B C P L M N HCyc HL HPL HM HPM HN HPN HNCol.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
destruct (concyclic_center SS U1 U2 og A B C P HCyc) as [O [HO1 [HO2 HO3]]].
assert (HK := alg_simson_circle (cX A - cX P) (cY A - cY P) (cX B - cX P) (cY B - cY P)
                                (cX C - cX P) (cY C - cY P) (cX O - cX P) (cY O - cY P)
                                ltac:(clear - HO3; revert HO3; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                                ltac:(clear - HO1 HO3; revert HO1 HO3; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                                ltac:(clear - HO2 HO3; revert HO2 HO3; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (HL1 := col_crossF SS U1 U2 og A L C HL).
assert (HM1 := col_crossF SS U1 U2 og M B C HM).
assert (HN1 := col_crossF SS U1 U2 og N A B HN).
assert (HL2 := perpendicular_dotF SS U1 U2 og P L A C HPL).
assert (HM2 := perpendicular_dotF SS U1 U2 og P M B C HPM).
assert (HN2 := perpendicular_dotF SS U1 U2 og P N A B HPN).
destruct (alg_simson_foot (cX A - cX P) (cY A - cY P) (cX C - cX P) (cY C - cY P)
                          (cX L - cX P) (cY L - cY P)
                          ltac:(clear - HL1; revert HL1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                          ltac:(clear - HL2; revert HL2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)) as [FL1 FL2].
destruct (alg_simson_foot (cX B - cX P) (cY B - cY P) (cX C - cX P) (cY C - cY P)
                          (cX M - cX P) (cY M - cY P)
                          ltac:(clear - HM1; revert HM1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                          ltac:(clear - HM2; revert HM2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)) as [FM1 FM2].
destruct (alg_simson_foot (cX A - cX P) (cY A - cY P) (cX B - cX P) (cY B - cY P)
                          (cX N - cX P) (cY N - cY P)
                          ltac:(clear - HN1; revert HN1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                          ltac:(clear - HN2; revert HN2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)) as [FN1 FN2].
assert (H := alg_simson_sub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FL1 FL2 FM1 FM2 FN1 FN2).
rewrite (alg_simson _ _ _ _ _ _ HK) in H.
assert (Hn : ~ sqnF (cX C - cX P - (cX A - cX P)) (cY C - cY P - (cY A - cY P)) *
               sqnF (cX C - cX P - (cX A - cX P)) (cY C - cY P - (cY A - cY P)) *
               sqnF (cX C - cX P - (cX B - cX P)) (cY C - cY P - (cY B - cY P)) *
               sqnF (cX B - cX P - (cX A - cX P)) (cY B - cY P - (cY A - cY P)) =F= 0).
  {
  assert (H1 := d2_neq SS U1 U2 og A C HAC).
  assert (H2 := d2_neq SS U1 U2 og B C HBC).
  assert (H3 := d2_neq SS U1 U2 og A B HAB).
  unfold d2 in H1, H2, H3.
  repeat apply neqO_mul_neqO;
    match goal with
    | Hn : ~ sqnF ?x ?y =F= 0 |- ~ sqnF _ _ =F= 0 =>
        let Hz := fresh in intro Hz; apply Hn; rewrite <- Hz; unfold sqnF; ring
    end.
  }
apply (cancelF _ _ Hn) in H.
apply crossF_collinear; clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** circumcenter_theorem: Circumcenter theorem *)
Lemma circumcenter_theorem_grid : forall A B C M N P X,
  midpoint M A B -> perpendicular X M A B -> midpoint N B C ->
  perpendicular X N B C -> midpoint P C A ->
  A <> B -> A <> C -> B <> C -> M <> X -> N <> X -> P <> X ->
  perpendicular X P C A.
Proof.
intros A B C M N P X HM HPM HN HPN HP HAB HAC HBC HMX HNX HPX.
destruct (mid_coords M A B HM) as [HM1 HM2].
destruct (mid_coords N B C HN) as [HN1 HN2].
destruct (mid_coords P C A HP) as [HP1 HP2].
assert (H1 := perpendicular_dotF SS U1 U2 og X M A B HPM).
assert (H2 := perpendicular_dotF SS U1 U2 og X N B C HPN).
apply dotF_perpendicular; try neqs.
assert (H3 : D2 X A =F= D2 X B) by (clear - HM1 HM2 H1; revert HM1 HM2 H1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz).
assert (H4 : D2 X B =F= D2 X C) by (clear - HN1 HN2 H2; revert HN1 HN2 H2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz).
apply subF__eq0, (cancelF ((1 + 1) * (1 + 1))); [exact neq40|].
clear - HP1 HP2 H3 H4; revert HP1 HP2 H3 H4; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** centroid_theorem: Centroid theorem *)
Lemma centroid_theorem_grid : forall A B C M N P X,
  midpoint M A B -> collinear M X C -> midpoint N B C -> collinear N X A ->
  midpoint P C A ->
  A <> B -> A <> C -> A <> N -> A <> X -> B <> C -> C <> M -> C <> X ->
  M <> X -> N <> X -> P <> X ->
  collinear X P B.
Proof.
intros A B C M N P X HM HCM HN HCN HP _ _ HAN _ _ HCM' _ _ _ _.
destruct (mid_coords M A B HM) as [HM1 HM2].
destruct (mid_coords N B C HN) as [HN1 HN2].
destruct (mid_coords P C A HP) as [HP1 HP2].
assert (H1 := col_crossF SS U1 U2 og M X C HCM).
assert (H2 := col_crossF SS U1 U2 og N X A HCN).
assert (H := alg_r48 (cX A) (cY A) (cX B) (cY B) (cX C) (cY C) (cX X) (cY X)
                     ltac:(clear - HM1 HM2 H1; revert HM1 HM2 H1; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                     ltac:(clear - HN1 HN2 H2; revert HN1 HN2 H2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (Hn : ~ sqnF (cX C + cX C - cX A - cX B) (cY C + cY C - cY A - cY B) *
               sqnF (cX A + cX A - cX B - cX C) (cY A + cY A - cY B - cY C) =F= 0).
  {
  apply neqO_mul_neqO; intro Hz.
  - apply (neqO_mul_neqO _ _ neq40 (d2_neq SS U1 U2 og C M HCM')).
    clear - HM1 HM2 Hz; revert HM1 HM2 Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  - apply (neqO_mul_neqO _ _ neq40 (d2_neq SS U1 U2 og A N HAN)).
    clear - HN1 HN2 Hz; revert HN1 HN2 Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
apply (cancelF _ _ Hn) in H.
apply crossF_collinear; refine (cancelF ((1 + 1) * (1 + 1)) _ neq40 _).
clear - HP1 HP2 H; revert HP1 HP2 H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** *** center_dia: Locate midpoint of hypotenuse *)
Lemma center_dia_grid : forall A M B C,
  congruent A M B M -> collinear B M C -> perpendicular A B A C ->
  A <> B -> A <> C -> A <> M -> B <> C -> B <> M -> C <> M ->
  midpoint M B C.
Proof.
intros A M B C HC HCol HP HAB HAC HAM HBC HBM HCM.
apply (cong_d2 SS U1 U2 og) in HC.
assert (H1 := perpendicular_dotF SS U1 U2 og A B A C HP).
assert (H2 := col_crossF SS U1 U2 og B M C HCol).
assert (H := alg_r76 (cX B - cX A) (cY B - cY A) (cX C - cX A) (cY C - cY A)
                     (cX M - cX A) (cY M - cY A) H1
                     ltac:(clear - HC; revert HC; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)
                     ltac:(clear - H2; revert H2; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz)).
assert (Hn : ~ sqnF (cX B - cX A) (cY B - cY A) *
               sqnF (cX C - cX A - (cX B - cX A)) (cY C - cY A - (cY B - cY A)) =F= 0).
  {
  apply neqO_mul_neqO; [apply (d2_neq SS U1 U2 og A B HAB)|].
  intro Hz; apply (d2_neq SS U1 U2 og B C HBC); clear - Hz; revert Hz; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
  }
apply (cancelF _ _ Hn) in H.
destruct (l7_20 M B C) as [|HM]; [Col| |contradiction|exact HM].
apply d2_cong; clear - H; revert H; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

End Grid.

(** ** Theorems on circles, isosceles triangles and bisectors *)

Lemma definition_of_cyclic : forall O A B C D,
  congruent O A O B -> congruent O B O C -> congruent O C O D -> ~ collinear A B C ->
  A <> O -> B <> O -> C <> O -> D <> O ->
  concyclic A B C D.
Proof.
intros O A B C D H1 H2 H3 _ _ _ _ _.
apply (circumcenter_concyclic O).
- split; [Cong|split; [Cong|apply all_coplanar]].
- apply cong_transitivity with O C; [Cong|].
  apply cong_transitivity with O B; Cong.
Qed.

Lemma same_arc_same_chord : forall A B C P Q R,
  concyclic A B C P -> concyclic A B C Q -> concyclic A B C R ->
  equalLineAngles C A C B R P R Q -> ~ collinear A B C ->
  A <> P -> A <> Q -> A <> R -> B <> P -> B <> Q -> B <> R -> C <> P ->
  C <> Q -> C <> R -> P <> Q -> P <> R -> Q <> R ->
  congruent A B P Q.
Proof. grid; apply (same_arc_same_chord_grid SS U1 U2 og). Qed.

Lemma base_of_half_triangle : forall E A B F C,
  midpoint E A B -> midpoint F A C -> A <> B -> A <> C -> B <> C ->
  parallel E F B C.
Proof.
intros E A B F C HE HF _ _ HBC; grid.
assert (HEF : E <> F)
  by (intro; subst F; apply HBC, (symmetric_point_uniqueness A E B C HE HF)).
destruct (midpoint_coords SS U1 U2 og E A B HE) as [H1 H2].
destruct (midpoint_coords SS U1 U2 og F A C HF) as [H3 H4].
apply (parallel_fcross SS U1 U2 og); split; [exact HEF|split; [exact HBC|]].
refine (cancelF ((1 + 1) * (1 + 1)) _ neq40 _).
clear - H1 H2 H3 H4; revert H1 H2 H3 H4; unfold fcross, vx, vy, crossF, TwoF; intros; nsatz.
Qed.

Lemma isosceles_triangle_equal_angles : forall O A B,
  congruent O A O B -> A <> B -> A <> O -> B <> O ->
  equalLineAngles O A A B A B O B.
Proof. grid; apply (isosceles_triangle_equal_angles_grid SS U1 U2 og). Qed.

Lemma equal_base_angles_imply_isosceles : forall A O B,
  equalLineAngles A O A B B A B O -> ~ collinear O A B ->
  congruent O A O B.
Proof. grid; apply (equal_base_angles_imply_isosceles_grid SS U1 U2 og). Qed.

Lemma arc_determines_inscribed_angles_tangent : forall O A B C X,
  circumcenter O A B C -> perpendicular O A A X -> ~ collinear A B C ->
  A <> O -> A <> X -> B <> O -> C <> O ->
  equalLineAngles A X A B C A C B.
Proof. grid; apply (arc_determines_inscribed_angles_tangent_grid SS U1 U2 og). Qed.

Lemma same_arc_giving_tangent : forall O A B C X,
  circumcenter O A B C -> equalLineAngles A X A B C A C B -> ~ collinear A B C ->
  A <> O -> A <> X -> B <> O -> C <> O ->
  perpendicular O A A X.
Proof. grid; apply (same_arc_giving_tangent_grid SS U1 U2 og). Qed.

Lemma central_angle_vs_inscribed_angle_1 : forall O A B C M,
  circumcenter O A B C -> midpoint M B C -> ~ collinear A B C ->
  A <> O -> B <> O -> C <> O -> M <> O ->
  equalLineAngles A B A C O B O M.
Proof. grid; apply (central_angle_vs_inscribed_angle_1_grid SS U1 U2 og). Qed.

Lemma central_angle_vs_inscribed_angle_2 : forall O A B C M,
  circumcenter O A B C -> collinear M B C -> equalLineAngles A B A C O B O M ->
  ~ collinear A B C ->
  A <> O -> B <> M -> B <> O -> C <> M -> C <> O -> M <> O ->
  midpoint M B C.
Proof. grid; apply (central_angle_vs_inscribed_angle_2_grid SS U1 U2 og). Qed.

Lemma cyclic_trapezoid : forall A B C D,
  concyclic A B C D -> parallel A B C D -> ~ collinear A B C ->
  A <> D -> B <> D -> C <> D ->
  equalLineAngles A D C D C D C B.
Proof. grid; apply (cyclic_trapezoid_grid SS U1 U2 og). Qed.

Lemma bisector_construction : forall M A B O,
  midpoint M A B -> perpendicular O M A B -> A <> B -> M <> O ->
  congruent O A O B.
Proof. grid; apply (bisector_construction_grid SS U1 U2 og). Qed.

Lemma bisector_is_perpendicular : forall A P B Q,
  congruent A P B P -> congruent A Q B Q ->
  A <> B -> A <> P -> A <> Q -> B <> P -> B <> Q -> P <> Q ->
  perpendicular A B P Q.
Proof. grid; apply (bisector_is_perpendicular_grid SS U1 U2 og). Qed.

Lemma cyclic_kite : forall A B P Q,
  congruent A P B P -> congruent A Q B Q -> concyclic A B P Q -> ~ collinear A B P ->
  A <> Q -> B <> Q -> P <> Q ->
  perpendicular P A A Q.
Proof. grid; apply (cyclic_kite_grid SS U1 U2 og). Qed.

Lemma midpoint_is_an_eqratio : forall M A B N C D,
  midpoint M A B -> midpoint N C D -> A <> B -> C <> D ->
  equalRatios M A A B N C C D.
Proof. grid; apply (midpoint_is_an_eqratio_grid SS U1 U2 og). Qed.

Lemma simson_line_theorem : forall A B C P L M N,
  concyclic A B C P -> collinear A L C -> perpendicular P L A C ->
  collinear M B C -> perpendicular P M B C -> collinear N A B ->
  perpendicular P N A B -> ~ collinear A B C ->
  A <> L -> A <> N -> A <> P -> B <> M -> B <> N -> B <> P -> C <> L ->
  C <> M -> C <> P -> L <> M -> L <> P -> M <> P -> N <> P ->
  collinear L M N.
Proof. intros; grid; apply (simson_line_theorem_grid SS U1 U2 og A B C P); assumption. Qed.

Lemma circumcenter_theorem : forall A B C M N P X,
  midpoint M A B -> perpendicular X M A B -> midpoint N B C ->
  perpendicular X N B C -> midpoint P C A ->
  A <> B -> A <> C -> B <> C -> M <> X -> N <> X -> P <> X ->
  perpendicular X P C A.
Proof. grid; apply (circumcenter_theorem_grid SS U1 U2 og). Qed.

Lemma centroid_theorem : forall A B C M N P X,
  midpoint M A B -> collinear M X C -> midpoint N B C -> collinear N X A ->
  midpoint P C A ->
  A <> B -> A <> C -> A <> N -> A <> X -> B <> C -> C <> M -> C <> X ->
  M <> X -> N <> X -> P <> X ->
  collinear X P B.
Proof. grid; apply (centroid_theorem_grid SS U1 U2 og). Qed.

Lemma midpoint_cong_properties : forall M A B, midpoint M A B -> A <> B -> congruent M A M B.
Proof. intros M A B [_ HC] _; Cong. Qed.

Lemma center_dia : forall A M B C,
  congruent A M B M -> collinear B M C -> perpendicular A B A C ->
  A <> B -> A <> C -> A <> M -> B <> C -> B <> M -> C <> M ->
  midpoint M B C.
Proof. grid; apply (center_dia_grid SS U1 U2 og). Qed.

(** ** Theorems of the algebra of angles and ratios *)

Lemma perpendiculars_give_parallel : forall A B C D E F,
  perpendicular A B C D -> perpendicular C D E F -> ~ collinear A B E ->
  C <> D -> E <> F ->
  parallel A B E F.
Proof. intros A B C D E F H1 H2 _ _ _; apply (perpendicular_perpendicular_parallel A B C D); assumption. Qed.

Lemma parallel_from_inclination : forall A B P Q C D,
  equalLineAngles A B P Q C D P Q -> A <> B -> C <> D -> P <> Q ->
  parallel A B C D.
Proof.
intros A B P Q C D HE _ _ _.
apply (equalLineAngles_zero A B C D P Q), equalLineAngles_swap_means, HE.
Qed.

Lemma right_triangles_common_angle_1 : forall A B C D E F G H,
  perpendicular A B C D -> perpendicular E F G H -> ~ parallel A B E F ->
  A <> B -> C <> D -> E <> F -> G <> H ->
  equalLineAngles A B E F C D G H.
Proof.
intros A B C D E F G H H1 H2 _ _ _ _ _.
apply equalLineAngles_perpendicular_perpendicular; assumption.
Qed.

Lemma sum_of_angles_of_a_triangle : forall A B C D E F M N P Q R U,
  equalLineAngles A B C D M N P Q -> equalLineAngles C D E F P Q R U ->
  ~ parallel A B E F ->
  A <> B -> C <> D -> E <> F -> M <> N -> P <> Q -> R <> U ->
  equalLineAngles A B E F M N R U.
Proof. intros; apply (equalLineAngles_add A B C D E F M N P Q R U); assumption. Qed.

Lemma ratio_cancellation : forall A B C D E F M N P Q R U,
  equalRatios A B C D M N P Q -> equalRatios C D E F P Q R U ->
  A <> B -> C <> D -> E <> F -> M <> N -> P <> Q -> R <> U ->
  equalRatios A B E F M N R U.
Proof. intros; apply (equalRatios_mul A B C D E F M N P Q R U); assumption. Qed.

Lemma right_triangles_common_angle_2 : forall A B P Q C D U V,
  equalLineAngles A B P Q C D U V -> perpendicular P Q U V ->
  A <> B -> C <> D -> P <> Q -> U <> V ->
  perpendicular A B C D.
Proof.
intros A B P Q C D U V HE HP _ _ _ _.
apply (equalLineAngles_right A B C D P Q U V); [apply equalLineAngles_swap_means, HE|exact HP].
Qed.

Lemma denominator_cancelling : forall A B P Q C D U V,
  equalRatios A B P Q C D U V -> congruent P Q U V ->
  A <> B -> C <> D -> P <> Q -> U <> V ->
  congruent A B C D.
Proof.
intros A B P Q C D U V HR HC HAB HCD HPQ HUV.
assert (H1 : equalRatios U V C D P Q C D)
  by (apply equalRatios_congruent; [Cong|exact HCD|exact HUV]).
assert (H2 := equalRatios_inv' U V C D P Q C D H1 HUV).
assert (H3 := equalRatios_trans A B P Q C D U V C D P Q HR H2).
apply (equalRatios_one A B C D P Q), (equalRatios_swap_means A B P Q C D P Q H3 HCD).
Qed.

Lemma disassembling_a_circle : forall O A B C,
  circumcenter O A B C -> ~ collinear A B C -> A <> O -> B <> O -> C <> O ->
  congruent O A O B /\ congruent O B O C.
Proof.
intros O A B C HO _ _ _ _; destruct (circumcenter_cong O A B C HO) as [H1 [H2 _]].
split; Cong.
Qed.

Lemma definition_of_circle : forall O A B C,
  congruent O A O B -> congruent O B O C -> ~ collinear A B C ->
  A <> O -> B <> O -> C <> O ->
  circumcenter O A B C.
Proof. intros O A B C H1 H2 _ _ _ _; split; [Cong|split; [Cong|apply all_coplanar]]. Qed.

(** ** Further theorems *)

Lemma central_half : forall O A B P X Y,
  circumcenter O A B P -> ~ collinear A B P -> O <> A ->
  perpendicular X Y A B ->
  equalLineAngles O A X Y P A P B.
Proof.
intros O A B P X Y HO HNCol HOA HP.
destruct (circumcenter_cong O A B P HO) as [H1 [H2 _]].
assert (HOB : O <> B) by (intro; subst B; apply HOA; symmetry; apply (cong_identity A O O); Cong).
assert (HOP : O <> P).
  { intro; subst P; apply HOB; symmetry; apply (cong_identity B O O); Cong. }
assert (H := circumcenter_characterization_2 O A P B X Y (is_circumcenter_perm_1 A B P O HO) ltac:(Col)
                 ltac:(auto) ltac:(auto) ltac:(auto) ltac:(apply perp_right_comm, HP)).
apply eLA_perm_2134, eLA_perm_5, equalLineAngles_sym, H.
Qed.

Lemma central_double : forall O A B P X Y,
  circumcenter O A B P -> ~ collinear A B P -> O <> A -> O <> B ->
  perpendicular X Y A B ->
  equalLineAngles O A X Y P A P B /\ equalLineAngles X Y O B P A P B.
Proof.
intros O A B P X Y HO HNCol HOA HOB HP.
split; [apply central_half; assumption|].
apply equalLineAngles_antisym, (central_half O B A P X Y);
  [apply is_circumcenter_perm_2, HO|Col|exact HOB|apply perp_right_comm, HP].
Qed.

End more_full_angles_theorems.
