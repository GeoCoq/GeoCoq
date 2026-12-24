(** * Theorems which use the orientation: similar and congruent triangles

    [sameOrientation] is [eqo] (corrected in orientation.v), characterized
    in coordinates by [eqo_crossP]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import GeoCoq.Main.Annexes.triangle_circle_theorems.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section similar_triangles_theorems.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing7 : ringF.
Add Field GeometricField7 : fieldF.

(** Two angles with the same full angle, the same orientation and
    proportional sides have the same cosine. *)
Lemma alg_sas : forall ax ay cx cy px py rx ry,
  sqnF ax ay * sqnF cx cy =F= sqnF px py * sqnF rx ry ->
  FAeqF ax ay cx cy px py rx ry ->
  PosF (crossF ax ay cx cy * crossF px py rx ry) ->
  dotF ax ay cx cy =F= dotF px py rx ry.
Proof.
intros ax ay cx cy px py rx ry Hn HFA Hpos.
set (x := crossF ax ay cx cy) in *; set (y := crossF px py rx ry) in *.
set (D1 := dotF ax ay cx cy); set (D2 := dotF px py rx ry).
assert (H1 : D1 * y =F= x * D2) by exact HFA.
assert (Hn' : D1 * D1 + x * x =F= D2 * D2 + y * y).
  { unfold D1, D2, x, y; rewrite 2 lagrangeF; exact Hn. }
assert (Hy : ~ y =F= 0) by (intro H; apply (posF_neq0 _ Hpos); rewrite H; ring).
assert (H2 : (y * y + D2 * D2) * (x * x - y * y) =F= 0) by nsatz.
apply (cancelF _ _ (posF_neq0 _ (posF_nonneg_add _ _ (posF_square _ Hy) (nonnegF_square D2)))) in H2.
assert (Hxy : ~ x + y =F= 0).
  { destruct (posF_mul_cases x y Hpos) as [[Hx Hy']|[Hx Hy']].
    - apply posF_neq0, posF_add; assumption.
    - intro H; apply (posF_neq0 _ (posF_add _ _ Hx Hy')).
      setoid_replace (- x + - y) with (- (x + y)) by ring; rewrite H; ring. }
assert (H3 : x =F= y).
  { apply subF__eq0, (cancelF (x + y)); [exact Hxy|].
    setoid_replace ((x + y) * (x - y)) with (x * x - y * y) by ring; exact H2. }
apply (cancel_eqF y); [exact Hy|].
rewrite (Rmul_comm ringF y D1), H1, H3; ring.
Qed.

Ltac grid := destruct exists_grid_spec as [SS [U1 [U2 og]]].
Ltac unf := unfold crossP, d2, FAeqF, dotF, crossF, sqnF in *.

(** ** sas_congruence_of_triangles_direct: SAS Congruence of triangles (Direct) *)
Lemma sas_congruence_of_triangles_direct : forall A B P Q C R,
  congruent A B P Q -> congruent B C Q R -> equalLineAngles B A B C Q P Q R ->
  sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesDirect A B C P Q R.
Proof.
intros A B P Q C R HC1 HC2 HE HO HAB HAC HBC HPQ HPR HQR.
split; [|exact HO].
split; [exact HC1|split; [|exact HC2]].
grid.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HO' := HO); apply (eqo_crossP SS U1 U2 og) in HO'.
apply (cong_d2 SS U1 U2 og) in HC1; apply (cong_d2 SS U1 U2 og) in HC2.
apply (cong_d2 SS U1 U2 og).
assert (Hn : sqnF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) * sqnF (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) =F=
             sqnF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) * sqnF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q))
  by (revert HC1 HC2; unf; intros; nsatz).
assert (Hp : PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                   crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)))
  by (setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                      crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R) by (unf; ring); exact HO').
assert (HD := alg_sas _ _ _ _ _ _ _ _ Hn HE Hp).
revert HD HC1 HC2; unf; intros; nsatz.
Qed.

(** ** sas_congruence_of_triangles_reverse: SAS Congruence of triangles (Reverse) *)
Lemma sas_congruence_of_triangles_reverse : forall A B P Q C R,
  congruent A B P Q -> congruent B C Q R -> equalLineAngles B A B C Q R Q P ->
  sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesReverse A B C P Q R.
Proof.
intros A B P Q C R HC1 HC2 HE HO HAB HAC HBC HPQ HPR HQR.
split; [|exact HO].
split; [exact HC1|split; [|exact HC2]].
grid.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HO' := HO); apply (eqo_crossP SS U1 U2 og) in HO'.
apply (cong_d2 SS U1 U2 og) in HC1; apply (cong_d2 SS U1 U2 og) in HC2.
apply (cong_d2 SS U1 U2 og).
assert (Hn : sqnF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) * sqnF (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) =F=
             sqnF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) * sqnF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q))
  by (revert HC1 HC2; unf; intros; nsatz).
assert (Hp : PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                   crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q)))
  by (setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q) by (unf; ring); exact HO').
assert (HD := alg_sas _ _ _ _ _ _ _ _ Hn HE Hp).
revert HD HC1 HC2; unf; intros; nsatz.
Qed.

(** The ratios of collinear segments, with the same relative position. *)
Lemma alg_ratio_sign : forall ux uy vx vy u'x u'y v'x v'y,
  crossF ux uy vx vy =F= 0 -> crossF u'x u'y v'x v'y =F= 0 ->
  sqnF ux uy * sqnF v'x v'y =F= sqnF vx vy * sqnF u'x u'y ->
  PosF (dotF ux uy vx vy * dotF u'x u'y v'x v'y) ->
  ~ sqnF ux uy =F= 0 -> ~ sqnF u'x u'y =F= 0 ->
  sqnF ux uy * dotF u'x u'y v'x v'y =F= dotF ux uy vx vy * sqnF u'x u'y.
Proof.
intros ux uy vx vy u'x u'y v'x v'y Hc Hc' HR Hpos Hu Hu'.
assert (Hx : dotF ux uy vx vy * dotF ux uy vx vy =F= sqnF ux uy * sqnF vx vy)
  by (rewrite <- lagrangeF, Hc; ring).
assert (Hy : dotF u'x u'y v'x v'y * dotF u'x u'y v'x v'y =F= sqnF u'x u'y * sqnF v'x v'y)
  by (rewrite <- lagrangeF, Hc'; ring).
set (x := dotF ux uy vx vy) in *; set (y := dotF u'x u'y v'x v'y) in *.
set (U := sqnF ux uy) in *; set (U' := sqnF u'x u'y) in *.
assert (H : (U * y + x * U') * (U * y - x * U') =F= 0) by nsatz.
assert (Hx0 : ~ x =F= 0) by (intro H0; apply (posF_neq0 _ Hpos); rewrite H0; ring).
assert (Hs : ~ U * y + x * U' =F= 0).
  { intro H0; apply (posF_neq0 (x * (U * y + x * U'))); [|rewrite H0; ring].
    setoid_replace (x * (U * y + x * U')) with (U * (x * y) + U' * (x * x)) by ring.
    apply posF_add; apply posF_mul; try apply posF_square; try assumption;
      apply sum_squares_pos; assumption. }
apply subF__eq0, (cancelF _ _ Hs), H.
Qed.

(** ** resolution_of_ratios: Resolution of ratios *)
Lemma resolution_of_ratios : forall A B C D E F,
  equalRatios A B A C D E D F -> collinear A B C -> collinear D E F ->
  sameRelativePosition A B C D E F ->
  A <> B -> A <> C -> B <> C -> D <> E -> D <> F -> E <> F ->
  equalRatios A B B C D E E F.
Proof.
intros A B C D E F HR HC1 HC2 HS HAB HAC HBC HDE HDF HEF; grid.
apply (equalRatios_ER SS U1 U2 og) in HR; destruct HR as [_ [_ HR]].
apply (col_crossP SS U1 U2 og) in HC1; apply (col_crossP SS U1 U2 og) in HC2.
assert (Hu := d2_neq SS U1 U2 og A B HAB); assert (Hv := d2_neq SS U1 U2 og A C HAC).
assert (Hu' := d2_neq SS U1 U2 og D E HDE).
assert (Hx0 : ~ dotP SS U1 U2 og B A C =F= 0).
  { intro H0; apply (neqO_mul_neqO _ _ Hu Hv).
    unfold d2; rewrite <- (lagrangeF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A)).
    revert H0 HC1; unfold dotP; unf; intros; nsatz. }
assert (Hpos := sameRelativePosition_dotP SS U1 U2 og A B C D E F HAB HAC HDE HDF HS Hx0).
assert (H := alg_ratio_sign _ _ _ _ _ _ _ _ HC1 HC2 HR Hpos Hu Hu').
apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
revert H HR; unfold dotP; unf; intros; nsatz.
Qed.

(** ** thales_theorem_2: Thales theorem II *)
Lemma thales_theorem_2 : forall O A B C D,
  equalRatios O A A C O B B D -> collinear O A C -> collinear O B D ->
  ~ collinear A B C -> sameRelativePosition A O C B O D ->
  A <> O -> B <> D -> B <> O -> C <> D -> C <> O -> D <> O ->
  parallel A B C D.
Proof.
intros O A B C D HR HC1 HC2 HNCol HS HAO HBD HBO HCD HCO HDO.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
grid.
apply (equalRatios_ER SS U1 U2 og) in HR; destruct HR as [_ [_ HR]].
apply (col_crossP SS U1 U2 og) in HC1; apply (col_crossP SS U1 U2 og) in HC2.
assert (Hc1 : crossF (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= 0)
  by (revert HC1; unf; intro; nsatz).
assert (Hc2 : crossF (cx SS U1 U2 og O - cx SS U1 U2 og B) (cy SS U1 U2 og O - cy SS U1 U2 og B) (cx SS U1 U2 og D - cx SS U1 U2 og B) (cy SS U1 U2 og D - cy SS U1 U2 og B) =F= 0)
  by (revert HC2; unf; intro; nsatz).
assert (HR' : sqnF (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og D - cx SS U1 U2 og B) (cy SS U1 U2 og D - cy SS U1 U2 og B) =F=
              sqnF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) * sqnF (cx SS U1 U2 og O - cx SS U1 U2 og B) (cy SS U1 U2 og O - cy SS U1 U2 og B))
  by (revert HR; unf; intro; nsatz).
assert (Hu := d2_neq SS U1 U2 og A O HAO); assert (Hv := d2_neq SS U1 U2 og A C HAC).
assert (Hu' := d2_neq SS U1 U2 og B O HBO).
assert (Hx0 : ~ dotP SS U1 U2 og O A C =F= 0).
  { intro H0; apply (neqO_mul_neqO _ _ Hu Hv).
    unfold d2; rewrite <- (lagrangeF (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A)).
    revert H0 Hc1; unfold dotP; unf; intros; nsatz. }
assert (Hpos := sameRelativePosition_dotP SS U1 U2 og A O C B O D
                  HAO HAC HBO HBD HS Hx0).
assert (H := alg_ratio_sign _ _ _ _ _ _ _ _ Hc1 Hc2 HR' Hpos Hu Hu').
assert (H' : sqnF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) *
             dotF (0 - (cx SS U1 U2 og B - cx SS U1 U2 og O)) (0 - (cy SS U1 U2 og B - cy SS U1 U2 og O))
                  (cx SS U1 U2 og D - cx SS U1 U2 og O - (cx SS U1 U2 og B - cx SS U1 U2 og O)) (cy SS U1 U2 og D - cy SS U1 U2 og O - (cy SS U1 U2 og B - cy SS U1 U2 og O)) =F=
             dotF (0 - (cx SS U1 U2 og A - cx SS U1 U2 og O)) (0 - (cy SS U1 U2 og A - cy SS U1 U2 og O))
                  (cx SS U1 U2 og C - cx SS U1 U2 og O - (cx SS U1 U2 og A - cx SS U1 U2 og O)) (cy SS U1 U2 og C - cy SS U1 U2 og O - (cy SS U1 U2 og A - cy SS U1 U2 og O)) *
             sqnF (cx SS U1 U2 og B - cx SS U1 U2 og O) (cy SS U1 U2 og B - cy SS U1 U2 og O))
  by (revert H; unfold dotP; unf; intro; nsatz).
assert (Hc1' : crossF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O) =F= 0)
  by (revert HC1; unf; intro; nsatz).
assert (Hc2' : crossF (cx SS U1 U2 og B - cx SS U1 U2 og O) (cy SS U1 U2 og B - cy SS U1 U2 og O) (cx SS U1 U2 og D - cx SS U1 U2 og O) (cy SS U1 U2 og D - cy SS U1 U2 og O) =F= 0)
  by (revert HC2; unf; intro; nsatz).
assert (HT := alg_r27 _ _ _ _ _ _ _ _ Hc1' Hc2' H').
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og O A (not_eq_sym HAO))
                                    (d2_neq SS U1 U2 og O B (not_eq_sym HBO)))) in HT.
apply (crossF_parallel SS U1 U2 og); [auto|auto|].
revert HT; unfold full_angles_coordinates.vx, full_angles_coordinates.vy; unf; intro; nsatz.
Qed.

(** Two angles with the same full angle and the same orientation have the
    same cosine. *)
Lemma alg_fa_cos : forall ax ay cx cy px py rx ry na nc np nr,
  na * na =F= sqnF ax ay -> nc * nc =F= sqnF cx cy ->
  np * np =F= sqnF px py -> nr * nr =F= sqnF rx ry ->
  NonnegF na -> NonnegF nc -> NonnegF np -> NonnegF nr ->
  FAeqF ax ay cx cy px py rx ry -> PosF (crossF ax ay cx cy * crossF px py rx ry) ->
  dotF ax ay cx cy * np * nr =F= dotF px py rx ry * na * nc.
Proof.
intros ax ay cx cy px py rx ry na nc np nr Ha Hc Hp Hr Hna Hnc Hnp Hnr HFA Hpos.
assert (HN1 : (na * nc) * (na * nc) =F= dotF ax ay cx cy * dotF ax ay cx cy +
                                        crossF ax ay cx cy * crossF ax ay cx cy)
  by (rewrite lagrangeF, <- Ha, <- Hc; ring).
assert (HN2 : (np * nr) * (np * nr) =F= dotF px py rx ry * dotF px py rx ry +
                                        crossF px py rx ry * crossF px py rx ry)
  by (rewrite lagrangeF, <- Hp, <- Hr; ring).
unfold FAeqF in HFA.
set (x := crossF ax ay cx cy) in *; set (y := crossF px py rx ry) in *.
set (D1 := dotF ax ay cx cy) in *; set (D2 := dotF px py rx ry) in *.
assert (Hy : ~ y =F= 0) by (intro H; apply (posF_neq0 _ Hpos); rewrite H; ring).
assert (Hsq : (y * (na * nc)) * (y * (na * nc)) =F= (x * (np * nr)) * (x * (np * nr))) by nsatz.
assert (Hyx : y * (na * nc) =F= x * (np * nr)).
  { destruct (posF_mul_cases x y Hpos) as [[Hx Hy']|[Hx Hy']].
    - apply sqrt_unique; [| |exact Hsq]; apply nonnegF_mul;
        first [right; assumption|apply nonnegF_mul; assumption].
    - assert (H : (- y) * (na * nc) =F= (- x) * (np * nr)).
        { apply sqrt_unique; [| |nsatz]; apply nonnegF_mul;
            first [right; assumption|apply nonnegF_mul; assumption]. }
      setoid_replace (y * (na * nc)) with (- ((- y) * (na * nc))) by ring.
      rewrite H; ring. }
apply (cancel_eqF y); [exact Hy|nsatz].
Qed.

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Lemma fa_cos : forall A B C D E F,
  FAeqF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)
        (cx SS U1 U2 og D - cx SS U1 U2 og E) (cy SS U1 U2 og D - cy SS U1 U2 og E) (cx SS U1 U2 og F - cx SS U1 U2 og E) (cy SS U1 U2 og F - cy SS U1 U2 og E) ->
  PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
        crossF (cx SS U1 U2 og D - cx SS U1 U2 og E) (cy SS U1 U2 og D - cy SS U1 U2 og E) (cx SS U1 U2 og F - cx SS U1 U2 og E) (cy SS U1 U2 og F - cy SS U1 U2 og E)) ->
  cosEq SS U1 U2 og A B C D E F.
Proof.
intros A B C D E F HFA Hpos; unfold cosEq, dotP, nP.
apply alg_fa_cos; try apply pythF_sq; try apply pythF_nonneg; assumption.
Qed.

Lemma cosEq_swap1 : forall A B C D E F,
  cosEq SS U1 U2 og A B C D E F -> cosEq SS U1 U2 og C B A D E F.
Proof. unfold cosEq, dotP; intros; unf; nsatz. Qed.

Lemma cosEq_swap2 : forall A B C D E F,
  cosEq SS U1 U2 og A B C D E F -> cosEq SS U1 U2 og A B C F E D.
Proof. unfold cosEq, dotP; intros; unf; nsatz. Qed.

Lemma eqo_pos : forall A B C P Q R, eqo A B C P Q R ->
  PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
        crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)).
Proof.
intros A B C P Q R H; apply (eqo_crossP SS U1 U2 og) in H.
setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q))
  with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R) by (unf; ring).
exact H.
Qed.

(** AA similarity: the three angles are congruent. *)
Lemma aa_similar_direct : forall A B C P Q R,
  equalLineAngles B A B C Q P Q R -> equalLineAngles C A C B R P R Q ->
  eqo A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTriangles A B C P Q R.
Proof.
intros A B C P Q R HE1 HE2 HO HAB HAC HBC HPQ HPR HQR.
apply (FA_FAeqF SS U1 U2 og) in HE1; apply (FA_FAeqF SS U1 U2 og) in HE2.
assert (Hpos := eqo_pos A B C P Q R HO).
assert (H3 := alg_third_angle _ _ _ _ _ _ _ _ HE1
                ltac:(revert HE2; unf; intro; nsatz)).
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og B C HBC)
                                    (d2_neq SS U1 U2 og Q R HQR))) in H3.
split; [|split].
- apply (cosEq__conga SS U1 U2 og); auto; apply fa_cos; [exact HE1|exact Hpos].
- apply (cosEq__conga SS U1 U2 og); auto; apply cosEq_swap1, cosEq_swap2, fa_cos; [exact HE2|].
  setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                  crossF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R))
    with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
          crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) by (unf; ring).
  exact Hpos.
- apply (cosEq__conga SS U1 U2 og); auto; apply cosEq_swap1, cosEq_swap2, fa_cos.
  + apply subF__eq0; revert H3; unf; intro; nsatz.
  + setoid_replace (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) *
                    crossF (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P) (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P))
      with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
            crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) by (unf; ring).
    exact Hpos.
Qed.

Lemma aa_similar_reverse : forall A B C P Q R,
  equalLineAngles B A B C Q R Q P -> equalLineAngles C A C B R Q R P ->
  eqo A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTriangles A B C P Q R.
Proof.
intros A B C P Q R HE1 HE2 HO HAB HAC HBC HPQ HPR HQR.
apply (FA_FAeqF SS U1 U2 og) in HE1; apply (FA_FAeqF SS U1 U2 og) in HE2.
assert (Hpos := eqo_pos A B C P R Q HO).
assert (Hpos' : PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q)))
  by (setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q))
        with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
              crossF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)) by (unf; ring);
      exact Hpos).
assert (H3 := alg_third_angle_rev (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)
                (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) HE1
                ltac:(revert HE2; unf; intro; nsatz)).
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og B C HBC)
                                    (d2_neq SS U1 U2 og Q R HQR))) in H3.
split; [|split].
- apply (cosEq__conga SS U1 U2 og); auto; apply cosEq_swap2, fa_cos; [exact HE1|exact Hpos'].
- apply (cosEq__conga SS U1 U2 og); auto; apply cosEq_swap1, fa_cos; [exact HE2|].
  setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                  crossF (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R))
    with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
          crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q)) by (unf; ring).
  exact Hpos'.
- apply (cosEq__conga SS U1 U2 og); auto; apply cosEq_swap1, fa_cos.
  + apply subF__eq0; revert H3; unf; intro; nsatz.
  + setoid_replace (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) *
                    crossF (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P) (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P))
      with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
            crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q)) by (unf; ring).
    exact Hpos'.
Qed.

End Grid.

(** ** aa_similarity_of_triangles_direct, aa_similarity_of_triangles_reverse: AA Similarity of triangles *)
Lemma aa_similarity_of_triangles_direct : forall B A C Q P R,
  equalLineAngles B A B C Q P Q R -> equalLineAngles C A C B R P R Q ->
  sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesDirect A B C P Q R.
Proof.
intros; grid; split; [apply (aa_similar_direct SS U1 U2 og)|]; assumption.
Qed.

Lemma aa_similarity_of_triangles_reverse : forall B A C Q R P,
  equalLineAngles B A B C Q R Q P -> equalLineAngles C A C B R Q R P ->
  sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesReverse A B C P Q R.
Proof.
intros; grid; split; [apply (aa_similar_reverse SS U1 U2 og)|]; assumption.
Qed.

(** ** asa_congruence_of_triangles_direct, asa_congruence_of_triangles_reverse: ASA Congruence of triangles *)
Lemma asa_congruence_of_triangles_direct : forall B A C Q P R,
  equalLineAngles B A B C Q P Q R -> equalLineAngles C A C B R P R Q ->
  congruent A B P Q -> sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesDirect A B C P Q R.
Proof.
intros B A C Q P R HE1 HE2 HC HO HAB HAC HBC HPQ HPR HQR.
split; [|exact HO].
apply cong_conga3_cong3; [destruct HO as [HN _]; exact HN|exact HC|].
grid; apply (aa_similar_direct SS U1 U2 og); assumption.
Qed.

Lemma asa_congruence_of_triangles_reverse : forall B A C Q R P,
  equalLineAngles B A B C Q R Q P -> equalLineAngles C A C B R Q R P ->
  congruent A B P Q -> sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesReverse A B C P Q R.
Proof.
intros B A C Q R P HE1 HE2 HC HO HAB HAC HBC HPQ HPR HQR.
split; [|exact HO].
apply cong_conga3_cong3; [destruct HO as [HN _]; exact HN|exact HC|].
grid; apply (aa_similar_reverse SS U1 U2 og); assumption.
Qed.

Section Grid2.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation D2 := (d2 SS U1 U2 og).

Lemma d2_sym : forall A B, D2 A B =F= D2 B A.
Proof. intros; unf; ring. Qed.

(** SSS: the triangles ABC and PQR have proportional sides (ratio k). *)
Lemma sss_cosEq : forall A B C P Q R k, PosF k ->
  D2 B A * k =F= D2 Q P -> D2 B C * k =F= D2 Q R -> D2 A C * k =F= D2 P R ->
  cosEq SS U1 U2 og A B C P Q R.
Proof.
intros A B C P Q R k Hk H1 H2 H3.
assert (Hdot : dotP SS U1 U2 og P Q R =F= k * dotP SS U1 U2 og A B C).
  { apply subF__eq0, (cancelF (1 + 1)); [apply neq20|].
    revert H1 H2 H3; unfold dotP; unf; intros; nsatz. }
assert (Hn : nP SS U1 U2 og Q P * nP SS U1 U2 og Q R =F=
             k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C)).
  { apply sqrt_unique.
    - apply nonnegF_mul; apply pythF_nonneg.
    - apply nonnegF_mul; [right; exact Hk|apply nonnegF_mul; apply pythF_nonneg].
    - setoid_replace (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R * (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R))
        with ((nP SS U1 U2 og Q P * nP SS U1 U2 og Q P) * (nP SS U1 U2 og Q R * nP SS U1 U2 og Q R)) by ring.
      setoid_replace (k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C) * (k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C)))
        with ((nP SS U1 U2 og B A * nP SS U1 U2 og B A) * k * ((nP SS U1 U2 og B C * nP SS U1 U2 og B C) * k)) by ring.
      rewrite 4 nP_sq, H1, H2; reflexivity. }
unfold cosEq.
setoid_replace (dotP SS U1 U2 og A B C * nP SS U1 U2 og Q P * nP SS U1 U2 og Q R)
  with (dotP SS U1 U2 og A B C * (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R)) by ring.
rewrite Hn, Hdot; ring.
Qed.

Lemma scale_similar : forall A B C P Q R k, PosF k ->
  D2 B A * k =F= D2 Q P -> D2 B C * k =F= D2 Q R -> D2 C A * k =F= D2 R P ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTriangles A B C P Q R.
Proof.
intros A B C P Q R k Hk Hk1 Hk2 Hk3 HAB HAC HBC HPQ HPR HQR.
assert (S1 := d2_sym A B); assert (S2 := d2_sym P Q); assert (S3 := d2_sym C B);
assert (S4 := d2_sym R Q); assert (S5 := d2_sym A C); assert (S6 := d2_sym P R).
split; [|split]; apply (cosEq__conga SS U1 U2 og); auto; apply (sss_cosEq _ _ _ _ _ _ k Hk);
  nsatz.
Qed.

Lemma nP_sym : forall A B, nP SS U1 U2 og A B =F= nP SS U1 U2 og B A.
Proof.
intros; apply sqrt_unique; try apply pythF_nonneg; rewrite 2 nP_sq; apply d2_sym.
Qed.

Lemma nn_scale : forall A B C P Q R k, PosF k ->
  D2 B A * k =F= D2 Q P -> D2 B C * k =F= D2 Q R ->
  nP SS U1 U2 og Q P * nP SS U1 U2 og Q R =F= k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C).
Proof.
intros A B C P Q R k Hk H1 H2; apply sqrt_unique.
- apply nonnegF_mul; apply pythF_nonneg.
- apply nonnegF_mul; [right; exact Hk|apply nonnegF_mul; apply pythF_nonneg].
- setoid_replace (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R * (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R))
    with ((nP SS U1 U2 og Q P * nP SS U1 U2 og Q P) * (nP SS U1 U2 og Q R * nP SS U1 U2 og Q R)) by ring.
  setoid_replace (k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C) * (k * (nP SS U1 U2 og B A * nP SS U1 U2 og B C)))
    with ((nP SS U1 U2 og B A * nP SS U1 U2 og B A) * k * ((nP SS U1 U2 og B C * nP SS U1 U2 og B C) * k)) by ring.
  rewrite 4 nP_sq, H1, H2; reflexivity.
Qed.

(** SAS: the third side has the same ratio. *)
Lemma sas_scale : forall A B C P Q R k, PosF k ->
  cosEq SS U1 U2 og A B C P Q R ->
  D2 B A * k =F= D2 Q P -> D2 B C * k =F= D2 Q R -> A <> B -> C <> B ->
  D2 C A * k =F= D2 R P.
Proof.
intros A B C P Q R k Hk HCos H1 H2 HAB HCB.
assert (Hn := nn_scale A B C P Q R k Hk H1 H2).
assert (HnB : ~ nP SS U1 U2 og B A * nP SS U1 U2 og B C =F= 0)
  by (apply neqO_mul_neqO; apply posF_neq0, nP_pos; auto).
assert (Hd : dotP SS U1 U2 og P Q R =F= k * dotP SS U1 U2 og A B C).
  { apply (cancel_eqF (nP SS U1 U2 og B A * nP SS U1 U2 og B C)); [exact HnB|].
    unfold cosEq in HCos; nsatz. }
apply subF__eq0, (cancelF (1 + 1)); [apply neq20|].
revert Hd H1 H2; unfold dotP; unf; intros; nsatz.
Qed.

(** The sine: (B - A) x (C - A) / (|BA| |BC|). *)
Lemma cos_sin : forall A B C P Q R,
  cosEq SS U1 U2 og A B C P Q R ->
  PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
        crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) ->
  crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
  (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R) =F=
  crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) *
  (nP SS U1 U2 og B A * nP SS U1 U2 og B C).
Proof.
intros A B C P Q R HCos Hpos; unfold cosEq, dotP in HCos.
assert (Ha := nP_sq SS U1 U2 og B A); assert (Hc := nP_sq SS U1 U2 og B C);
assert (Hp := nP_sq SS U1 U2 og Q P); assert (Hr := nP_sq SS U1 U2 og Q R); unfold d2 in *.
set (x := crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)) in *.
set (y := crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) in *.
assert (HN1 := lagrangeF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)).
assert (HN2 := lagrangeF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)).
fold x in HN1; fold y in HN2.
set (D1 := dotF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)) in *.
set (D2' := dotF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) in *.
set (na := nP SS U1 U2 og B A) in *; set (nc := nP SS U1 U2 og B C) in *.
set (np := nP SS U1 U2 og Q P) in *; set (nr := nP SS U1 U2 og Q R) in *.
assert (E1 : D1 * D1 * (np * nr) * (np * nr) =F= D2' * D2' * (na * nc) * (na * nc)).
  { setoid_replace (D1 * D1 * (np * nr) * (np * nr)) with ((D1 * np * nr) * (D1 * np * nr)) by ring.
    rewrite HCos; ring. }
assert (Hsq : (x * (np * nr)) * (x * (np * nr)) =F= (y * (na * nc)) * (y * (na * nc))).
  { setoid_replace ((x * (np * nr)) * (x * (np * nr))) with (x * x * ((np * np) * (nr * nr))) by ring.
    setoid_replace ((y * (na * nc)) * (y * (na * nc))) with (y * y * ((na * na) * (nc * nc))) by ring.
    rewrite Hp, Hr, Ha, Hc.
    setoid_replace (D1 * D1 * (np * nr) * (np * nr)) with (D1 * D1 * ((np * np) * (nr * nr))) in E1 by ring.
    setoid_replace (D2' * D2' * (na * nc) * (na * nc)) with (D2' * D2' * ((na * na) * (nc * nc))) in E1 by ring.
    rewrite Hp, Hr, Ha, Hc in E1.
    nsatz. }
assert (Hnn : NonnegF (np * nr) /\ NonnegF (na * nc))
  by (split; apply nonnegF_mul; apply pythF_nonneg).
destruct Hnn as [Hn1 Hn2].
destruct (posF_mul_cases x y Hpos) as [[Hx Hy]|[Hx Hy]].
- apply sqrt_unique; [| |exact Hsq]; apply nonnegF_mul; first [right; assumption|assumption].
- assert (H : (- x) * (np * nr) =F= (- y) * (na * nc)).
    { apply sqrt_unique; [| |nsatz]; apply nonnegF_mul; first [right; assumption|assumption]. }
  setoid_replace (x * (np * nr)) with (- ((- x) * (np * nr))) by ring.
  rewrite H; ring.
Qed.

Lemma cos_fa : forall A B C P Q R,
  cosEq SS U1 U2 og A B C P Q R ->
  PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
        crossF (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q)) ->
  P <> Q -> R <> Q ->
  FAeqF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B)
        (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q) (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q).
Proof.
intros A B C P Q R HCos Hpos HPQ HRQ.
assert (HS := cos_sin A B C P Q R HCos Hpos).
assert (Hn : ~ nP SS U1 U2 og Q P * nP SS U1 U2 og Q R =F= 0)
  by (apply neqO_mul_neqO; apply posF_neq0, nP_pos; auto).
unfold cosEq, dotP in HCos; unfold FAeqF.
apply (cancel_eqF (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R)); [exact Hn|nsatz].
Qed.

Lemma sss_similar : forall A B C P Q R,
  ER SS U1 U2 og B A B C Q P Q R -> ER SS U1 U2 og C A C B R P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTriangles A B C P Q R.
Proof.
intros A B C P Q R [_ [_ H1]] [_ [_ H2]] HAB HAC HBC HPQ HPR HQR.
assert (HBA := d2_neq SS U1 U2 og B A (not_eq_sym HAB)).
assert (HCB := d2_neq SS U1 U2 og C B (not_eq_sym HBC)).
set (k := D2 Q P / D2 B A).
assert (Hk : PosF k).
  { unfold k; setoid_replace (D2 Q P / D2 B A) with (D2 Q P * (1 / D2 B A)) by (field; exact HBA).
    apply posF_mul; [apply d2_pos; auto|apply posF_inv, d2_pos; auto]. }
assert (Hk1 : D2 B A * k =F= D2 Q P) by (unfold k; field; exact HBA).
assert (Hk2 : D2 B C * k =F= D2 Q R).
  { apply (cancel_eqF (D2 B A)); [exact HBA|]; nsatz. }
assert (Hk3 : D2 C A * k =F= D2 R P).
  { apply (cancel_eqF (D2 C B)); [exact HCB|].
    assert (S1 := d2_sym C B); assert (S2 := d2_sym R Q); nsatz. }
apply (scale_similar A B C P Q R k); assumption.
Qed.


Lemma ratio_scale : forall A B C P Q R, ER SS U1 U2 og B A B C Q P Q R ->
  A <> B -> P <> Q ->
  exists k, PosF k /\ D2 B A * k =F= D2 Q P /\ D2 B C * k =F= D2 Q R.
Proof.
intros A B C P Q R [_ [_ H1]] HAB HPQ.
assert (HBA := d2_neq SS U1 U2 og B A (not_eq_sym HAB)).
exists (D2 Q P / D2 B A); split; [|split].
- setoid_replace (D2 Q P / D2 B A) with (D2 Q P * (1 / D2 B A)) by (field; exact HBA).
  apply posF_mul; [apply d2_pos; auto|apply posF_inv, d2_pos; auto].
- field; exact HBA.
- apply (cancel_eqF (D2 B A)); [exact HBA|].
  setoid_replace (D2 B A * (D2 B C * (D2 Q P / D2 B A))) with (D2 B C * D2 Q P)
    by (field; exact HBA).
  symmetry; exact H1.
Qed.

Ltac sym_norms :=
  repeat match goal with
  | |- context[nP SS U1 U2 og ?A ?B] =>
      let H := fresh "Hs" in assert (H := nP_sym A B); revert H
  end; intros.

(** The ratios of the sides of two triangles whose sines are proportional
    (law of sines). *)
Lemma sines_ratios : forall A B C P Q R y,
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  crossP SS U1 U2 og A B C * (nP SS U1 U2 og P Q * nP SS U1 U2 og P R) =F=
  y * (nP SS U1 U2 og A B * nP SS U1 U2 og A C) ->
  crossP SS U1 U2 og A B C * (nP SS U1 U2 og Q P * nP SS U1 U2 og Q R) =F=
  y * (nP SS U1 U2 og B A * nP SS U1 U2 og B C) ->
  crossP SS U1 U2 og A B C * (nP SS U1 U2 og R Q * nP SS U1 U2 og R P) =F=
  y * (nP SS U1 U2 og C B * nP SS U1 U2 og C A) ->
  ~ crossP SS U1 U2 og A B C =F= 0 ->
  ER SS U1 U2 og B A B C Q P Q R /\ ER SS U1 U2 og B C A C Q R P R.
Proof.
intros A B C P Q R y HAB HAC HBC HPQ HPR HQR SA SB SC Hx.
assert (S1 := nP_sym A B); assert (S2 := nP_sym A C); assert (S3 := nP_sym B C);
assert (S4 := nP_sym P Q); assert (S5 := nP_sym P R); assert (S6 := nP_sym Q R).
assert (E1 : nP SS U1 U2 og P Q * nP SS U1 U2 og C B =F= nP SS U1 U2 og R Q * nP SS U1 U2 og A B).
  { apply (cancel_eqF (crossP SS U1 U2 og A B C * nP SS U1 U2 og P R));
      [apply neqO_mul_neqO; [exact Hx|apply posF_neq0, nP_pos; auto]|nsatz]. }
assert (E2 : nP SS U1 U2 og Q R * nP SS U1 U2 og A C =F= nP SS U1 U2 og P R * nP SS U1 U2 og B C).
  { apply (cancel_eqF (crossP SS U1 U2 og A B C * nP SS U1 U2 og P Q));
      [apply neqO_mul_neqO; [exact Hx|apply posF_neq0, nP_pos; auto]|nsatz]. }
assert (Q1 := nP_sq SS U1 U2 og P Q); assert (Q2 := nP_sq SS U1 U2 og C B);
assert (Q3 := nP_sq SS U1 U2 og R Q); assert (Q4 := nP_sq SS U1 U2 og A B);
assert (Q5 := nP_sq SS U1 U2 og Q R); assert (Q6 := nP_sq SS U1 U2 og A C);
assert (Q7 := nP_sq SS U1 U2 og P R); assert (Q8 := nP_sq SS U1 U2 og B C).
assert (T1 := d2_sym B A); assert (T2 := d2_sym Q P); assert (T3 := d2_sym C B);
assert (T4 := d2_sym R Q).
split; (split; [auto|split; [auto|]]); nsatz.
Qed.

End Grid2.

(** ** sss_similarity_of_triangles_direct, sss_similarity_of_triangles_reverse: SSS Similarity of triangles *)
Lemma sss_similarity_of_triangles_direct : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalRatios C A C B R P R Q ->
  sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesDirect A B C P Q R.
Proof.
intros B A C Q P R H1 H2 HO HAB HAC HBC HPQ HPR HQR; grid.
split; [|exact HO].
apply (sss_similar SS U1 U2 og); try apply (equalRatios_ER SS U1 U2 og); assumption.
Qed.

Lemma sss_similarity_of_triangles_reverse : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalRatios C A C B R P R Q ->
  sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesReverse A B C P Q R.
Proof.
intros B A C Q P R H1 H2 HO HAB HAC HBC HPQ HPR HQR; grid.
split; [|exact HO].
apply (sss_similar SS U1 U2 og); try apply (equalRatios_ER SS U1 U2 og); assumption.
Qed.

(** ** similarity_without_scaling_direct, similarity_without_scaling_reverse: Similarity without scaling *)
Lemma sss_cong : forall A B C P Q R,
  equalRatios B A B C Q P Q R -> equalRatios C A C B R P R Q -> congruent A B P Q ->
  A <> B -> B <> C -> congruentTriangles A B C P Q R.
Proof.
intros A B C P Q R H1 H2 HC HAB HBC; grid.
apply (equalRatios_ER SS U1 U2 og) in H1; destruct H1 as [_ [_ H1]].
apply (equalRatios_ER SS U1 U2 og) in H2; destruct H2 as [_ [_ H2]].
assert (HC' := HC); apply (cong_d2 SS U1 U2 og) in HC'.
assert (HBA := d2_neq SS U1 U2 og B A (not_eq_sym HAB)).
assert (HCB := d2_neq SS U1 U2 og C B (not_eq_sym HBC)).
assert (H3 : d2 SS U1 U2 og Q R =F= d2 SS U1 U2 og B C).
  { apply (cancel_eqF (d2 SS U1 U2 og B A)); [exact HBA|]; revert H1 HC'; unf; intros; nsatz. }
assert (H4 : d2 SS U1 U2 og A C =F= d2 SS U1 U2 og P R).
  { apply (cancel_eqF (d2 SS U1 U2 og C B)); [exact HCB|]; revert H2 H3; unf; intros; nsatz. }
split; [exact HC|split; apply (cong_d2 SS U1 U2 og); [exact H4|]].
revert H3; unf; intro; nsatz.
Qed.

Lemma similarity_without_scaling_direct : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalRatios C A C B R P R Q ->
  congruent A B P Q -> sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesDirect A B C P Q R.
Proof. intros; split; [apply sss_cong|]; assumption. Qed.

Lemma similarity_without_scaling_reverse : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalRatios C A C B R P R Q ->
  congruent A B P Q -> sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  congruentTrianglesReverse A B C P Q R.
Proof. intros; split; [apply sss_cong|]; assumption. Qed.

(** ** sas_similarity_of_triangles_direct, sas_similarity_of_triangles_reverse: SAS Similarity of triangles *)
Lemma sas_similarity_of_triangles_direct : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalLineAngles B A B C Q P Q R ->
  sameOrientation A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesDirect A B C P Q R.
Proof.
intros B A C Q P R HR HE HO HAB HAC HBC HPQ HPR HQR; grid.
split; [|exact HO].
apply (equalRatios_ER SS U1 U2 og) in HR.
destruct (ratio_scale SS U1 U2 og A B C P Q R HR HAB HPQ) as [k [Hk [Hk1 Hk2]]].
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HCos := fa_cos SS U1 U2 og A B C P Q R HE (eqo_pos SS U1 U2 og A B C P Q R HO)).
assert (Hk3 := sas_scale SS U1 U2 og A B C P Q R k Hk HCos Hk1 Hk2 HAB (not_eq_sym HBC)).
apply (scale_similar SS U1 U2 og A B C P Q R k); assumption.
Qed.

Lemma sas_similarity_of_triangles_reverse : forall B A C Q P R,
  equalRatios B A B C Q P Q R -> equalLineAngles B A B C Q R Q P ->
  sameOrientation A B C P R Q ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  similarTrianglesReverse A B C P Q R.
Proof.
intros B A C Q P R HR HE HO HAB HAC HBC HPQ HPR HQR; grid.
split; [|exact HO].
apply (equalRatios_ER SS U1 U2 og) in HR.
destruct (ratio_scale SS U1 U2 og A B C P Q R HR HAB HPQ) as [k [Hk [Hk1 Hk2]]].
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (Hpos := eqo_pos SS U1 U2 og A B C P R Q HO).
assert (HCos : cosEq SS U1 U2 og A B C P Q R).
  { apply cosEq_swap2, fa_cos; [exact HE|].
    setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                    crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q))
      with (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
            crossF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)) by (unf; ring).
    exact Hpos. }
assert (Hk3 := sas_scale SS U1 U2 og A B C P Q R k Hk HCos Hk1 Hk2 HAB (not_eq_sym HBC)).
apply (scale_similar SS U1 U2 og A B C P Q R k); assumption.
Qed.

(** ** similar_triangles_direct_properties, similar_triangles_reverse_properties: Properties of similar triangles *)
Lemma similar_triangles_direct_properties : forall A B C P Q R,
  similarTrianglesDirect A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  equalLineAngles B A B C Q P Q R /\ equalLineAngles A B A C P Q P R /\
  equalLineAngles A C B C P R Q R /\ equalRatios B A B C Q P Q R /\
  equalRatios B C A C Q R P R.
Proof.
intros A B C P Q R [[HcB [HcC HcA]] HO] HAB HAC HBC HPQ HPR HQR; grid.
apply (conga__cosEq SS U1 U2 og) in HcB; apply (conga__cosEq SS U1 U2 og) in HcC;
apply (conga__cosEq SS U1 U2 og) in HcA.
assert (Hp := eqo_pos SS U1 U2 og A B C P Q R HO).
assert (HO' := HO); apply (eqo_crossP SS U1 U2 og) in HO'.
assert (HpC : PosF (crossF (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) *
                    crossF (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R)))
  by (setoid_replace (crossF (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) *
                      crossF (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R) by (unf; ring); exact HO').
assert (HpA : PosF (crossF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) *
                    crossF (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P) (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P)))
  by (setoid_replace (crossF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P) (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R) by (unf; ring); exact HO').
assert (FB := cos_fa SS U1 U2 og A B C P Q R HcB Hp ltac:(auto) ltac:(auto)).
assert (FC := cos_fa SS U1 U2 og B C A Q R P HcC HpC ltac:(auto) ltac:(auto)).
assert (FA' := cos_fa SS U1 U2 og C A B R P Q HcA HpA ltac:(auto) ltac:(auto)).
assert (SB := cos_sin SS U1 U2 og A B C P Q R HcB Hp).
assert (SC := cos_sin SS U1 U2 og B C A Q R P HcC HpC).
assert (SA := cos_sin SS U1 U2 og C A B R P Q HcA HpA).
assert (Hx : ~ crossP SS U1 U2 og A B C =F= 0)
  by (intro H; apply (posF_neq0 _ HO'); rewrite H; ring).
destruct (sines_ratios SS U1 U2 og A B C P Q R (crossP SS U1 U2 og P Q R) HAB HAC HBC HPQ HPR HQR) as [R1 R2];
  [revert SA; unf; intro; nsatz|revert SB; unf; intro; nsatz|revert SC; unf; intro; nsatz
  |exact Hx|].
split; [|split; [|split; [|split]]].
- apply (FAeqF_FA SS U1 U2 og); auto.
- apply (FAeqF_FA SS U1 U2 og); auto; revert FA'; unf; intro; nsatz.
- apply (FAeqF_FA SS U1 U2 og); auto; revert FC; unf; intro; nsatz.
- apply (equalRatios_ER SS U1 U2 og), R1.
- apply (equalRatios_ER SS U1 U2 og), R2.
Qed.

Lemma similar_triangles_reverse_properties : forall A B C P Q R,
  similarTrianglesReverse A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  equalLineAngles B A B C Q R Q P /\ equalLineAngles A B A C P R P Q /\
  equalLineAngles A C B C Q R P R /\ equalRatios B A B C Q P Q R /\
  equalRatios B C A C Q R P R.
Proof.
intros A B C P Q R [[HcB [HcC HcA]] HO] HAB HAC HBC HPQ HPR HQR; grid.
apply (conga__cosEq SS U1 U2 og) in HcB; apply (conga__cosEq SS U1 U2 og) in HcC;
apply (conga__cosEq SS U1 U2 og) in HcA.
assert (HO' := HO); apply (eqo_crossP SS U1 U2 og) in HO'.
assert (HpB : PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                    crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q)))
  by (setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og B) (cy SS U1 U2 og A - cy SS U1 U2 og B) (cx SS U1 U2 og C - cx SS U1 U2 og B) (cy SS U1 U2 og C - cy SS U1 U2 og B) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og Q) (cy SS U1 U2 og R - cy SS U1 U2 og Q) (cx SS U1 U2 og P - cx SS U1 U2 og Q) (cy SS U1 U2 og P - cy SS U1 U2 og Q))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q) by (unf; ring); exact HO').
assert (HpC : PosF (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                    crossF (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R)))
  by (setoid_replace (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                      crossF (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q) by (unf; ring); exact HO').
assert (HpA : PosF (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) *
                    crossF (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P) (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P)))
  by (setoid_replace (crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) *
                      crossF (cx SS U1 U2 og R - cx SS U1 U2 og P) (cy SS U1 U2 og R - cy SS U1 U2 og P) (cx SS U1 U2 og Q - cx SS U1 U2 og P) (cy SS U1 U2 og Q - cy SS U1 U2 og P))
        with (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q) by (unf; ring); exact HO').
assert (HcB' := cosEq_swap2 SS U1 U2 og _ _ _ _ _ _ HcB).
assert (HcC' := cosEq_swap1 SS U1 U2 og _ _ _ _ _ _ HcC).
assert (HcA' := cosEq_swap1 SS U1 U2 og _ _ _ _ _ _ HcA).
assert (FB := cos_fa SS U1 U2 og A B C R Q P HcB' HpB ltac:(auto) ltac:(auto)).
assert (FC := cos_fa SS U1 U2 og A C B Q R P HcC' HpC ltac:(auto) ltac:(auto)).
assert (FA' := cos_fa SS U1 U2 og B A C R P Q HcA' HpA ltac:(auto) ltac:(auto)).
assert (SB := cos_sin SS U1 U2 og A B C R Q P HcB' HpB).
assert (SC := cos_sin SS U1 U2 og A C B Q R P HcC' HpC).
assert (SA := cos_sin SS U1 U2 og B A C R P Q HcA' HpA).
assert (Hx : ~ crossP SS U1 U2 og A B C =F= 0)
  by (intro H; apply (posF_neq0 _ HO'); rewrite H; ring).
destruct (sines_ratios SS U1 U2 og A B C P Q R (- crossP SS U1 U2 og P Q R) HAB HAC HBC HPQ HPR HQR) as [R1 R2];
  [revert SA; unf; intro; nsatz|revert SB; unf; intro; nsatz|revert SC; unf; intro; nsatz
  |exact Hx|].
split; [|split; [|split; [|split]]].
- apply (FAeqF_FA SS U1 U2 og); auto.
- apply (FAeqF_FA SS U1 U2 og); auto.
- apply (FAeqF_FA SS U1 U2 og); auto; revert FC; unf; intro; nsatz.
- apply (equalRatios_ER SS U1 U2 og), R1.
- apply (equalRatios_ER SS U1 U2 og), R2.
Qed.

(** ** thales_theorem_1: Thales Theorem I *)

(** C = O + l (A - O) when C is on the line OA. *)
Lemma col_scale : forall SS U1 U2 og O A C, A <> O -> collinear O A C ->
  exists l, cx SS U1 U2 og C - cx SS U1 U2 og O =F= l * (cx SS U1 U2 og A - cx SS U1 U2 og O) /\ cy SS U1 U2 og C - cy SS U1 U2 og O =F= l * (cy SS U1 U2 og A - cy SS U1 U2 og O).
Proof.
intros SS U1 U2 og O A C HAO HCol.
apply (col_crossP SS U1 U2 og) in HCol.
assert (Ha := d2_neq SS U1 U2 og O A (not_eq_sym HAO)).
exists (dotF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O) / d2 SS U1 U2 og O A).
assert (Hl : dotF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O) / d2 SS U1 U2 og O A *
             d2 SS U1 U2 og O A =F= dotF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O))
  by (field; exact Ha).
set (l := dotF (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O) / d2 SS U1 U2 og O A) in *.
split; apply (cancel_eqF (d2 SS U1 U2 og O A)); try exact Ha; revert Hl HCol; unf; intros; nsatz.
Qed.

Lemma thales_theorem_1 : forall A B C D O,
  parallel A B C D -> collinear O A C -> collinear O B D -> ~ collinear O A B ->
  A <> C -> B <> D -> C <> D -> C <> O -> D <> O ->
  similarTrianglesDirect O A B O C D /\ equalRatios O A C A O B B D /\
  equalRatios O C A C O D B D.
Proof.
intros A B C D O HPar HC1 HC2 HNCol HAC HBD HCD HCO HDO; grid.
assert (HAO : A <> O) by (intro; subst; Col).
assert (HBO : B <> O) by (intro; subst; Col).
assert (HAB : A <> B) by (intro; subst; Col).
destruct (col_scale SS U1 U2 og O A C HAO HC1) as [l [Hlx Hly]].
destruct (col_scale SS U1 U2 og O B D HBO HC2) as [m [Hmx Hmy]].
apply (parallel_crossF' SS U1 U2 og) in HPar.
assert (Hx := ncol_crossF SS U1 U2 og O A B HNCol).
assert (Hlm : l =F= m).
  { apply subF__eq0, (cancelF _ _ Hx); revert HPar Hlx Hly Hmx Hmy; unf; intros; nsatz. }
assert (Hl0 : ~ l =F= 0).
  { intro H; apply (d2_neq SS U1 U2 og O C (not_eq_sym HCO)); revert H Hlx Hly; unf; intros; nsatz. }
assert (Hk : PosF (l * l)) by (apply posF_square, Hl0).
assert (S1 : d2 SS U1 U2 og A O * (l * l) =F= d2 SS U1 U2 og C O)
  by (revert Hlx Hly; unf; intros; nsatz).
assert (S2 : d2 SS U1 U2 og A B * (l * l) =F= d2 SS U1 U2 og C D)
  by (revert Hlx Hly Hmx Hmy Hlm; unf; intros; nsatz).
assert (S3 : d2 SS U1 U2 og B O * (l * l) =F= d2 SS U1 U2 og D O)
  by (revert Hmx Hmy Hlm; unf; intros; nsatz).
split; [split|split].
- apply (scale_similar SS U1 U2 og O A B O C D (l * l) Hk S1 S2 S3); auto.
- apply (eqo_crossP SS U1 U2 og).
  setoid_replace (crossP SS U1 U2 og O A B * crossP SS U1 U2 og O C D)
    with ((l * l) * (crossP SS U1 U2 og O A B * crossP SS U1 U2 og O A B))
    by (revert Hlx Hly Hmx Hmy Hlm; unf; intros; nsatz).
  apply posF_mul; [exact Hk|apply posF_square].
  intro H; apply Hx; revert H; unf; intro; nsatz.
- apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
  revert Hlx Hly Hmx Hmy Hlm; unf; intros; nsatz.
- apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
  revert Hlx Hly Hmx Hmy Hlm; unf; intros; nsatz.
Qed.

(** ** thales_theorem_3: Thales theorem III *)
Lemma thales_theorem_3 : forall A B C D M N,
  parallel A B C D -> collinear M A D -> collinear N B C ->
  equalRatios M A M D N B N C -> sameRelativePosition M A D N B C ->
  A <> B -> A <> D -> A <> M -> B <> C -> B <> N -> C <> D -> C <> N ->
  D <> M -> M <> N ->
  parallel M N A B.
Proof.
intros A B C D M N HPar HC1 HC2 HR HS HAB HAD HAM HBC HBN HCD HCN HDM HMN; grid.
destruct (col_scale SS U1 U2 og A D M (not_eq_sym HAD) ltac:(Col)) as [s0 [Hsx Hsy]].
destruct (col_scale SS U1 U2 og B C N (not_eq_sym HBC) ltac:(Col)) as [t [Htx Hty]].
apply (equalRatios_ER SS U1 U2 og) in HR; destruct HR as [_ [_ HR]].
apply (parallel_crossF' SS U1 U2 og) in HPar.
assert (HAD2 := d2_neq SS U1 U2 og A D HAD); assert (HBC2 := d2_neq SS U1 U2 og B C HBC).
assert (Hs0 : ~ s0 =F= 0).
  { intro H; apply (d2_neq SS U1 U2 og A M HAM); revert H Hsx Hsy; unf; intros; nsatz. }
assert (Hs1 : ~ 1 - s0 =F= 0).
  { intro H; apply (d2_neq SS U1 U2 og D M HDM); revert H Hsx Hsy; unf; intros; nsatz. }
assert (Hd0 : ~ dotP SS U1 U2 og A M D =F= 0).
  { intro H; apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Hs0 Hs1) HAD2).
    revert H Hsx Hsy; unfold dotP; unf; intros; nsatz. }
assert (Hpos := sameRelativePosition_dotP SS U1 U2 og M A D N B C
                  ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) HS Hd0).
assert (Huv : PosF (s0 * (1 - s0) * (t * (1 - t)))).
  { apply (posF_cancel _ (d2 SS U1 U2 og A D * d2 SS U1 U2 og B C));
      [|apply posF_mul; apply d2_pos; auto].
    setoid_replace (s0 * (1 - s0) * (t * (1 - t)) * (d2 SS U1 U2 og A D * d2 SS U1 U2 og B C))
      with (dotP SS U1 U2 og A M D * dotP SS U1 U2 og B N C)
      by (revert Hsx Hsy Htx Hty; unfold dotP; unf; intros; nsatz).
    exact Hpos. }
assert (HE : (s0 * (1 - t) + (1 - s0) * t) * (s0 * (1 - t) - (1 - s0) * t) =F= 0).
  { apply (cancelF (d2 SS U1 U2 og A D * d2 SS U1 U2 og B C));
      [apply neqO_mul_neqO; assumption|].
    revert HR Hsx Hsy Htx Hty; unf; intros; nsatz. }
assert (Hsum : ~ s0 * (1 - t) + (1 - s0) * t =F= 0).
  { intro H.
    assert (Hv : ~ (1 - s0) * t =F= 0).
      { intro H'; apply (posF_neq0 _ Huv).
        setoid_replace (s0 * (1 - s0) * (t * (1 - t))) with (s0 * (1 - t) * ((1 - s0) * t)) by ring.
        rewrite H'; ring. }
    apply (posF_asym _ (posF_square _ Hv)).
    setoid_replace (- ((1 - s0) * t * ((1 - s0) * t))) with (s0 * (1 - s0) * (t * (1 - t)))
      by (assert (H' : s0 * (1 - t) =F= - ((1 - s0) * t)) by (rewrite <- (subF__eq0 _ _); nsatz);
          setoid_replace (s0 * (1 - s0) * (t * (1 - t))) with (s0 * (1 - t) * ((1 - s0) * t)) by ring;
          rewrite H'; ring).
    exact Huv. }
apply (cancelF _ _ Hsum) in HE.
assert (Hst : s0 =F= t) by (apply subF__eq0; rewrite <- HE; ring).
apply (crossF_parallel SS U1 U2 og); [auto|auto|].
revert Hst HPar Hsx Hsy Htx Hty; unfold full_angles_coordinates.vx, full_angles_coordinates.vy; unf; intros; nsatz.
Qed.

(** ** same_chord_same_arc_1, same_chord_same_arc_2: Same chord same arc *)

Lemma sq_eq_pos : forall z w : F, z * z =F= w * w -> PosF (z * w) -> z =F= w.
Proof.
intros z w H Hp.
assert (H' : (z + w) * (z - w) =F= 0)
  by (setoid_replace ((z + w) * (z - w)) with (z * z - w * w) by ring; rewrite H; ring).
assert (Hs : ~ z + w =F= 0).
  { destruct (posF_mul_cases z w Hp) as [[H1 H2]|[H1 H2]].
    - apply posF_neq0, posF_add; assumption.
    - intro H0; apply (posF_neq0 _ (posF_add _ _ H1 H2)).
      setoid_replace (- z + - w) with (- (z + w)) by ring; rewrite H0; ring. }
apply subF__eq0, (cancelF _ _ Hs), H'.
Qed.

(** The inscribed angles ACB and PRQ on equal chords AB and PQ of the same
    circle: their cosines and sines have proportional squares. *)
Lemma equal_chords : forall SS U1 U2 og A B C P Q R O,
  d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O B -> d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O C ->
  d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O P -> d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O Q ->
  d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O R ->
  d2 SS U1 U2 og A B =F= d2 SS U1 U2 og P Q -> ~ d2 SS U1 U2 og O A =F= 0 ->
  crossP SS U1 U2 og C A B * crossP SS U1 U2 og C A B *
  (d2 SS U1 U2 og R P * d2 SS U1 U2 og R Q) =F=
  crossP SS U1 U2 og R P Q * crossP SS U1 U2 og R P Q *
  (d2 SS U1 U2 og C A * d2 SS U1 U2 og C B).
Proof.
intros SS U1 U2 og A B C P Q R O HB HC HP HQ HR HAB Hr.
assert (L1 := alg_law_of_sines (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O) (cx SS U1 U2 og B - cx SS U1 U2 og O) (cy SS U1 U2 og B - cy SS U1 U2 og O)
                               (cx SS U1 U2 og C - cx SS U1 U2 og O) (cy SS U1 U2 og C - cy SS U1 U2 og O) HB HC).
assert (HQ' : sqnF (cx SS U1 U2 og P - cx SS U1 U2 og O) (cy SS U1 U2 og P - cy SS U1 U2 og O) =F= sqnF (cx SS U1 U2 og Q - cx SS U1 U2 og O) (cy SS U1 U2 og Q - cy SS U1 U2 og O))
  by (unfold d2 in *; rewrite <- HP, <- HQ; reflexivity).
assert (HR' : sqnF (cx SS U1 U2 og P - cx SS U1 U2 og O) (cy SS U1 U2 og P - cy SS U1 U2 og O) =F= sqnF (cx SS U1 U2 og R - cx SS U1 U2 og O) (cy SS U1 U2 og R - cy SS U1 U2 og O))
  by (unfold d2 in *; rewrite <- HP, <- HR; reflexivity).
assert (L2 := alg_law_of_sines (cx SS U1 U2 og P - cx SS U1 U2 og O) (cy SS U1 U2 og P - cy SS U1 U2 og O) (cx SS U1 U2 og Q - cx SS U1 U2 og O) (cy SS U1 U2 og Q - cy SS U1 U2 og O)
                               (cx SS U1 U2 og R - cx SS U1 U2 og O) (cy SS U1 U2 og R - cy SS U1 U2 og O) HQ' HR').
apply subF__eq0, (cancelF ((1 + 1) * (1 + 1) * d2 SS U1 U2 og O A));
  [apply neqO_mul_neqO; [apply neq40|exact Hr]|].
revert L1 L2 HP HAB; unfold crossP; unf; intros; nsatz.
Qed.

Lemma same_chord_same_arc_1 : forall A B C P Q R,
  concyclic A B C P -> concyclic A B C Q -> concyclic A B C R ->
  congruent A B P Q -> ~ perpendicular A C B C ->
  sameOrientation C A B R P Q -> sameRelativePosition C A B R P Q ->
  ~ collinear A B C ->
  A <> P -> A <> Q -> A <> R -> B <> P -> B <> Q -> B <> R -> C <> P ->
  C <> Q -> C <> R -> P <> Q -> P <> R -> Q <> R ->
  equalLineAngles C A C B R P R Q.
Proof.
intros A B C P Q R HP HQ HR HC HNPerp HO HS HNCol HAP HAQ HAR HBP HBQ HBR HCP HCQ HCR
       HPQ HPR HQR.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (exists_circumcenter A B C HNCol) as [O HO'].
assert (HOA : A <> O).
  { intro; subst O; destruct HO' as [H _]; apply HAB, cong_reverse_identity with A; Cong. }
assert (HOB : B <> O).
  { intro; subst O; destruct HO' as [H _]; apply HAB, cong_identity with B; Cong. }
assert (HOC : C <> O).
  { intro; subst O; destruct HO' as [_ [H _]]; apply HBC, cong_identity with C; Cong. }
assert (HOP := recognize_center_of_circle_cyclic O A B C P HO' HP HNCol HAP HOA HBP HOB HCP HOC).
assert (HOQ := recognize_center_of_circle_cyclic O A B C Q HO' HQ HNCol HAQ HOA HBQ HOB HCQ HOC).
assert (HOR := recognize_center_of_circle_cyclic O A B C R HO' HR HNCol HAR HOA HBR HOB HCR HOC).
grid.
apply (circumcenter_d2 SS U1 U2 og) in HO'; destruct HO' as [HO1 HO2].
apply (cong_d2 SS U1 U2 og) in HOP; apply (cong_d2 SS U1 U2 og) in HOQ;
apply (cong_d2 SS U1 U2 og) in HOR; apply (cong_d2 SS U1 U2 og) in HC.
assert (Hrel := equal_chords SS U1 U2 og A B C P Q R O HO1 HO2 HOP HOQ HOR HC
                  (d2_neq SS U1 U2 og O A (not_eq_sym HOA))).
assert (HD1 : ~ dotP SS U1 U2 og A C B =F= 0).
  { intro H; apply HNPerp, (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
    revert H; unfold fdot, full_angles_coordinates.vx, full_angles_coordinates.vy, dotP; unf; intro; nsatz. }
assert (HDD := sameRelativePosition_dotP SS U1 U2 og C A B R P Q ltac:(auto) ltac:(auto)
                 ltac:(auto) ltac:(auto) HS HD1).
apply (eqo_crossP SS U1 U2 og) in HO.
apply (FAeqF_FA SS U1 U2 og); auto.
apply sq_eq_pos.
- assert (G1 := lagrangeF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C)).
  assert (G2 := lagrangeF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)).
  revert Hrel G1 G2; unfold crossP; unf; intros; nsatz.
- setoid_replace (dotF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                  crossF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) *
                  (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                   dotF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)))
    with (dotP SS U1 U2 og A C B * dotP SS U1 U2 og P R Q *
          (crossP SS U1 U2 og C A B * crossP SS U1 U2 og R P Q)) by (unfold dotP; unf; ring).
  apply posF_mul; assumption.
Qed.

Lemma same_chord_same_arc_2 : forall A B C P Q R,
  concyclic A B C P -> concyclic A B C Q -> concyclic A B C R ->
  congruent A B P Q -> ~ perpendicular A C B C ->
  sameOrientation C B A R P Q -> ~ sameRelativePosition C B A R P Q ->
  ~ collinear A B C ->
  A <> P -> A <> Q -> A <> R -> B <> P -> B <> Q -> B <> R -> C <> P ->
  C <> Q -> C <> R -> P <> Q -> P <> R -> Q <> R ->
  equalLineAngles C A C B R P R Q.
Proof.
intros A B C P Q R HP HQ HR HC HNPerp HO HS HNCol HAP HAQ HAR HBP HBQ HBR HCP HCQ HCR
       HPQ HPR HQR.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (exists_circumcenter A B C HNCol) as [O HO'].
assert (HOA : A <> O).
  { intro; subst O; destruct HO' as [H _]; apply HAB, cong_reverse_identity with A; Cong. }
assert (HOB : B <> O).
  { intro; subst O; destruct HO' as [H _]; apply HAB, cong_identity with B; Cong. }
assert (HOC : C <> O).
  { intro; subst O; destruct HO' as [_ [H _]]; apply HBC, cong_identity with C; Cong. }
assert (HOP := recognize_center_of_circle_cyclic O A B C P HO' HP HNCol HAP HOA HBP HOB HCP HOC).
assert (HOQ := recognize_center_of_circle_cyclic O A B C Q HO' HQ HNCol HAQ HOA HBQ HOB HCQ HOC).
assert (HOR := recognize_center_of_circle_cyclic O A B C R HO' HR HNCol HAR HOA HBR HOB HCR HOC).
grid.
apply (circumcenter_d2 SS U1 U2 og) in HO'; destruct HO' as [HO1 HO2].
apply (cong_d2 SS U1 U2 og) in HOP; apply (cong_d2 SS U1 U2 og) in HOQ;
apply (cong_d2 SS U1 U2 og) in HOR; apply (cong_d2 SS U1 U2 og) in HC.
assert (Hrel := equal_chords SS U1 U2 og A B C P Q R O HO1 HO2 HOP HOQ HOR HC
                  (d2_neq SS U1 U2 og O A (not_eq_sym HOA))).
assert (HD1 : ~ dotP SS U1 U2 og A C B =F= 0).
  { intro H; apply HNPerp, (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
    revert H; unfold fdot, full_angles_coordinates.vx, full_angles_coordinates.vy, dotP; unf; intro; nsatz. }
assert (G1 := lagrangeF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C)).
assert (G2 := lagrangeF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)).
assert (Hcos : dotP SS U1 U2 og A C B * dotP SS U1 U2 og A C B *
               (d2 SS U1 U2 og R P * d2 SS U1 U2 og R Q) =F=
               dotP SS U1 U2 og P R Q * dotP SS U1 U2 og P R Q *
               (d2 SS U1 U2 og C A * d2 SS U1 U2 og C B))
  by (revert Hrel G1 G2; unfold crossP, dotP; unf; intros; nsatz).
assert (HD2 : ~ dotP SS U1 U2 og P R Q =F= 0).
  { intro H; apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ HD1 HD1)
      (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og R P ltac:(auto)) (d2_neq SS U1 U2 og R Q ltac:(auto)))).
    rewrite Hcos, H; ring. }
assert (HDD : PosF (- (dotP SS U1 U2 og A C B * dotP SS U1 U2 og P R Q))).
  { destruct (posF_trichotomy (dotP SS U1 U2 og A C B * dotP SS U1 U2 og P R Q)) as [H|[H|H]];
      [exfalso; apply (neqO_mul_neqO _ _ HD1 HD2), H|exfalso|exact H].
    apply HS, (dotP_sameRelativePosition SS U1 U2 og); auto.
    setoid_replace (dotP SS U1 U2 og B C A * dotP SS U1 U2 og P R Q)
      with (dotP SS U1 U2 og A C B * dotP SS U1 U2 og P R Q) by (unfold dotP; unf; ring).
    exact H. }
apply (eqo_crossP SS U1 U2 og) in HO.
apply (FAeqF_FA SS U1 U2 og); auto.
apply sq_eq_pos.
- revert Hrel G1 G2; unfold crossP; unf; intros; nsatz.
- setoid_replace (dotF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                  crossF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R) *
                  (crossF (cx SS U1 U2 og A - cx SS U1 U2 og C) (cy SS U1 U2 og A - cy SS U1 U2 og C) (cx SS U1 U2 og B - cx SS U1 U2 og C) (cy SS U1 U2 og B - cy SS U1 U2 og C) *
                   dotF (cx SS U1 U2 og P - cx SS U1 U2 og R) (cy SS U1 U2 og P - cy SS U1 U2 og R) (cx SS U1 U2 og Q - cx SS U1 U2 og R) (cy SS U1 U2 og Q - cy SS U1 U2 og R)))
    with (- (dotP SS U1 U2 og A C B * dotP SS U1 U2 og P R Q) *
          (crossP SS U1 U2 og C B A * crossP SS U1 U2 og R P Q)) by (unfold dotP; unf; ring).
  apply posF_mul; assumption.
Qed.

End similar_triangles_theorems.
