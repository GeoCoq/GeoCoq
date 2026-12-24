(** * Theorems about full angles

    The theorems whose statement uses [equalLineAngles] (and no ratio nor
    orientation) are proved in coordinates, with the characterization
    [equalLineAngles_FA] of [full_angles.v] and the algebraic
    lemmas of [full_angles_coordinates.v]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section full_angles_theorems.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing4 : ringF.

(** ** Translation of the predicates in coordinates *)

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cx := (cx SS U1 U2 og).
Local Notation cy := (cy SS U1 U2 og).

(** The square of the distance between A and B. *)
Definition d2 A B := sqnF (cx B - cx A) (cy B - cy A).

Lemma d2_neq : forall A B, A <> B -> ~ d2 A B =F= 0.
Proof. intros A B HAB; apply (neq_sqn SS U1 U2 og A B), HAB. Qed.

Lemma cong_d2 : forall A B C D, congruent A B C D <-> d2 A B =F= d2 C D.
Proof.
intros A B C D; rewrite (characterization_of_congruence_F SS U1 U2 og A B C D).
unfold d2, sqnF, full_angles_coordinates.cx, full_angles_coordinates.cy.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HAc].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HBc].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[Cx Cy] HCc].
destruct (coordinates_of_point_F SS U1 U2 og D) as [[Dx Dy] HDc].
simpl; split; intro; nsatz.
Qed.

Lemma concyclic_center : forall A B C D, concyclic A B C D ->
  exists O, d2 O A =F= d2 O B /\ d2 O A =F= d2 O C /\ d2 O A =F= d2 O D.
Proof.
intros A B C D HCyc.
destruct (concyclic_aux A B C D HCyc) as [O [P [[HA [HB [HC _]]] HD]]].
unfold onCircle in *; rewrite cong_d2 in HA, HB, HC, HD.
exists O; split; [|split]; [rewrite HA, HB|rewrite HA, HC|rewrite HA, HD]; reflexivity.
Qed.

Lemma center_concyclic : forall O A B C D,
  d2 O A =F= d2 O B -> d2 O A =F= d2 O C -> d2 O A =F= d2 O D ->
  concyclic A B C D.
Proof.
intros O A B C D HB HC HD.
split; [apply all_coplanar|exists O, A].
unfold onCircle; rewrite 4 cong_d2.
split; [reflexivity|split; [symmetry; assumption|split; symmetry; assumption]].
Qed.

Lemma circumcenter_d2 : forall O A B C,
  circumcenter O A B C <-> d2 O A =F= d2 O B /\ d2 O A =F= d2 O C.
Proof.
intros O A B C; split.
- intros [HC1 [HC2 _]]; rewrite cong_d2 in HC1, HC2; revert HC1 HC2.
  unfold d2, sqnF; intros; split; nsatz.
- intros [HB HC]; split; [|split; [|apply all_coplanar]]; rewrite cong_d2;
  revert HB HC; unfold d2, sqnF; intros; nsatz.
Qed.

Lemma ncol_crossF : forall A B C, ~ collinear A B C ->
  ~ crossF (cx B - cx A) (cy B - cy A) (cx C - cx A) (cy C - cy A) =F= 0.
Proof.
intros A B C HNCol HC; apply HNCol, (collinear_fcross SS U1 U2 og); exact HC.
Qed.

Lemma FA_FAeqF : forall A B C D E F G H,
  equalLineAngles A B C D E F G H ->
  FAeqF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C)
        (cx F - cx E) (cy F - cy E) (cx H - cx G) (cy H - cy G).
Proof.
intros A B C D E F G H HE.
apply (equalLineAngles_FA SS U1 U2 og) in HE; destruct HE as [_ [_ [_ [_ HE]]]].
exact HE.
Qed.

Lemma FAeqF_FA : forall A B C D E F G H,
  A <> B -> C <> D -> E <> F -> G <> H ->
  FAeqF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C)
        (cx F - cx E) (cy F - cy E) (cx H - cx G) (cy H - cy G) ->
  equalLineAngles A B C D E F G H.
Proof.
intros A B C D E F G H HAB HCD HEF HGH HE.
apply (equalLineAngles_FA SS U1 U2 og).
split; [assumption|split; [assumption|split; [assumption|split; [assumption|]]]].
exact HE.
Qed.

Lemma perpendicular_dotF : forall A B C D, perpendicular A B C D ->
  dotF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0.
Proof.
intros A B C D HP; apply (perpendicular_fdot SS U1 U2 og) in HP.
destruct HP as [_ [_ HP]]; exact HP.
Qed.

Lemma parallel_crossF' : forall A B C D, parallel A B C D ->
  crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0.
Proof.
intros A B C D HP; apply (parallel_fcross SS U1 U2 og) in HP.
destruct HP as [_ [_ HP]]; exact HP.
Qed.

Lemma nparallel_crossF : forall A B C D, A <> B -> C <> D -> ~ parallel A B C D ->
  ~ crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0.
Proof.
intros A B C D HAB HCD HNP HC; apply HNP, (parallel_fcross SS U1 U2 og).
split; [assumption|split; [assumption|exact HC]].
Qed.

Lemma nperpendicular_dotF : forall A B C D, A <> B -> C <> D -> ~ perpendicular A B C D ->
  ~ dotF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0.
Proof.
intros A B C D HAB HCD HNP HC; apply HNP, (perpendicular_fdot SS U1 U2 og).
split; [assumption|split; [assumption|exact HC]].
Qed.

End Grid.

Ltac grid := destruct exists_grid_spec as [SS [U1 [U2 og]]].

Ltac unf := unfold d2, FAeqF, dotF, crossF, sqnF in *.

Lemma neq_mul4 : forall a b c d : F,
  ~ a =F= 0 -> ~ b =F= 0 -> ~ c =F= 0 -> ~ d =F= 0 -> ~ a * b * c * d =F= 0.
Proof. intros; repeat apply neqO_mul_neqO; assumption. Qed.

(** ** arc_determines_internal_angles: Arc determines internal angles *)
Lemma arc_determines_internal_angles : forall A B P Q,
  concyclic A B P Q -> ~ collinear A B P -> A <> Q -> B <> Q -> P <> Q ->
  equalLineAngles P A P B Q A Q B /\ equalLineAngles A Q A P B Q B P /\
  equalLineAngles A B B Q A P P Q /\ equalLineAngles A B A P Q B Q P.
Proof.
intros A B P Q HCyc HNCol HAQ HBQ HPQ; grid.
assert_diffs.
destruct (concyclic_center SS U1 U2 og A B P Q HCyc) as [O [HO1 [HO2 HO3]]].
unfold d2 in *.
destruct (alg_r03 (cx SS U1 U2 og A - cx SS U1 U2 og O) (cy SS U1 U2 og A - cy SS U1 U2 og O)
                  (cx SS U1 U2 og B - cx SS U1 U2 og O) (cy SS U1 U2 og B - cy SS U1 U2 og O)
                  (cx SS U1 U2 og P - cx SS U1 U2 og O) (cy SS U1 U2 og P - cy SS U1 U2 og O)
                  (cx SS U1 U2 og Q - cx SS U1 U2 og O) (cy SS U1 U2 og Q - cy SS U1 U2 og O)
                  HO1 HO2 HO3) as [F1 [F2 [F3 F4]]].
split; [|split; [|split]]; apply (FAeqF_FA SS U1 U2 og); auto; revert F1 F2 F3 F4;
  unf; intros; nsatz.
Qed.

(** ** congruent_angles_are_in_a_cyclic: Congruent angles are in a cyclic *)
Lemma congruent_angles_are_in_a_cyclic : forall P A B Q,
  equalLineAngles P A P B Q A Q B -> notAllCollinear P Q A B ->
  ~ collinear A B P -> A <> Q -> B <> Q -> P <> Q ->
  concyclic A B P Q.
Proof.
intros P A B Q HE _ HNCol HAQ HBQ HPQ; grid.
destruct (exists_circumcenter A B P HNCol) as [O HO].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2].
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HNC : ~ crossF (cx SS U1 U2 og A - cx SS U1 U2 og P)
                       (cy SS U1 U2 og A - cy SS U1 U2 og P)
                       (cx SS U1 U2 og B - cx SS U1 U2 og P)
                       (cy SS U1 U2 og B - cy SS U1 U2 og P) =F= 0)
  by (apply ncol_crossF; Col).
assert (HQ : d2 SS U1 U2 og O A =F= d2 SS U1 U2 og O Q).
  {
  assert (H := alg_r04 (cx SS U1 U2 og O) (cy SS U1 U2 og O)
                       (cx SS U1 U2 og A) (cy SS U1 U2 og A)
                       (cx SS U1 U2 og B) (cy SS U1 U2 og B)
                       (cx SS U1 U2 og P) (cy SS U1 U2 og P)
                       (cx SS U1 U2 og Q) (cy SS U1 U2 og Q) HO1 HO2 HE).
  symmetry; apply subF__eq0, (cancelF _ _ HNC), H.
  }
apply (center_concyclic SS U1 U2 og O); assumption.
Qed.

(** ** circumcenter_characterization_2: Characterization of circumcenter II *)
Lemma circumcenter_characterization_2 : forall O A B C X Y,
  circumcenter O A B C -> ~ collinear A B C -> A <> O -> B <> O -> C <> O ->
  perpendicular X Y C A ->
  equalLineAngles A B B C A O X Y.
Proof.
intros O A B C X Y HO HNCol HAO HBO HCO HP; grid.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (perp_distinct X Y C A HP) as [HXY _].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2].
assert (HPd := perpendicular_dotF SS U1 U2 og X Y C A HP).
assert (H := alg_r88 (cx SS U1 U2 og O) (cy SS U1 U2 og O) (cx SS U1 U2 og A) (cy SS U1 U2 og A) (cx SS U1 U2 og B) (cy SS U1 U2 og B)
                     (cx SS U1 U2 og C) (cy SS U1 U2 og C) (cx SS U1 U2 og Y - cx SS U1 U2 og X) (cy SS U1 U2 og Y - cy SS U1 U2 og X) HO1 HO2 HPd).
apply (FAeqF_FA SS U1 U2 og); auto.
apply subF__eq0, (cancelF _ _ (d2_neq SS U1 U2 og C A (not_eq_sym HAC))), H.
Qed.

(** ** circumcenter_characterization_1: Characterization of circumcenter I *)
Lemma circumcenter_characterization_1 : forall O A B C X Y,
  congruent O A O C -> perpendicular X Y C A -> equalLineAngles A B B C A O X Y ->
  ~ collinear A B C -> A <> O -> C <> O ->
  circumcenter O A B C.
Proof.
intros O A B C X Y HC HP HE HNCol HAO HCO; grid.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (perp_distinct X Y C A HP) as [HXY _].
apply (cong_d2 SS U1 U2 og) in HC.
assert (HPd := perpendicular_dotF SS U1 U2 og X Y C A HP).
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (H1 : sqnF (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) =F= sqnF (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og O - cx SS U1 U2 og A))
                                         (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og O - cy SS U1 U2 og A)))
  by (revert HC; unf; intro; nsatz).
assert (H2 : dotF (cx SS U1 U2 og Y - cx SS U1 U2 og X) (cy SS U1 U2 og Y - cy SS U1 U2 og X) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= 0)
  by (revert HPd; unf; intro; nsatz).
assert (H3 : FAeqF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og B - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og B - cy SS U1 U2 og A))
                   (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) (cx SS U1 U2 og Y - cx SS U1 U2 og X) (cy SS U1 U2 og Y - cy SS U1 U2 og X))
  by (revert HE; unf; intro; nsatz).
assert (H := alg_r87 _ _ _ _ _ _ _ _ H1 H2 H3).
assert (Hc : ~ crossF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og Y - cx SS U1 U2 og X) (cy SS U1 U2 og Y - cy SS U1 U2 og X) =F= 0).
  {
  intro Hc; apply (dot_cross_nonzero _ _ _ _ (d2_neq SS U1 U2 og A C HAC)
                                     (d2_neq SS U1 U2 og X Y HXY)).
  assert (Hd : dotF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) (cx SS U1 U2 og Y - cx SS U1 U2 og X) (cy SS U1 U2 og Y - cy SS U1 U2 og X) =F= 0)
    by (revert H2; unf; intro; nsatz).
  rewrite Hd, Hc; ring.
  }
assert (HB : sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A - (cx SS U1 U2 og O - cx SS U1 U2 og A)) (cy SS U1 U2 og B - cy SS U1 U2 og A - (cy SS U1 U2 og O - cy SS U1 U2 og A))
             - sqnF (cx SS U1 U2 og O - cx SS U1 U2 og A) (cy SS U1 U2 og O - cy SS U1 U2 og A) =F= 0).
  {
  apply (cancelF _ _ (neqO_mul_neqO _ _ (ncol_crossF SS U1 U2 og A B C HNCol) Hc)), H.
  }
apply (circumcenter_d2 SS U1 U2 og); split; revert HC HB; unf; intros; nsatz.
Qed.

(** ** angles_of_iso_trapezoid: Equal angles in an isosceles trapezoid *)
Lemma angles_of_iso_trapezoid : forall A B C D,
  congruent A B C D -> parallel A D B C -> ~ parallel A B C D ->
  A <> B -> A <> C -> A <> D -> B <> C -> B <> D -> C <> D ->
  equalLineAngles C A C B B C B D.
Proof.
intros A B C D HC HPar HNPar HAB HAC HAD HBC HBD HCD; grid.
apply (cong_d2 SS U1 U2 og) in HC.
assert (HPc := parallel_crossF' SS U1 U2 og A D B C HPar).
assert (HNc := nparallel_crossF SS U1 U2 og A B C D HAB HCD HNPar).
assert (H1 : sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) =F= sqnF (cx SS U1 U2 og D - cx SS U1 U2 og A - (cx SS U1 U2 og C - cx SS U1 U2 og A))
                                         (cy SS U1 U2 og D - cy SS U1 U2 og A - (cy SS U1 U2 og C - cy SS U1 U2 og A)))
  by (revert HC; unf; intro; nsatz).
assert (H2 : crossF (cx SS U1 U2 og D - cx SS U1 U2 og A) (cy SS U1 U2 og D - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og B - cx SS U1 U2 og A))
                                  (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og B - cy SS U1 U2 og A)) =F= 0)
  by (revert HPc; unf; intro; nsatz).
assert (H := alg_r91 _ _ _ _ _ _ H1 H2).
assert (Hn : ~ crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og D - cx SS U1 U2 og A - (cx SS U1 U2 og C - cx SS U1 U2 og A))
                                    (cy SS U1 U2 og D - cy SS U1 U2 og A - (cy SS U1 U2 og C - cy SS U1 U2 og A)) =F= 0)
  by (intro Hc; apply HNc; revert Hc; unf; intro; nsatz).
apply (cancelF _ _ Hn) in H.
apply (FAeqF_FA SS U1 U2 og); auto.
revert H; unf; intro; nsatz.
Qed.

(** ** intersection_bisectors: Intersection of angle bisector and perpendicular bisector *)
Lemma intersection_bisectors : forall C A D B,
  equalLineAngles C A C D C D C B -> congruent D A D B ->
  notAllCollinear A B C D -> ~ perpendicular A B C D -> ~ collinear A B C ->
  A <> D -> B <> D -> C <> D ->
  concyclic A B C D.
Proof.
intros C A D B HE HC _ HNPerp HNCol HAD HBD HCD; grid.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (exists_circumcenter A B C HNCol) as [O HO].
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2].
apply (cong_d2 SS U1 U2 og) in HC.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (HNd := nperpendicular_dotF SS U1 U2 og A B C D HAB HCD HNPerp).
assert (H2 : sqnF (cx SS U1 U2 og A - cx SS U1 U2 og C - (cx SS U1 U2 og D - cx SS U1 U2 og C)) (cy SS U1 U2 og A - cy SS U1 U2 og C - (cy SS U1 U2 og D - cy SS U1 U2 og C)) =F=
             sqnF (cx SS U1 U2 og B - cx SS U1 U2 og C - (cx SS U1 U2 og D - cx SS U1 U2 og C)) (cy SS U1 U2 og B - cy SS U1 U2 og C - (cy SS U1 U2 og D - cy SS U1 U2 og C)))
  by (revert HC; unf; intro; nsatz).
assert (H3 : sqnF (cx SS U1 U2 og O - cx SS U1 U2 og C) (cy SS U1 U2 og O - cy SS U1 U2 og C) =F=
             sqnF (cx SS U1 U2 og A - cx SS U1 U2 og C - (cx SS U1 U2 og O - cx SS U1 U2 og C)) (cy SS U1 U2 og A - cy SS U1 U2 og C - (cy SS U1 U2 og O - cy SS U1 U2 og C)))
  by (revert HO1 HO2; unf; intros; nsatz).
assert (H4 : sqnF (cx SS U1 U2 og O - cx SS U1 U2 og C) (cy SS U1 U2 og O - cy SS U1 U2 og C) =F=
             sqnF (cx SS U1 U2 og B - cx SS U1 U2 og C - (cx SS U1 U2 og O - cx SS U1 U2 og C)) (cy SS U1 U2 og B - cy SS U1 U2 og C - (cy SS U1 U2 og O - cy SS U1 U2 og C)))
  by (revert HO1 HO2; unf; intros; nsatz).
assert (H := alg_r74 _ _ _ _ _ _ _ _ HE H2 H3 H4).
assert (Hn1 : ~ collinear C A B) by Col.
apply (ncol_crossF SS U1 U2 og) in Hn1.
assert (Hn2 : ~ dotF (cx SS U1 U2 og B - cx SS U1 U2 og C - (cx SS U1 U2 og A - cx SS U1 U2 og C)) (cy SS U1 U2 og B - cy SS U1 U2 og C - (cy SS U1 U2 og A - cy SS U1 U2 og C))
                     (cx SS U1 U2 og D - cx SS U1 U2 og C) (cy SS U1 U2 og D - cy SS U1 U2 og C) =F= 0)
  by (intro Hd; apply HNd; revert Hd; unf; intro; nsatz).
apply (cancelF _ _ (neqO_mul_neqO _ _ Hn1 Hn2)) in H.
apply (center_concyclic SS U1 U2 og O); [| |revert H HO1 HO2; unf; intros; nsatz];
  revert HO1 HO2; unf; intros; nsatz.
Qed.

(** ** incenter_theorem: Incenter theorem *)
Lemma incenter_theorem : forall A B X C,
  equalLineAngles A B A X A X A C -> equalLineAngles B A B X B X B C ->
  ~ collinear A B C -> A <> X -> B <> X -> C <> X ->
  equalLineAngles C B C X C X C A.
Proof.
intros A B X C HE1 HE2 HNCol HAX HBX HCX; grid.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
apply (FA_FAeqF SS U1 U2 og) in HE1.
apply (FA_FAeqF SS U1 U2 og) in HE2.
assert (H1 : FAeqF (cx SS U1 U2 og B - cx SS U1 U2 og X - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (cy SS U1 U2 og B - cy SS U1 U2 og X - (cy SS U1 U2 og A - cy SS U1 U2 og X))
                   (0 - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (0 - (cy SS U1 U2 og A - cy SS U1 U2 og X))
                   (0 - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (0 - (cy SS U1 U2 og A - cy SS U1 U2 og X))
                   (cx SS U1 U2 og C - cx SS U1 U2 og X - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (cy SS U1 U2 og C - cy SS U1 U2 og X - (cy SS U1 U2 og A - cy SS U1 U2 og X)))
  by (revert HE1; unf; intro; nsatz).
assert (H2 : FAeqF (cx SS U1 U2 og A - cx SS U1 U2 og X - (cx SS U1 U2 og B - cx SS U1 U2 og X)) (cy SS U1 U2 og A - cy SS U1 U2 og X - (cy SS U1 U2 og B - cy SS U1 U2 og X))
                   (0 - (cx SS U1 U2 og B - cx SS U1 U2 og X)) (0 - (cy SS U1 U2 og B - cy SS U1 U2 og X))
                   (0 - (cx SS U1 U2 og B - cx SS U1 U2 og X)) (0 - (cy SS U1 U2 og B - cy SS U1 U2 og X))
                   (cx SS U1 U2 og C - cx SS U1 U2 og X - (cx SS U1 U2 og B - cx SS U1 U2 og X)) (cy SS U1 U2 og C - cy SS U1 U2 og X - (cy SS U1 U2 og B - cy SS U1 U2 og X)))
  by (revert HE2; unf; intro; nsatz).
assert (H := alg_r46 _ _ _ _ _ _ H1 H2).
assert (Hn : ~ crossF (cx SS U1 U2 og B - cx SS U1 U2 og X - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (cy SS U1 U2 og B - cy SS U1 U2 og X - (cy SS U1 U2 og A - cy SS U1 U2 og X))
                      (cx SS U1 U2 og C - cx SS U1 U2 og X - (cx SS U1 U2 og A - cx SS U1 U2 og X)) (cy SS U1 U2 og C - cy SS U1 U2 og X - (cy SS U1 U2 og A - cy SS U1 U2 og X)) =F= 0).
  {
  intro Hc; apply (ncol_crossF SS U1 U2 og A B C HNCol); revert Hc; unf; intro; nsatz.
  }
apply (cancelF _ _ (neq_mul4 _ _ _ _ Hn (d2_neq SS U1 U2 og X A (not_eq_sym HAX))
                     (d2_neq SS U1 U2 og X B (not_eq_sym HBX))
                     (d2_neq SS U1 U2 og X C (not_eq_sym HCX)))) in H.
apply (FAeqF_FA SS U1 U2 og); auto.
revert H; unf; intro; nsatz.
Qed.

(** ** same_chord_same_arc_3: Same chord same arc III *)
Lemma same_chord_same_arc_3 : forall A B P Q,
  concyclic A B P Q -> congruent A B P Q -> ~ parallel A P B Q ->
  ~ collinear A B P -> A <> Q -> B <> Q -> P <> Q ->
  equalLineAngles P A P B P B Q B.
Proof.
intros A B P Q HCyc HC HNPar HNCol HAQ HBQ HPQ; grid.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAP : A <> P) by (intro; subst; Col).
assert (HBP : B <> P) by (intro; subst; Col).
destruct (concyclic_center SS U1 U2 og A B P Q HCyc) as [O [HO1 [HO2 HO3]]].
apply (cong_d2 SS U1 U2 og) in HC.
assert (HNc := nparallel_crossF SS U1 U2 og A P B Q HAP HBQ HNPar).
assert (HOA : ~ d2 SS U1 U2 og O A =F= 0).
  {
  destruct (eq_dec_points O A) as [|HOA]; [subst O|apply d2_neq, HOA].
  intro HAA; apply (d2_neq SS U1 U2 og A B HAB).
  rewrite <- HO1; exact HAA.
  }
unfold d2 in HO1, HO2, HO3, HOA.
assert (H4 : sqnF (cx SS U1 U2 og B - cx SS U1 U2 og O - (cx SS U1 U2 og A - cx SS U1 U2 og O)) (cy SS U1 U2 og B - cy SS U1 U2 og O - (cy SS U1 U2 og A - cy SS U1 U2 og O)) =F=
             sqnF (cx SS U1 U2 og Q - cx SS U1 U2 og O - (cx SS U1 U2 og P - cx SS U1 U2 og O)) (cy SS U1 U2 og Q - cy SS U1 U2 og O - (cy SS U1 U2 og P - cy SS U1 U2 og O)))
  by (revert HC; unf; intro; nsatz).
assert (H := alg_r80 _ _ _ _ _ _ _ _ HO1 HO2 HO3 H4).
assert (Hn : ~ crossF (cx SS U1 U2 og P - cx SS U1 U2 og O - (cx SS U1 U2 og A - cx SS U1 U2 og O)) (cy SS U1 U2 og P - cy SS U1 U2 og O - (cy SS U1 U2 og A - cy SS U1 U2 og O))
                      (cx SS U1 U2 og Q - cx SS U1 U2 og O - (cx SS U1 U2 og B - cx SS U1 U2 og O)) (cy SS U1 U2 og Q - cy SS U1 U2 og O - (cy SS U1 U2 og B - cy SS U1 U2 og O)) =F= 0)
  by (intro Hc; apply HNc; revert Hc; unf; intro; nsatz).
apply (cancelF _ _ (neqO_mul_neqO _ _ Hn HOA)) in H.
apply (FAeqF_FA SS U1 U2 og); auto.
revert H; unf; intro; nsatz.
Qed.

End full_angles_theorems.
