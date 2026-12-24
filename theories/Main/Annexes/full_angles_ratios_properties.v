(** * Properties of lines, circles, centers, orientation and relative positions

    The properties of full angles are proved in [full_angles.v]
    and the properties of ratios in [ratios.v].  Here are the
    properties of lines, circles, centers, orientation and relative
    positions, the incenter lemma and [ncoll_of_eqangle]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.circles.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section full_angles_ratios_properties.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRingT : ringF.

Ltac grid := destruct exists_grid_spec as [SS [U1 [U2 og]]].

Ltac alg := assert (NU := neq20); assert (NU4 := neq40); assert (NU8 := neq80);
  unfold TwoF in *; unfold FAeqF, dotF, crossF, sqnF in *; nsatz.

(** ** Lines *)

Lemma collinear_parallel : forall A B P Q,
  A <> B -> P <> Q -> collinear A B P -> collinear A B Q -> parallel A B P Q.
Proof.
intros A B P Q HAB HPQ HP HQ.
apply (par_col2_par A B A B P Q); [exact HPQ|apply par_reflexivity, HAB|exact HP|exact HQ].
Qed.

Lemma perpendicular_perpendicular_parallel : forall A B C D E F,
  perpendicular A B C D -> perpendicular C D E F -> parallel A B E F.
Proof.
intros A B C D E F H1 H2; apply (l12_9_2D A B E F C D); [exact H1|apply perp_sym, H2].
Qed.

Lemma parallel_perpendicular : forall A B C D E F,
  parallel A B C D -> perpendicular C D E F -> perpendicular A B E F.
Proof.
intros A B C D E F H1 H2.
apply (cop_par_perp__perp C D A B E F); [apply par_symmetry, H1|exact H2|apply all_coplanar].
Qed.

Lemma ncoll_diff : forall A B C, ~ collinear A B C -> A <> B /\ A <> C /\ B <> C.
Proof. intros A B C H; repeat split; intro; subst; apply H; Col. Qed.

(** ** Circles and centers *)

Ltac concyclic_perm :=
  let O := fresh "O" in let P := fresh "P" in
  intros ? ? ? ? [_ [O [P [? [? [? ?]]]]]];
  split; [apply all_coplanar|exists O, P; repeat split; assumption].

Lemma circumcenter_concyclic : forall O A B C D,
  circumcenter O A B C -> congruent O D O A -> concyclic A B C D.
Proof.
intros O A B C D HO HD.
destruct (circumcenter_cong O A B C HO) as [H1 [H2 H3]].
split; [apply all_coplanar|exists O, A]; unfold onCircle.
split; [Cong|split; [|split; [|exact HD]]].
- apply cong_transitivity with A O; Cong.
- apply cong_transitivity with A O; Cong.
Qed.

Lemma concyclic_trivial : forall A B C, ~ collinear A B C -> concyclic A B C A.
Proof.
intros A B C HNCol; destruct (exists_circumcenter A B C HNCol) as [O HO].
apply (circumcenter_concyclic O); [exact HO|Cong].
Qed.

Lemma concyclic_trans' : forall A B C D E,
  ~ collinear A B C -> A <> D -> B <> D ->
  concyclic A B C D -> concyclic A B C E -> concyclic A B D E.
Proof. intros A B C D E HNCol _ _; apply concyclic_trans, HNCol. Qed.

Lemma circumcenter_radius : forall O A B C D,
  ~ collinear A B C -> circumcenter O A B C -> concyclic A B C D -> congruent O A O D.
Proof.
intros O A B C D HNCol HO [_ [O' [P [HA [HB [HC HD]]]]]].
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
assert (HO' : circumcenter O' A B C).
  {
  split; [|split; [|apply all_coplanar]].
  - assert (H := onc2__cong O' P A B HA HB); Cong.
  - assert (H := onc2__cong O' P B C HB HC); Cong.
  }
assert (HE := is_circumcenter_uniqueness A B C O O' HAB HBC HAC HO HO'); subst O'.
apply (onc2__cong O P A D HA HD).
Qed.

Lemma concentric_common_point : forall O A B C D E,
  circumcenter O A B C -> circumcenter O A D E -> concyclic A B C D.
Proof.
intros O A B C D E HO1 HO2.
destruct (circumcenter_cong O A D E HO2) as [H _].
apply (circumcenter_concyclic O); [exact HO1|Cong].
Qed.

Lemma ncoll_of_circle : forall O A B C,
  A <> B -> A <> C -> B <> C -> congruent O A O B -> congruent O B O C ->
  ~ collinear A B C.
Proof.
intros O A B C HAB HAC HBC H1 H2.
apply (onc3__ncol O A); [assumption|assumption|assumption| | |]; unfold onCircle; [Cong| |].
- apply cong_symmetry; exact H1.
- apply cong_transitivity with O B; [apply cong_symmetry, H2|apply cong_symmetry, H1].
Qed.

Lemma circumcenter_characterization_2_lengths : forall O A B C X Y,
  congruent O A O B -> congruent O A O C ->
  A <> B -> B <> C -> A <> C -> O <> A ->
  perpendicular X Y C A -> equalLineAngles A B B C A O X Y.
Proof.
intros O A B C X Y H1 H2 HAB HBC HAC HOA HP.
assert (HNCol : ~ collinear A B C).
  {
  apply (ncoll_of_circle O); try assumption.
  apply cong_transitivity with O A; [apply cong_symmetry, H1|exact H2].
  }
assert (HBO : B <> O).
  { intro; subst B; apply HOA; apply (cong_identity O A O), H1. }
assert (HCO : C <> O).
  { intro; subst C; apply HOA; apply (cong_identity O A O), H2. }
apply (circumcenter_characterization_2 O A B C X Y); [|exact HNCol|auto|exact HBO|exact HCO|exact HP].
split; [Cong|split; [|apply all_coplanar]].
apply cong_transitivity with O A; [Cong|]; apply cong_transitivity with O C; Cong.
Qed.

(** ** Ratios *)

Lemma equalRatios_inv' : forall A B C D E F G H,
  equalRatios A B C D E F G H -> A <> B -> equalRatios C D A B G H E F.
Proof.
intros A B C D E F G H HR HAB.
apply (equalRatios_inv A B C D E F G H HR HAB).
intro; subst F.
grid; apply (equalRatios_ER SS U1 U2 og) in HR; destruct HR as [HCD [HGH HR]].
apply (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og A B HAB) (d2_neq SS U1 U2 og G H HGH)).
unfold ER in HR; rewrite HR.
setoid_replace (d2 SS U1 U2 og E E) with 0
  by (unfold d2, sqnF; setoid_replace (cx SS U1 U2 og E - cx SS U1 U2 og E) with 0 by ring;
      setoid_replace (cy SS U1 U2 og E - cy SS U1 U2 og E) with 0 by ring; ring).
ring.
Qed.

(** ** Orientation *)

Ltac eqo_tac :=
  let SS := fresh "SS" in let U1 := fresh "U1" in
  let U2 := fresh "U2" in let og := fresh "og" in
  let H := fresh "H" in
  intros ? ? ? ? ? ? H;
  destruct exists_grid_spec as [SS [U1 [U2 og]]];
  rewrite (eqo_crossP SS U1 U2 og) in H |- *;
  match goal with
  | H : PosF ?x |- PosF ?y => setoid_replace y with x by (unfold crossP, crossF; ring); exact H
  end.

Lemma eqo_perm_213 : forall A B C D E F, eqo A B C D E F -> eqo B A C E D F.
Proof. eqo_tac. Qed.

Lemma eqo_perm_231 : forall A B C D E F, eqo A B C D E F -> eqo B C A D E F.
Proof. eqo_tac. Qed.

Lemma eqo_perm_123_231 : forall A B C D E F, eqo A B C D E F -> eqo A B C E F D.
Proof. eqo_tac. Qed.

Lemma eqo_sym : forall A B C D E F, eqo A B C D E F -> eqo D E F A B C.
Proof. eqo_tac. Qed.

Lemma eqo_perm_132 : forall A B C D E F, eqo A B C D E F -> eqo A C B D F E.
Proof. eqo_tac. Qed.

Lemma eqo_perm_213_312 : forall A B C D E F, eqo A B C D F E -> eqo B A C E F D.
Proof. eqo_tac. Qed.

Lemma eqo_perm_231_213 : forall A B C D E F, eqo A B C D F E -> eqo B C A E D F.
Proof. eqo_tac. Qed.

Lemma eqo_perm_sym_132 : forall A B C D E F, eqo A B C D F E -> eqo D E F A C B.
Proof. eqo_tac. Qed.

Lemma sameclock_ncoll_0 : forall A B C X Y Z, eqo A B C X Y Z -> ~ collinear A B C.
Proof.
intros A B C X Y Z H HCol; grid.
apply (eqo_crossP SS U1 U2 og) in H; apply (col_crossP SS U1 U2 og) in HCol.
apply (posF_neq0 _ H); rewrite HCol; ring.
Qed.

Lemma sameclock_ncoll_1 : forall A B C X Y Z, eqo A B C X Y Z -> ~ collinear X Y Z.
Proof. intros A B C X Y Z H; apply (sameclock_ncoll_0 X Y Z A B C), eqo_sym, H. Qed.

(** ** Similar and congruent triangles *)

Lemma similar_perm_213 : forall A B C D E F,
  similarTriangles A B C D E F -> similarTriangles B A C E D F.
Proof.
intros A B C D E F [H1 [H2 H3]].
split; [apply conga_comm, H3|split; apply conga_comm; assumption].
Qed.

Lemma cong3_perm_231 : forall A B C D E F,
  congruentTriangles A B C D E F -> congruentTriangles B C A E F D.
Proof. intros A B C D E F [H1 [H2 H3]]; split; [|split]; Cong. Qed.

Lemma sym_simtri_0 : forall A B C D E F,
  similarTrianglesDirect A B C D E F -> similarTrianglesDirect B A C E D F.
Proof.
intros A B C D E F [H1 H2]; split; [apply similar_perm_213, H1|apply eqo_perm_213, H2].
Qed.

Lemma sym_simtri_1 : forall A B C D E F,
  similarTrianglesDirect A B C D E F -> similarTrianglesDirect B C A E F D.
Proof.
intros A B C D E F [H1 H2]; split; [apply similar_perm_231, H1|].
apply eqo_perm_123_231, eqo_perm_231, H2.
Qed.

Lemma sym_simtrir_0 : forall A B C D E F,
  similarTrianglesReverse A B C D E F -> similarTrianglesReverse B A C E D F.
Proof.
intros A B C D E F [H1 H2]; split; [apply similar_perm_213, H1|apply eqo_perm_213_312, H2].
Qed.

Lemma sym_simtrir_1 : forall A B C D E F,
  similarTrianglesReverse A B C D E F -> similarTrianglesReverse B C A E F D.
Proof.
intros A B C D E F [H1 H2]; split; [apply similar_perm_231, H1|apply eqo_perm_231_213, H2].
Qed.

Lemma sym_simtrir_2 : forall A B C D E F,
  similarTrianglesReverse A B C D E F -> similarTrianglesReverse D E F A B C.
Proof.
intros A B C D E F [H1 H2]; split; [apply similar_sym, H1|apply eqo_perm_sym_132, H2].
Qed.

Lemma sym_contri_1 : forall A B C D E F,
  congruentTrianglesDirect A B C D E F -> congruentTrianglesDirect B C A E F D.
Proof.
intros A B C D E F [H1 H2]; split; [apply cong3_perm_231, H1|].
apply eqo_perm_123_231, eqo_perm_231, H2.
Qed.

Lemma sym_contrir_1 : forall A B C D E F,
  congruentTrianglesReverse A B C D E F -> congruentTrianglesReverse B C A E F D.
Proof.
intros A B C D E F [H1 H2]; split; [apply cong3_perm_231, H1|apply eqo_perm_231_213, H2].
Qed.

(** ** Relative positions *)

Lemma sym_sameside_0 : forall A B C D E F,
  sameRelativePosition A B C D E F -> sameRelativePosition A C B D E F.
Proof.
intros A B C D E F [H1 H2]; split; split; intro H.
- apply H1, acute_sym, H.
- apply acute_sym, H1, H.
- apply H2, obtuse_sym, H.
- apply obtuse_sym, H2, H.
Qed.

Lemma sym_sameside_1 : forall A B C D E F,
  sameRelativePosition A B C D E F -> sameRelativePosition A B C D F E.
Proof.
intros A B C D E F [H1 H2]; split; split; intro H.
- apply acute_sym, H1, H.
- apply H1, acute_sym, H.
- apply obtuse_sym, H2, H.
- apply H2, obtuse_sym, H.
Qed.

(** ** The incenter lemma and [ncoll_of_eqangle] *)

(** I is the origin and t is orthogonal to IC. *)
Lemma alg_incenter : forall ax ay bx by' cx cy tx ty,
  FAeqF (bx-ax) (by'-ay) (0-ax) (0-ay) (0-ax) (0-ay) (cx-ax) (cy-ay) ->
  FAeqF (ax-bx) (ay-by') (0-bx) (0-by') (0-bx) (0-by') (cx-bx) (cy-by') ->
  FAeqF (ax-cx) (ay-cy) (0-cx) (0-cy) (0-cx) (0-cy) (bx-cx) (by'-cy) ->
  dotF tx ty cx cy =F= 0 ->
  crossF (bx-ax) (by'-ay) (cx-ax) (cy-ay) * sqnF cx cy *
  (dotF (0-ax) (0-ay) (0-bx) (0-by') * crossF (cx-ax) (cy-ay) tx ty -
   crossF (0-ax) (0-ay) (0-bx) (0-by') * dotF (cx-ax) (cy-ay) tx ty) =F= 0.
Proof. intros; alg. Qed.

Lemma FAeqF_col : forall ux uy vx vy wx wy tx ty,
  ~ sqnF ux uy =F= 0 -> ~ sqnF vx vy =F= 0 ->
  FAeqF ux uy vx vy wx wy tx ty -> crossF ux uy vx vy =F= 0 ->
  crossF wx wy tx ty =F= 0.
Proof.
intros ux uy vx vy wx wy tx ty Hu Hv H Hc.
assert (Hd : ~ dotF ux uy vx vy =F= 0).
  {
  intro Hd; apply (dot_cross_nonzero ux uy vx vy Hu Hv); rewrite Hd, Hc; ring.
  }
apply (cancelF _ _ Hd); unfold FAeqF in H; rewrite H, Hc; ring.
Qed.

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation X := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation Y := (full_angles_coordinates.cy SS U1 U2 og).

Ltac unf := unfold d2, FAeqF, dotF, crossF, sqnF in *.

Lemma incenter_lemma_grid : forall A B C I P Q,
  equalLineAngles A B A I A I A C -> equalLineAngles B A B I B I B C ->
  equalLineAngles C A C I C I C B ->
  ~ collinear A B C -> A <> I -> B <> I -> C <> I ->
  perpendicular P Q C I -> equalLineAngles A I B I A C P Q.
Proof.
intros A B C I P Q HE1 HE2 HE3 HNCol HAI HBI HCI HP.
destruct (ncoll_diff A B C HNCol) as [HAB [HAC HBC]].
destruct (perp_distinct P Q C I HP) as [HPQ _].
apply (FA_FAeqF SS U1 U2 og) in HE1.
apply (FA_FAeqF SS U1 U2 og) in HE2.
apply (FA_FAeqF SS U1 U2 og) in HE3.
assert (HPd := perpendicular_dotF SS U1 U2 og P Q C I HP).
assert (H := alg_incenter (X A - X I) (Y A - Y I) (X B - X I) (Y B - Y I) (X C - X I) (Y C - Y I)
                          (X Q - X P) (Y Q - Y P)
                          ltac:(revert HE1; unf; intro; nsatz) ltac:(revert HE2; unf; intro; nsatz)
                          ltac:(revert HE3; unf; intro; nsatz) ltac:(revert HPd; unf; intro; nsatz)).
assert (Hn : ~ crossF (X B - X I - (X A - X I)) (Y B - Y I - (Y A - Y I))
                      (X C - X I - (X A - X I)) (Y C - Y I - (Y A - Y I)) =F= 0).
  {
  intro Hc; apply (ncol_crossF SS U1 U2 og A B C HNCol); revert Hc; unf; intro; nsatz.
  }
apply (cancelF _ _ (neqO_mul_neqO _ _ Hn (d2_neq SS U1 U2 og I C (not_eq_sym HCI)))) in H.
apply (FAeqF_FA SS U1 U2 og); auto.
revert H; unf; intro; nsatz.
Qed.

Lemma ncoll_of_eqangle_grid : forall P A B Q,
  equalLineAngles P A P B Q A Q B ->
  ~ collinear P Q A \/ ~ collinear P Q B \/ ~ collinear P A B \/ ~ collinear Q A B ->
  A <> B -> A <> P -> B <> P -> A <> Q -> B <> Q ->
  ~ collinear A B P /\ ~ collinear A B Q.
Proof.
intros P A B Q HE HNC HAB HAP HBP HAQ HBQ.
apply (FA_FAeqF SS U1 U2 og) in HE.
assert (Hall : collinear A B P -> collinear A B Q -> False).
  {
  intros HP HQ.
  destruct HNC as [HN|[HN|[HN|HN]]]; apply HN; ColR.
  }
split; intro HCol.
- apply Hall; [exact HCol|].
  apply (collinear_fcross SS U1 U2 og).
  assert (Hc : crossF (X A - X Q) (Y A - Y Q) (X B - X Q) (Y B - Y Q) =F= 0).
    {
    apply (FAeqF_col (X A - X P) (Y A - Y P) (X B - X P) (Y B - Y P));
      [apply (d2_neq SS U1 U2 og P A); auto|apply (d2_neq SS U1 U2 og P B); auto|exact HE|].
    apply (collinear_fcross SS U1 U2 og) in HCol; revert HCol; unfold fcross, vx, vy; unf;
      intro; nsatz.
    }
  revert Hc; unfold fcross, vx, vy; unf; intro; nsatz.
- apply Hall; [|exact HCol].
  apply (collinear_fcross SS U1 U2 og).
  assert (Hc : crossF (X A - X P) (Y A - Y P) (X B - X P) (Y B - Y P) =F= 0).
    {
    apply (FAeqF_col (X A - X Q) (Y A - Y Q) (X B - X Q) (Y B - Y Q));
      [apply (d2_neq SS U1 U2 og Q A); auto|apply (d2_neq SS U1 U2 og Q B); auto
      |apply FAeqF_sym, HE|].
    apply (collinear_fcross SS U1 U2 og) in HCol; revert HCol; unfold fcross, vx, vy; unf;
      intro; nsatz.
    }
  revert Hc; unfold fcross, vx, vy; unf; intro; nsatz.
Qed.

End Grid.

Lemma incenter_lemma : forall A B C I P Q,
  equalLineAngles A B A I A I A C -> equalLineAngles B A B I B I B C ->
  equalLineAngles C A C I C I C B ->
  ~ collinear A B C -> A <> I -> B <> I -> C <> I ->
  perpendicular P Q C I -> equalLineAngles A I B I A C P Q.
Proof. grid; apply (incenter_lemma_grid SS U1 U2 og). Qed.

Lemma ncoll_of_eqangle : forall P A B Q,
  equalLineAngles P A P B Q A Q B ->
  ~ collinear P Q A \/ ~ collinear P Q B \/ ~ collinear P A B \/ ~ collinear Q A B ->
  A <> B -> A <> P -> B <> P -> A <> Q -> B <> Q ->
  ~ collinear A B P /\ ~ collinear A B Q.
Proof. grid; apply (ncoll_of_eqangle_grid SS U1 U2 og). Qed.

End full_angles_ratios_properties.
