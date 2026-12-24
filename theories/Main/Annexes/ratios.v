(** * Ratios: the synthetic definition and the coordinates

    [equalRatios A B C D E F G H] (AB / CD = EF / GH, defined in
    [line_angles_ratios.v] with Thales' configuration) is equivalent to
    C <> D, G <> H and AB^2 GH^2 = CD^2 EF^2 in coordinates.  We deduce the
    properties of ratios and the theorems which only use ratios and full
    angles. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.project.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section Ratios.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRing5 : ringF.

Lemma cancel_eqF : forall c x y : F, ~ c =F= 0 -> c * x =F= c * y -> x =F= y.
Proof.
intros c x y Hc H; apply subF__eq0, (cancelF c); [assumption|].
setoid_replace (c * (x - y)) with (c * x - c * y) by ring; rewrite H; ring.
Qed.

Ltac unf := unfold d2, FAeqF, dotF, crossF, sqnF in *.

Section Grid.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation D2 := (d2 SS U1 U2 og).

(** AB / CD = EF / GH in coordinates. *)
Definition ER A B C D E F G H :=
  C <> D /\ G <> H /\ D2 A B * D2 G H =F= D2 C D * D2 E F.

Lemma col_crossF : forall A B C, collinear A B C ->
  crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F= 0.
Proof.
intros A B C HCol; apply (collinear_fcross SS U1 U2 og) in HCol; exact HCol.
Qed.

Lemma d2_eq0 : forall A B, D2 A B =F= 0 -> A = B.
Proof.
intros A B H; destruct (eq_dec_points A B) as [|HAB]; [assumption|].
exfalso; apply (d2_neq SS U1 U2 og A B HAB), H.
Qed.

Lemma d2_AA : forall A, D2 A A =F= 0.
Proof. intro; unf; ring. Qed.

(** Thales' theorem in coordinates. *)
Lemma thales_d2 : forall O P Q P' Q',
  ~ collinear O Q Q' -> collinear O Q P -> collinear O Q' P' ->
  crossF (cx SS U1 U2 og P' - cx SS U1 U2 og P) (cy SS U1 U2 og P' - cy SS U1 U2 og P) (cx SS U1 U2 og Q' - cx SS U1 U2 og Q) (cy SS U1 U2 og Q' - cy SS U1 U2 og Q) =F= 0 ->
  D2 O P' * D2 O Q =F= D2 O P * D2 O Q'.
Proof.
intros O P Q P' Q' HNCol HC1 HC2 HPar.
apply col_crossF in HC1; apply col_crossF in HC2.
assert (H1 : crossF (cx SS U1 U2 og P - cx SS U1 U2 og O) (cy SS U1 U2 og P - cy SS U1 U2 og O) (cx SS U1 U2 og Q - cx SS U1 U2 og O) (cy SS U1 U2 og Q - cy SS U1 U2 og O) =F= 0)
  by (revert HC1; unf; intro; nsatz).
assert (H2 : crossF (cx SS U1 U2 og P' - cx SS U1 U2 og O) (cy SS U1 U2 og P' - cy SS U1 U2 og O) (cx SS U1 U2 og Q' - cx SS U1 U2 og O) (cy SS U1 U2 og Q' - cy SS U1 U2 og O) =F= 0)
  by (revert HC2; unf; intro; nsatz).
assert (H3 : crossF (cx SS U1 U2 og P' - cx SS U1 U2 og O - (cx SS U1 U2 og P - cx SS U1 U2 og O)) (cy SS U1 U2 og P' - cy SS U1 U2 og O - (cy SS U1 U2 og P - cy SS U1 U2 og O))
                    (cx SS U1 U2 og Q' - cx SS U1 U2 og O - (cx SS U1 U2 og Q - cx SS U1 U2 og O)) (cy SS U1 U2 og Q' - cy SS U1 U2 og O - (cy SS U1 U2 og Q - cy SS U1 U2 og O)) =F= 0)
  by (revert HPar; unf; intro; nsatz).
assert (H := alg_thales _ _ _ _ _ _ _ _ H1 H2 H3).
assert (Hn := ncol_crossF SS U1 U2 og O Q Q' HNCol).
apply subF__eq0, (cancelF _ _ (neqO_mul_neqO _ _ Hn Hn)), H.
Qed.

Lemma equalRatios__ER : forall A B C D E F G H,
  equalRatios A B C D E F G H -> ER A B C D E F G H.
Proof.
intros A B C D E F G H
  [HCD [HGH [O [P [Q [P' [Q' [HNCol [HP [HP' [HC1 [HC2 [HC3 [HC4 HPar]]]]]]]]]]]]]].
split; [assumption|split; [assumption|]].
assert (HCol1 : collinear O Q P) by (destruct HP as [|HP]; [subst; Col|apply out_col, HP]).
assert (HCol2 : collinear O Q' P') by (destruct HP' as [|HP']; [subst; Col|apply out_col, HP']).
assert (HX : crossF (cx SS U1 U2 og P' - cx SS U1 U2 og P) (cy SS U1 U2 og P' - cy SS U1 U2 og P) (cx SS U1 U2 og Q' - cx SS U1 U2 og Q) (cy SS U1 U2 og Q' - cy SS U1 U2 og Q) =F= 0).
  {
  destruct HPar as [[HPO HP'O]|HPar]; [subst; unf; ring|].
  apply (parallel_crossF' SS U1 U2 og), HPar.
  }
assert (HT := thales_d2 O P Q P' Q' HNCol HCol1 HCol2 HX).
apply (cong_d2 SS U1 U2 og) in HC1; apply (cong_d2 SS U1 U2 og) in HC2;
apply (cong_d2 SS U1 U2 og) in HC3; apply (cong_d2 SS U1 U2 og) in HC4.
rewrite <- HC1, <- HC2, <- HC3, <- HC4, <- HT; ring.
Qed.

Lemma ER__equalRatios : forall A B C D E F G H,
  ER A B C D E F G H -> equalRatios A B C D E F G H.
Proof.
intros A B C D E F G H [HCD [HGH HR]].
split; [assumption|split; [assumption|]].
destruct (not_col_exists C D HCD) as [X HX].
assert (HCX : C <> X) by (intro; subst; Col).
destruct (segment_construction_3 C X G H HCX HGH) as [Q' [HOut' HC']].
assert (HCQ' : C <> Q') by (intro; subst; apply HGH, cong_reverse_identity with Q'; Cong).
assert (HNCol : ~ collinear C D Q') by (intro; apply HX; apply out_col in HOut'; ColR).
assert (HDQ' : D <> Q') by (intro; subst; Col).
destruct (eq_dec_points A B) as [|HAB].
- (* A = B, hence E = F *)
  subst B.
  assert (HEF : E = F).
    {
    apply d2_eq0, (cancelF (D2 C D)); [apply d2_neq, HCD|].
    rewrite <- HR, d2_AA; ring.
    }
  subst F.
  exists C, C, D, C, Q'; repeat split; auto; try apply cong_trivial_identity; Cong.
- destruct (segment_construction_3 C D A B HCD HAB) as [P [HOut HC]].
  assert (HCP : C <> P) by (intro; subst; apply HAB, cong_reverse_identity with P; Cong).
  assert (HNPar : ~ parallel D Q' C Q').
    {
    intro HPar; apply HNCol.
    assert (HCol : collinear Q' D C) by (apply par_id; Par).
    Col.
    }
  destruct (project_existence P C Q' D Q' HDQ' HCQ' HNPar) as [P' [HProj _]].
  assert (HCol' : collinear C Q' P') by (destruct HProj as [_ [_ [_ [HCol _]]]]; Col).
  assert (HColP : collinear C D P) by (apply out_col, HOut).
  assert (HPP' : P <> P').
    {
    intro; subst P'; apply HNCol; ColR.
    }
  assert (HPar : parallel P P' D Q') by (apply (project_par_dir P P' C Q'); assumption).
  assert (HCP' : C <> P').
    {
    intro; subst P'.
    apply (parallel_crossF' SS U1 U2 og) in HPar.
    apply col_crossF in HColP.
    assert (Hn1 := ncol_crossF SS U1 U2 og C D Q' HNCol).
    assert (Hn2 := d2_neq SS U1 U2 og C D HCD).
    assert (Hn3 : ~ dotF (cx SS U1 U2 og P - cx SS U1 U2 og C) (cy SS U1 U2 og P - cy SS U1 U2 og C) (cx SS U1 U2 og D - cx SS U1 U2 og C) (cy SS U1 U2 og D - cy SS U1 U2 og C) =F= 0).
      {
      intro Hd; apply (dot_cross_nonzero _ _ _ _ (d2_neq SS U1 U2 og C P HCP) Hn2).
      assert (Hc : crossF (cx SS U1 U2 og P - cx SS U1 U2 og C) (cy SS U1 U2 og P - cy SS U1 U2 og C) (cx SS U1 U2 og D - cx SS U1 U2 og C) (cy SS U1 U2 og D - cy SS U1 U2 og C) =F= 0)
        by (revert HColP; unf; intro; nsatz).
      rewrite Hd, Hc; ring.
      }
    apply Hn1, (cancelF _ _ (neqO_mul_neqO _ _ Hn2 Hn3)).
    revert HPar HColP; unf; intros; nsatz.
    }
  assert (HProjC : Proj C C C Q' D Q').
    { split; [auto|split; [auto|split; [intro; apply HNPar; Par|split; [Col|right; reflexivity]]]]. }
  assert (HProjD : Proj D Q' C Q' D Q').
    { split; [auto|split; [auto|split; [intro; apply HNPar; Par|split; [Col|left; apply par_reflexivity, HDQ']]]]. }
  assert (HOutP' : onRay C Q' P').
    {
    split; [auto|split; [auto|]].
    destruct HOut as [_ [_ [HBet|HBet]]].
    - left; apply (project_preserves_bet C Q' D Q' C D P); assumption.
    - right; apply (project_preserves_bet C Q' D Q' C P D); assumption.
    }
  assert (HT := thales_d2 C P D P' Q' HNCol HColP HCol'
                          (parallel_crossF' SS U1 U2 og P P' D Q' HPar)).
  apply (cong_d2 SS U1 U2 og) in HC; apply (cong_d2 SS U1 U2 og) in HC'.
  assert (HE : D2 C P' =F= D2 E F).
    {
    apply (cancel_eqF (D2 C D)); [apply d2_neq, HCD|].
    rewrite (Rmul_comm ringF (D2 C D) (D2 C P')), HT, HC, HC', HR; ring.
    }
  exists C, P, D, P', Q'; repeat split; auto; try (right; assumption);
    try apply (cong_d2 SS U1 U2 og); try assumption; try reflexivity.
Qed.

Lemma equalRatios_ER : forall A B C D E F G H,
  equalRatios A B C D E F G H <-> ER A B C D E F G H.
Proof. intros; split; [apply equalRatios__ER|apply ER__equalRatios]. Qed.

End Grid.

Ltac grid := destruct exists_grid_spec as [SS [U1 [U2 og]]].

Ltac to_ER' SS U1 U2 og :=
  repeat match goal with
    | H : equalRatios _ _ _ _ _ _ _ _ |- _ =>
        apply (equalRatios_ER SS U1 U2 og) in H; destruct H as [? [? H]]
  end;
  try (apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]]).

Ltac to_ER :=
  let SS := fresh "SS" in let U1 := fresh "U1" in
  let U2 := fresh "U2" in let og := fresh "og" in
  destruct exists_grid_spec as [SS [U1 [U2 og]]]; to_ER' SS U1 U2 og.

Ltac d2nz := match goal with
  | H : ?A <> ?B |- ~ d2 ?SS ?U1 ?U2 ?og ?A ?B =F= 0 => apply d2_neq, H
  end.

(** ** Properties of ratios *)

Lemma equalRatios_refl : forall A B C D,
  A <> B -> C <> D -> equalRatios A B C D A B C D.
Proof. intros; to_ER; ring. Qed.

Lemma equalRatios_sym : forall A B C D E F G H,
  equalRatios A B C D E F G H -> equalRatios E F G H A B C D.
Proof. intros; to_ER; nsatz. Qed.

Lemma equalRatios_trans : forall A B C D E F G H I J K L,
  equalRatios A B C D E F G H -> equalRatios E F G H I J K L ->
  equalRatios A B C D I J K L.
Proof.
intros; to_ER.
apply (cancel_eqF (d2 SS U1 U2 og G H)); [d2nz|nsatz].
Qed.

Lemma equalRatios_congruent : forall A B C D E F,
  congruent A B E F -> C <> D -> A <> B -> equalRatios A B C D E F C D.
Proof.
intros A B C D E F HC HCD HAB; to_ER.
apply (cong_d2 SS U1 U2 og) in HC; rewrite HC; ring.
Qed.

Lemma equalRatios_inv : forall A B C D E F G H,
  equalRatios A B C D E F G H -> A <> B -> E <> F -> equalRatios C D A B G H E F.
Proof. intros; to_ER; nsatz. Qed.

Lemma equalRatios_self : forall A B C D,
  A <> B -> C <> D -> equalRatios A B A B C D C D.
Proof. intros; to_ER; ring. Qed.

Lemma equalRatios_mul : forall A B C D E F M N P Q R U,
  equalRatios A B C D M N P Q -> equalRatios C D E F P Q R U ->
  equalRatios A B E F M N R U.
Proof.
intros; to_ER.
apply (cancel_eqF (d2 SS U1 U2 og C D * d2 SS U1 U2 og P Q));
  [apply neqO_mul_neqO; d2nz|nsatz].
Qed.

Lemma equalRatios_one : forall A B C D E F,
  equalRatios A B C D E F E F -> congruent A B C D.
Proof.
intros A B C D E F HR; to_ER; apply (cong_d2 SS U1 U2 og).
apply (cancel_eqF (d2 SS U1 U2 og E F)); [d2nz|nsatz].
Qed.

Lemma equalRatios_swap_means : forall A B C D E F G H,
  equalRatios A B C D E F G H -> E <> F -> equalRatios A B E F C D G H.
Proof. intros; to_ER; nsatz. Qed.

(** ** divide_congruence_by_segment: Divide congruence equation by segment *)
Lemma divide_congruence_by_segment : forall A B C D X Y,
  congruent A B C D -> X <> Y -> A <> B -> C <> D ->
  equalRatios A B X Y C D X Y.
Proof.
intros A B C D X Y HC HXY HAB HCD; to_ER.
apply (cong_d2 SS U1 U2 og) in HC; rewrite HC; ring.
Qed.

(** ** bisector_theorem_2: Bisector theorem II *)
Lemma bisector_theorem_2 : forall A B D C,
  equalLineAngles A B A D A D A C -> collinear D B C -> ~ collinear A B C ->
  A <> D -> B <> D -> C <> D ->
  equalRatios D B D C A B A C.
Proof.
intros A B D C HE HCol HNCol HAD HBD HCD.
assert (HAC : A <> C) by (intro; subst; Col).
grid.
apply (FA_FAeqF SS U1 U2 og) in HE.
apply (col_crossF SS U1 U2 og) in HCol.
assert (H2 : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og B - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A))
                    (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A)) =F= 0)
  by (revert HCol; unf; intro; nsatz).
assert (H := alg_r12 _ _ _ _ _ _ HE H2).
apply (cancelF _ _ (ncol_crossF SS U1 U2 og A B C HNCol)) in H.
apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
revert H; unf; intro; nsatz.
Qed.

(** ** bisector_theorem_1: Bisector theorem I *)
Lemma bisector_theorem_1 : forall D B C A,
  equalRatios D B D C A B A C -> collinear D B C -> ~ collinear A B C ->
  A <> D -> B <> D -> C <> D ->
  equalLineAngles A B A D A D A C.
Proof.
intros D B C A HR HCol HNCol HAD HBD HCD.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
grid.
apply (equalRatios_ER SS U1 U2 og) in HR; destruct HR as [_ [_ HR]].
apply (col_crossF SS U1 U2 og) in HCol.
assert (H1 : sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og B - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A)) *
             sqnF (cx SS U1 U2 og C - cx SS U1 U2 og A) (cy SS U1 U2 og C - cy SS U1 U2 og A) =F=
             sqnF (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A)) *
             sqnF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A))
  by (revert HR; unf; intro; nsatz).
assert (H2 : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og B - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A))
                    (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og D - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og D - cy SS U1 U2 og A)) =F= 0)
  by (revert HCol; unf; intro; nsatz).
assert (H := alg_r11 _ _ _ _ _ _ H1 H2).
assert (Hn : ~ sqnF (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og B - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og B - cy SS U1 U2 og A)) =F= 0).
  {
  intro Hd; apply (d2_neq SS U1 U2 og B C HBC); revert Hd; unf; intro; nsatz.
  }
apply (cancelF _ _ (neqO_mul_neqO _ _ (ncol_crossF SS U1 U2 og A B C HNCol) Hn)) in H.
apply (FAeqF_FA SS U1 U2 og); auto.
apply subF__eq0, H.
Qed.

(** ** thales_theorem_4: Thales theorem IV *)
Lemma thales_theorem_4 : forall A B C D M N,
  parallel A B C D -> collinear M A D -> collinear N B C -> parallel M N A B ->
  ~ collinear A B C ->
  A <> D -> A <> M -> B <> N -> C <> D -> C <> N -> D <> M -> M <> N ->
  equalRatios M A M D N B N C.
Proof.
intros A B C D M N HP1 HC1 HC2 HP2 HNCol HAD HAM HBN HCD HCN HDM HMN.
grid.
apply (parallel_crossF' SS U1 U2 og) in HP1; apply (parallel_crossF' SS U1 U2 og) in HP2.
apply (col_crossF SS U1 U2 og) in HC1; apply (col_crossF SS U1 U2 og) in HC2.
assert (H1 : crossF (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A)
                    (cx SS U1 U2 og D - cx SS U1 U2 og A - (cx SS U1 U2 og C - cx SS U1 U2 og A)) (cy SS U1 U2 og D - cy SS U1 U2 og A - (cy SS U1 U2 og C - cy SS U1 U2 og A)) =F= 0)
  by (revert HP1; unf; intro; nsatz).
assert (H2 : crossF (cx SS U1 U2 og M - cx SS U1 U2 og A) (cy SS U1 U2 og M - cy SS U1 U2 og A) (cx SS U1 U2 og D - cx SS U1 U2 og A) (cy SS U1 U2 og D - cy SS U1 U2 og A) =F= 0)
  by (revert HC1; unf; intro; nsatz).
assert (H3 : crossF (cx SS U1 U2 og N - cx SS U1 U2 og A - (cx SS U1 U2 og B - cx SS U1 U2 og A)) (cy SS U1 U2 og N - cy SS U1 U2 og A - (cy SS U1 U2 og B - cy SS U1 U2 og A))
                    (cx SS U1 U2 og C - cx SS U1 U2 og A - (cx SS U1 U2 og B - cx SS U1 U2 og A)) (cy SS U1 U2 og C - cy SS U1 U2 og A - (cy SS U1 U2 og B - cy SS U1 U2 og A)) =F= 0)
  by (revert HC2; unf; intro; nsatz).
assert (H4 : crossF (cx SS U1 U2 og N - cx SS U1 U2 og A - (cx SS U1 U2 og M - cx SS U1 U2 og A)) (cy SS U1 U2 og N - cy SS U1 U2 og A - (cy SS U1 U2 og M - cy SS U1 U2 og A))
                    (cx SS U1 U2 og B - cx SS U1 U2 og A) (cy SS U1 U2 og B - cy SS U1 U2 og A) =F= 0)
  by (revert HP2; unf; intro; nsatz).
assert (H := alg_r42 _ _ _ _ _ _ _ _ _ _ H1 H2 H3 H4).
apply (cancelF _ _ (ncol_crossF SS U1 U2 og A B C HNCol)) in H.
apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
revert H; unf; intro; nsatz.
Qed.

End Ratios.
