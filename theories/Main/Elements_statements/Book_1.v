(** * Euclid's Elements

  Book I
*)

(**
  We present in this file the formalization of the propositions
  from the first book of Euclid's Elements.
  Our formal proofs are not formalizations of
  Euclid's proofs; they can be very different
  because we do not use the axiom system of Euclid.
  The proofs are performed in the context of Tarski's axioms.
  We have proven the bi-interpretability with
  the corresponding Hilbert's axioms,
  hence the user can choose his favorite axiom system.

  The english version of the propositions is imported from the
  xml version of Euclid's Elements provided by the Perseus project:
  http://www.perseus.tufts.edu/hopper/text?doc=Perseus:text:1999.01.0086 .
  The GeoGebra figures have been created by Gianluigi Trivia:
  https://www.geogebra.org/m/qScJxt8s .

  Hence, this file is licenced under
  https://creativecommons.org/licenses/by-sa/3.0/us/
  in addition to LGPL 3.0.
*)

(** #
<script type="text/javascript" src="https://www.geogebra.org/scripts/deployggb.js"></script>
<script type="text/javascript">
    var applet1 = new GGBApplet({material_id: "r4D6cEeh"}, true);
    var applet2 = new GGBApplet({material_id: "ERFPd6Gx"}, true);
    var applet3 = new GGBApplet({material_id: "rXcJrHZh"}, true);
    var applet4 = new GGBApplet({material_id: "uEgvYkrc"}, true);
    var applet5 = new GGBApplet({material_id: "tn33uzyD"}, true);
    var applet6 = new GGBApplet({material_id: "VCsxJRRH"}, true);
    var applet7 = new GGBApplet({material_id: "d5dMrQXs"}, true);
    var applet8 = new GGBApplet({material_id: "aQqPfsMd"}, true);
    var applet9 = new GGBApplet({material_id: "RjFXAa9f"}, true);
    var applet10 = new GGBApplet({material_id: "mmRErFqd"}, true);
    var applet11 = new GGBApplet({material_id: "pMdtFxq6"}, true);
    var applet12 = new GGBApplet({material_id: "z5AkXe6N"}, true);
    var applet13 = new GGBApplet({material_id: "ZAHjwcyc"}, true);
    var applet14 = new GGBApplet({material_id: "UKg84dFT"}, true);
    var applet15 = new GGBApplet({material_id: "bnjUjQ9X"}, true);
    var applet16 = new GGBApplet({material_id: "Gg6rHEs3"}, true);
    var applet17 = new GGBApplet({material_id: "npxkCJpC"}, true);
    var applet18 = new GGBApplet({material_id: "VFYgBjGh"}, true);
    var applet19 = new GGBApplet({material_id: "AfKPEzb7"}, true);
    var applet20 = new GGBApplet({material_id: "fH6japew"}, true);
    var applet21 = new GGBApplet({material_id: "rXrbmX4t"}, true);
    var applet22 = new GGBApplet({material_id: "vc4qEQeN"}, true);
    var applet23 = new GGBApplet({material_id: "bThxPU7Q"}, true);
    var applet24 = new GGBApplet({material_id: "Tuz27uFN"}, true);
    var applet25 = new GGBApplet({material_id: "WwqvjYpu"}, true);
    var applet26 = new GGBApplet({material_id: "JUMQJ7pm"}, true);
    var applet27 = new GGBApplet({material_id: "bVZjmJwk"}, true);
    var applet28 = new GGBApplet({material_id: "zsQmywaj"}, true);
    var applet29 = new GGBApplet({material_id: "DhjHHgP5"}, true);
    var applet30 = new GGBApplet({material_id: "bKxnmXBq"}, true);
    var applet31 = new GGBApplet({material_id: "FfT7t9Cu"}, true);
    var applet32 = new GGBApplet({material_id: "mcBCaz8R"}, true);
    var applet33 = new GGBApplet({material_id: "k48aN5wj"}, true);
    var applet34 = new GGBApplet({material_id: "KgPuPTfy"}, true);
    var applet35 = new GGBApplet({material_id: "C7YJBaaB"}, true);
    var applet36 = new GGBApplet({material_id: "gdesjdZD"}, true);
    var applet37 = new GGBApplet({material_id: "TNp5dZa6"}, true);
    var applet38 = new GGBApplet({material_id: "B4FWM9g7"}, true);
    var applet39 = new GGBApplet({material_id: "jHyHD9q7"}, true);
    var applet40 = new GGBApplet({material_id: "W5SANQJp"}, true);
    var applet41 = new GGBApplet({material_id: "ZQtgFvAM"}, true);
    var applet42 = new GGBApplet({material_id: "UQYRQX7w"}, true);
    var applet43 = new GGBApplet({material_id: "anfyFSKf"}, true);
    var applet44 = new GGBApplet({material_id: "y6tFXckE"}, true);
    var applet45 = new GGBApplet({material_id: "vJQkwr7r"}, true);
    var applet46 = new GGBApplet({material_id: "GnrYvWx3"}, true);
    var applet47 = new GGBApplet({material_id: "tdxHWEBA"}, true);
    var applet48 = new GGBApplet({material_id: "T4HcNAgy"}, true);

    window.onload = function() {
        applet1.inject('applet_container1', 'preferHTML5');
        applet2.inject('applet_container2', 'preferHTML5');
        applet3.inject('applet_container3', 'preferHTML5');
        applet4.inject('applet_container4', 'preferHTML5');
        applet5.inject('applet_container5', 'preferHTML5');
        applet6.inject('applet_container6', 'preferHTML5');
        applet7.inject('applet_container7', 'preferHTML5');
        applet8.inject('applet_container8', 'preferHTML5');
        applet9.inject('applet_container9', 'preferHTML5');
        applet10.inject('applet_container10', 'preferHTML5');
        applet11.inject('applet_container11', 'preferHTML5');
        applet12.inject('applet_container12', 'preferHTML5');
        applet13.inject('applet_container13', 'preferHTML5');
        applet14.inject('applet_container14', 'preferHTML5');
        applet15.inject('applet_container15', 'preferHTML5');
        applet16.inject('applet_container16', 'preferHTML5');
        applet17.inject('applet_container17', 'preferHTML5');
        applet18.inject('applet_container18', 'preferHTML5');
        applet19.inject('applet_container19', 'preferHTML5');
        applet20.inject('applet_container20', 'preferHTML5');
        applet21.inject('applet_container21', 'preferHTML5');
        applet22.inject('applet_container22', 'preferHTML5');
        applet23.inject('applet_container23', 'preferHTML5');
        applet24.inject('applet_container24', 'preferHTML5');
        applet25.inject('applet_container25', 'preferHTML5');
        applet26.inject('applet_container26', 'preferHTML5');
        applet27.inject('applet_container27', 'preferHTML5');
        applet28.inject('applet_container28', 'preferHTML5');
        applet29.inject('applet_container29', 'preferHTML5');
        applet30.inject('applet_container30', 'preferHTML5');
        applet31.inject('applet_container31', 'preferHTML5');
        applet32.inject('applet_container32', 'preferHTML5');
        applet33.inject('applet_container33', 'preferHTML5');
        applet34.inject('applet_container34', 'preferHTML5');
        applet35.inject('applet_container35', 'preferHTML5');
        applet36.inject('applet_container36', 'preferHTML5');
        applet37.inject('applet_container37', 'preferHTML5');
        applet38.inject('applet_container38', 'preferHTML5');
        applet39.inject('applet_container39', 'preferHTML5');
        applet40.inject('applet_container40', 'preferHTML5');
        applet41.inject('applet_container41', 'preferHTML5');
        applet42.inject('applet_container42', 'preferHTML5');
        applet43.inject('applet_container43', 'preferHTML5');
        applet44.inject('applet_container44', 'preferHTML5');
        applet45.inject('applet_container45', 'preferHTML5');
        applet46.inject('applet_container46', 'preferHTML5');
        applet47.inject('applet_container47', 'preferHTML5');
        applet48.inject('applet_container48', 'preferHTML5');
    } </script>
# **)


Require Export GeoCoq.Main.Meta_theory.Continuity.elementary_continuity_props.
Require Export GeoCoq.Main.Annexes.coordinates_with_functions.

(** The imports above restore the step of assert_diffs of Ch11 without the
    cases of suma, which are added back here. *)
Ltac assert_diffs_step_ch11 ::=
  first [assert_diffs_step_ch09|assert_diffs_new_ch11|assert_diffs_new_suma].

(** * Proposition 1
    On a given finite straight line to construct an equilateral triangle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container1"></div> # **)

(** We proved this proposition in the context of euclidean geometry without
    any continuity axiom. It can also be proven more easily assuming a
    circle-circle intersection axiom, as Euclid implicitly did.
    Victor Pambuccian has shown that these hypotheses are minimal.
*)

Section Book_1_prop_1_euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma prop_1_euclidean : forall A B,
  exists C, congruent A B A C /\ congruent A B B C.
Proof.
destruct exists_grid_spec as [SS [U1 [U2 Hgrid]]].
apply (exists_equilateral_triangle SS U1 U2 Hgrid).
Qed.

End Book_1_prop_1_euclidean.

Section Book_1_prop_1_circle_circle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma prop_1_circle_circle :
  circle_circle ->
  forall A B, exists C, congruent A B A C /\ congruent A B B C.
Proof.
intros cc A B; apply circle_circle__circle_circle_bis in cc.
destruct (cc A B B A A B) as [C [HC1 HC2]]; Circle.
exists C; split; Cong.
Qed.

End Book_1_prop_1_circle_circle.

Section Book_1_part_2.

(** For the next 27 propositions, we do not need the 5th axiom of Euclid,
    nor any continuity axioms, except for Proposition 22,
    which needs Circle/Circle intersection axiom.
*)

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** * Proposition 2
    To place at a given point (as an extremity) a straight line equal to a
    given straight line.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container2"></div> # **)

Lemma prop_2 : forall A B C, exists L, congruent A L B C.
Proof. intros A B C; apply segment_construction_0. Qed.

(** * Proposition 3
    Given two unequal straight lines, to cut off from the greater
    a straight line equal to the less.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container3"></div> # **)

Lemma prop_3 : forall A B C1 C2,
  lessEqual C1 C2 A B ->
  exists E, betweenNonStrict A E B /\ congruent C1 C2 A E.
Proof. intros A B C1 C2 HLe; assumption. Qed.

(** * Proposition 4
    If two triangles have the two sides equal to two sides respectively,
    and have the angles contained by the equal straight lines equal,
    they will also have the base equal to the base, the triangle will be
    equal to the triangle, and the remaining angles will be equal to the
    remaining angles respectively, namely those which the equal sides subtend.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container4"></div> # **)

Lemma prop_4 : forall A B C D E F,
  congruentAngles C A B F D E -> congruent A C D F -> congruent A B D E ->
  congruent C B F E /\
  (C <> B -> congruentAngles A C B D F E /\ congruentAngles A B C D E F).
Proof. intros A B C D E F; apply l11_49. Qed.

(** * Proposition 5
    In isosceles triangles the angles at the base are equal to one another,
    and, if the equal straight lines be produced further, the angles under
    the base will be equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container5"></div> # **)

Lemma prop_5_1 : forall A B C,
  A <> B -> B <> C -> congruent A B A C -> congruentAngles A B C A C B.
Proof. intros A B C HAB HBC HCong; apply l11_44_1_a; auto. Qed.

Lemma prop_5_2 : forall A B C F G,
  A <> B -> B <> C -> congruent A B A C ->
  betweenNonStrict A B F -> B <> F -> betweenNonStrict A C G -> C <> G ->
  congruentAngles F B C G C B.
Proof.
intros A B C F G HAB HBC HCong HBet1 HBF HBet2 HCG.
apply l11_13 with A A; auto.
apply l11_44_1_a; auto.
Qed.

(** * Proposition 6
    If in a triangle two angles be equal to one another, the sides which
    subtend the equal angles will also be equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container6"></div> # **)

Lemma prop_6 : forall A B C,
  ~ collinear A B C -> congruentAngles A B C A C B -> congruent A B A C.
Proof. intros A B C HNCol; apply l11_44_1_b; Col. Qed.

(** * Proposition 7
    Given two straight lines constructed on a straight line (from its
    extremities) and meeting in a point, there cannot be constructed on the
    same straight line (from its extremities), and on the same side of it,
    two other straight lines meeting in another point and equal to the former
    two respectively, namely each to that which has the same extremity with it.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container7"></div> # **)

Lemma prop_7 : forall A B C C',
  congruent A C A C' -> congruent B C B C' -> sameSide A B C C' -> C = C'.
Proof.
intros A B C C' HCong1 HCong2 HOS.
assert (HNCol : ~ collinear A B C)
  by (apply one_side_not_col123 with C'; assumption).
destruct (l11_51 A B C A B C') as [HCongA1 [HCongA2 _]];
[intro; subst; apply HNCol; Col..|Cong|assumption|assumption|].
apply (l6_21 A C B C); Col; [intro; subst; apply HNCol; Col|apply out_col..].
- apply (conga_os__out B); Side.
- apply (conga_os__out A); assumption.
Qed.

(** * Proposition 8
    If two triangles have the two sides equal to two sides respectively,
    and have also the base equal to the base, they will also have the angles
    equal which are contained by the equal straight lines.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container8"></div> # **)

Lemma prop_8 : forall A B C D E F,
  A <> B -> A <> C -> B <> C ->
  congruent A B D E -> congruent A C D F -> congruent B C E F ->
  congruentAngles B A C E D F /\ congruentAngles A B C D E F /\
  congruentAngles B C A E F D.
Proof. exact l11_51. Qed.

(** * Proposition 9
    To bisect a given rectilineal angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container9"></div> # **)

Lemma prop_9 : forall A B C, A <> B -> A <> C ->
  exists F, insideAngle F B A C /\ congruentAngles F A B F A C.
Proof. intros A B C HAB HAC; apply angle_bisector; auto. Qed.

(** * Proposition 10
    To bisect a given finite straight line.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container10"></div> # **)

Lemma prop_10 : forall A B, exists D, midpoint D A B.
Proof. exact midpoint_existence. Qed.

(** * Proposition 11
    To draw a straight line at right angles to a given straight line from a
    given point on it.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container11"></div> # **)

Lemma prop_11 : forall A B C,
  A <> B -> collinear A B C -> exists F, perpendicular C F A B.
Proof. intros A B C HAB HCol; apply perp_exists; assumption. Qed.

(** * Proposition 12
    To a given infinite straight line, from a given point which is not on it,
    to draw a perpendicular straight line.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container12"></div> # **)

Lemma prop_12 : forall A B C,
  ~ collinear A B C -> exists H, collinear A B H /\ perpendicular A B C H.
Proof. exact l8_18_existence. Qed.

(** * Proposition 13
    If a straight line set up on a straight line make angles, it will make
    either two right angles or angles equal to two right angles.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container13"></div> # **)

Lemma prop_13 : forall A B C D P Q R,
  A <> B -> B <> C -> B <> D -> betweenNonStrict C B D ->
  P <> Q -> Q <> R -> rightAngle P Q R ->
  sumAngles C B A A B D C B D /\ sumAngles P Q R P Q R C B D.
Proof.
intros A B C D P Q R HAB HBC HBD HBet HPQ HQR HPer.
split; [apply bet__suma|apply bet_per2__suma]; auto.
Qed.

(** * Proposition 14
    If with any straight line, and at a point on it, two straight lines not
    lying on the same side make the adjacent angles equal to two right angles,
    the two straight lines will be in a straight line with one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container14"></div> # **)

Lemma prop_14 : forall A B C D P Q R S T U,
  oppositeSides A B C D -> rightAngle P Q R ->
  sumAngles A B C A B D S T U -> sumAngles P Q R P Q R S T U ->
  betweenNonStrict C B D.
Proof.
intros A B C D P Q R S T U HTS HP HSumA1 HSumA2.
apply (bet_conga__bet S T U);
[apply (per2_suma__bet P Q R P Q R); assumption|].
apply (suma2__conga A B C A B D); [assumption|].
apply suma_left_comm, ts__suma, HTS.
Qed.

(** * Proposition 15
    If two straight lines cut one another, they make the vertical angles
    equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container15"></div> # **)

Lemma prop_15 : forall A B C D E,
  betweenNonStrict A E B -> A <> E -> B <> E ->
  betweenNonStrict C E D -> C <> E -> D <> E ->
  congruentAngles A E C B E D.
Proof. intros A B C D E HBet1 HAE HBE HBet2 HCE HDE; apply l11_14; auto. Qed.

(** * Proposition 16
    In any triangle, if one of the sides is produced, the exterior angle is
    greater than either of the interior and opposite angles.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container16"></div> # **)

Lemma prop_16 : forall A B C D,
  ~ collinear A B C -> betweenNonStrict B C D -> C <> D ->
  lessThanAngles C A B A C D /\ lessThanAngles C B A A C D.
Proof. intros A B C D HNCol HBet HCD; apply l11_41; Col. Qed.

(** * Proposition 17
    In any triangle two angles taken together in any manner are less than two
    right angles.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container17"></div> # **)

(** Here, the fact that the two angles are less than two right angles is
    described with the SAMS predicate, which means that they have a
    "sum at most straight", and the fact that their sum is not a straight line.
*)

Lemma prop_17 : forall A B C P Q R,
  ~ collinear A B C -> sumAngles A B C B C A P Q R ->
  sumAnglesLessThanStraightAngle A B C B C A /\ ~ betweenNonStrict P Q R.
Proof.
intros A B C P Q R HNCol HSumA; split.
- apply sams123231; intro; subst; apply HNCol; Col.
- intro HBet; apply HNCol, col_suma__col with P Q R; Col.
Qed.

(** * Proposition 18
    In any triangle the greater side subtends the greater angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container18"></div> # **)

Lemma prop_18 : forall A B C,
  ~ collinear A B C -> lessThan A B A C -> lessThan B C A C ->
  lessThanAngles B C A A B C /\ lessThanAngles C A B A B C.
Proof.
intros A B C HNCol HLt1 HLt2; split.
- apply lta_left_comm, l11_44_2_a; Col.
- apply lta_right_comm, l11_44_2_a; [Col|apply lt_comm; assumption].
Qed.

(** * Proposition 19
    In any triangle the greater angle is subtended by the greater side.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container19"></div> # **)

Lemma prop_19 : forall A B C,
  ~ collinear A B C ->
  lessThanAngles B C A A B C -> lessThanAngles C A B A B C ->
  lessThan A B A C /\ lessThan B C A C.
Proof.
intros A B C HNCol HLta1 HLta2; split.
- apply l11_44_2_b, lta_left_comm; assumption.
- apply lt_comm, l11_44_2_b, lta_right_comm; assumption.
Qed.

(** * Proposition 20
    In any triangle two sides taken together in any manner are greater than
    the remaining one.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container20"></div> # **)

Lemma prop_20 : forall A B C P Q,
  ~ betweenNonStrict B A C -> sumSegments A B A C P Q -> lessThan B C P Q.
Proof.
intros A B C P Q HNBet HSum.
destruct (segment_construction B A A C) as [D [HBet HCong]].
apply (cong2_lt__lt B C B D); [|Cong|].
- apply triangle_strict_inequality with A; Cong.
- apply (sums2__cong56 A B A C); [|assumption].
  exists B, A, D; repeat split; Cong.
Qed.

(** * Proposition 21
    If on one of the sides of a triangle, from its extremities, there be
    constructed two straight lines meeting within the triangle, the straight
    lines so constructed will be less than the remaining two sides of the
    triangle, but will contain a greater angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container21"></div> # **)

Lemma prop_21_1 : forall A B C D,
  sameSide A B C D -> sameSide B C A D -> sameSide A C B D ->
  lessThanAngles B A C B D C.
Proof. exact os3__lta. Qed.

Lemma prop_21_2 : forall A B C D A1 A2 D1 D2,
  sameSide A B C D -> sameSide B C A D -> sameSide A C B D ->
  sumSegments A B A C A1 A2 -> sumSegments D B D C D1 D2 ->
  lessThan D1 D2 A1 A2.
Proof.
intros A B C D A1 A2 D1 D2 HOS1 HOS2 HOS3 HSum1 HSum2.
assert (HNCol : ~ collinear A B C)
  by (apply one_side_not_col123 with D; assumption).
destruct (os2__inangle A B C D) as [HAB [HCB [HDB [E [HBet [Heq|HOut]]]]]];
[Side|Side|subst; exfalso; apply HNCol; ColR|].
assert (HAE : A <> E)
  by (intro; subst E; apply (one_side_not_col124 A B C D); Col).
assert (HCE : C <> E)
  by (intro; subst E; apply (one_side_not_col124 B C A D); Col).
assert (HDE : D <> E)
  by (intro; subst E; apply (one_side_not_col124 A C B D); Col).
assert (HBet' : betweenNonStrict B D E).
  {
  apply out2__bet; [apply l6_6, HOut|].
  apply col_one_side_out with A; [Col|].
  apply invert_one_side, col_one_side with C; Col.
  }
destruct (ex_sums E B E C) as [P [Q HSum3]].
apply lt_transitivity with P Q.
- destruct (ex_sums E C E D) as [R [S HSum4]].
  apply le_lt34_sums2__lt with D B D C D B R S; Le.
  + apply prop_20 with E; [intro; apply HNCol; ColR|Sums].
  + apply sums_assoc_1 with E D E C E B; Sums.
- destruct (ex_sums A B A E) as [R [S HSum4]].
  apply le_lt12_sums2__lt with E B E C R S E C; Le.
  + apply prop_20 with A; [intro; apply HNCol; ColR|Sums].
  + apply sums_assoc_2 with A B A E A C; Sums.
Qed.

(** * Proposition 22
    Out of three straight lines, which are equal to three given straight
    lines, to construct a triangle: thus it is necessary that two of the
    straight lines taken together in any manner should be greater than the
    remaining one (cf. [I. 20]).
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container22"></div> # **)

(** This needs Circle/Circle intersection axiom *)

Lemma prop_22 :
  circle_circle ->
  forall A1 A2 B1 B2 C1 C2 A1' A2' B1' B2' C1' C2',
  sumSegments A1 A2 B1 B2 C1' C2' -> sumSegments A1 A2 C1 C2 B1' B2' ->
  sumSegments B1 B2 C1 C2 A1' A2' ->
  lessEqual C1 C2 C1' C2' -> lessEqual B1 B2 B1' B2' ->
  lessEqual A1 A2 A1' A2' ->
  exists F G K,
    congruent F G A1 A2 /\ congruent F K B1 B2 /\ congruent G K C1 C2.
Proof.
intro cc; apply circle_circle__circle_circle_bis in cc.
apply (circle_circle_bis__euclid_22 cc).
Qed.

(** * Proposition 23
    On a given straight line and at a point on it to construct a rectilineal
    angle equal to a given rectilineal angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container23"></div> # **)

Lemma prop_23 : forall A B C D E,
  A <> B -> C <> D -> C <> E -> exists F, congruentAngles D C E B A F.
Proof. intros A B C D E HAB HCD HCE; apply angle_construction_3; auto. Qed.

(** * Proposition 24
    If two triangles have the two sides equal to two sides respectively,
    but have the one of the angles contained by the equal straight lines
    greater than the other, they will also have the base greater than the base.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container24"></div> # **)

Lemma prop_24 : forall A B C D E F,
  congruent A B D E -> congruent A C D F -> lessThanAngles F D E C A B ->
  lessThan E F B C.
Proof. exact t18_18. Qed.

(** * Proposition 25
    If two triangles have the two sides equal to two sides respectively,
    but have the base greater than the base, they will also have the one of
    the angles contained by the equal straight lines greater than the other.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container25"></div> # **)

Lemma prop_25 : forall A B C D E F,
  A <> B -> A <> C ->
  congruent A B D E -> congruent A C D F -> lessThan E F B C ->
  lessThanAngles F D E C A B.
Proof. exact t18_19. Qed.

(** * Proposition 26
    If two triangles have the two angles equal to two angles respectively,
    and one side equal to one side, namely, either the side adjoining the
    equal angles, or that subtending one of the equal angles, they will also
    have the remaining sides equal to the remaining sides and the remaining
    angle to the remaining angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container26"></div> # **)

Lemma prop_26_1 : forall A B C D E F,
  ~ collinear A B C ->
  congruentAngles B A C E D F -> congruentAngles A B C D E F ->
  congruent A B D E ->
  congruent A C D F /\ congruent B C E F /\ congruentAngles A C B D F E.
Proof. exact l11_50_1. Qed.

Lemma prop_26_2 : forall A B C D E F,
  ~ collinear A B C ->
  congruentAngles B C A E F D -> congruentAngles A B C D E F ->
  congruent A B D E ->
  congruent A C D F /\ congruent B C E F /\ congruentAngles C A B F D E.
Proof. exact l11_50_2. Qed.

(** * Proposition 27
    If a straight line falling on two straight lines make the alternate
    angles equal to one another, the straight lines will be parallel to one
    another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container27"></div> # **)

Lemma prop_27 : forall A D E F,
  oppositeSides E F A D -> congruentAngles A E F D F E -> parallel E A F D.
Proof. intros A D E F; apply l12_21_b. Qed.

(** * Proposition 28
    If a straight line falling on two straight lines make the exterior angle
    equal to the interior and opposite angle on the same side, or the interior
    angles on the same side equal to two right angles, the straight lines will
    be parallel to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container28"></div> # **)

Lemma prop_28_1 : forall B D E G H,
  onRay E G H -> sameSide E G B D -> congruentAngles B G E D H E ->
  parallel G B H D.
Proof. intros B D E G H; apply l12_22_b. Qed.

Lemma prop_28_2 : forall A C G H P Q R,
  sameSide G H A C -> sumAngles A G H G H C P Q R -> betweenNonStrict P Q R ->
  parallel A G C H.
Proof.
intros A C G H P Q R HOS HSumA HBet.
assert (HNCol : ~ collinear G H C)
  by (apply one_side_not_col124 with A; assumption).
destruct (segment_construction C H C H) as [D [HBet1 HCong]].
assert (HHD : H <> D) by (intro; treat_equalities; Col).
apply par_comm, par_col_par with D; [intro; subst; apply HNCol; Col| |Col].
apply l12_21_b.
- apply l9_8_2 with C; [|Side].
  repeat split; [Col|intro; apply HNCol; ColR|exists H; split; Col].
- apply suppa2__conga123 with G H C.
  + apply bet_suma__suppa with P Q R; assumption.
  + split; [auto|exists C; split; [Between|]].
    apply conga_refl; intro; subst; apply HNCol; Col.
Qed.

End Book_1_part_2.

(** The following propositions are valid only in Euclidean geometry,
    except for Proposition 31, which is valid in neutral geometry.
*)

Section Book_1_part_3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** * Proposition 29
    A straight line falling on parallel straight lines makes the alternate
    angles equal to one another, the exterior angle equal to the interior and
    opposite angle, and the interior angles on the same side equal to two
    right angles.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container29"></div> # **)

Lemma prop_29_1 : forall A D G H,
  oppositeSides G H A D -> parallel G A H D -> congruentAngles A G H D H G.
Proof. intros A D G H; apply l12_21_a. Qed.

Lemma prop_29_2 : forall B D E G H,
  onRay E G H -> sameSide E G B D -> parallel G B H D ->
  congruentAngles B G E D H E.
Proof. intros B D E G H; apply l12_22_a. Qed.

Lemma prop_29_3 : forall A C G H P Q R,
  sameSide G H A C -> parallel A G H C -> sumAngles A G H G H C P Q R ->
  betweenNonStrict P Q R.
Proof.
intros A C G H P Q R HOS HPar.
apply suma_suppa__bet, alternate_interior__consecutive_interior; [|easy..].
unfold alternate_interior_angles_postulate; apply l12_21_a.
Qed.

(** * Proposition 30
    Straight lines parallel to the same straight line are also parallel to one
    another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container30"></div> # **)

Lemma prop_30 : forall A B C D E F,
  parallel A B C D -> parallel C D E F -> parallel A B E F.
Proof. exact par_trans. Qed.

End Book_1_part_3.

Section Book_1_part_4.

(** * Proposition 31
    Through a given point to draw a straight line parallel to a given straight
    line.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container31"></div> # **)

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma prop_31 : forall A B C, B <> C -> exists E, parallel B C A E.
Proof. intros A B C; apply parallel_existence1. Qed.

End Book_1_part_4.

Section Book_1_part_5.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** * Proposition 32
    In any triangle, if one of the sides be produced, the exterior angle is
    equal to the two interior and opposite angles, and the three interior
    angles of the triangle are equal to two right angles.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container32"></div> # **)

Lemma prop_32_1 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F -> betweenNonStrict D E F.
Proof.
apply alternate_interior__triangle.
unfold alternate_interior_angles_postulate; apply l12_21_a.
Qed.

Lemma prop_32_2 : forall A B C D,
  A <> B -> B <> C -> A <> C -> betweenNonStrict B C D -> C <> D ->
  sumAngles C A B A B C A C D.
Proof.
intros A B C D HAB HBC HAC HBet HCD.
destruct (ex_trisuma C A B) as [P [Q [R HTri]]]; [auto..|].
assert (HBet' : betweenNonStrict P Q R)
  by (apply (prop_32_1 C A B), HTri).
destruct HTri as [S [T [U [HSumA1 HSumA2]]]].
destruct (suma_distincts S T U B C A P Q R HSumA2)
  as [_ [_ [_ [_ [HPQ HQR]]]]].
apply conga3_suma__suma with C A B A B C S T U; [assumption|CongA..|].
assert (HCongA : congruentAngles B C D P Q R)
  by (apply conga_line; auto).
assert (HSumA' : sumAngles A C D B C A P Q R).
  {
  apply conga3_suma__suma with A C D B C A B C D; CongA.
  apply suma_sym, bet__suma; auto.
  }
apply sams2_suma2__conga123 with B C A P Q R;
[apply bet_suma__sams with P Q R; assumption..|assumption|assumption].
Qed.

(** * Proposition 33
    The straight lines joining at the extremities equal and parallel straight
    lines which are in the same directions are themselves also equal and
    parallel.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container33"></div> # **)

Lemma prop_33 : forall A B C D,
  oppositeSides B C A D -> parallel A B C D -> congruent A B C D ->
  congruent A C B D /\ parallel A C B D.
Proof.
intros A B C D HTS HPar HCong.
assert (HNCol : ~ collinear A B C) by (destruct HTS as [HNCol _]; Col).
assert (HPara : parallelogram B A C D)
  by (apply plgs__plg, plgs_char; split; [|split]; [assumption|Par|Cong]).
destruct (plg_cong B A C D HPara) as [_ HCong'].
destruct (plg_par B A C D) as [_ HPar'];
[intro; subst; apply HNCol; Col..|assumption|split; [Cong|Par]].
Qed.

(** * Proposition 34
    In parallelogrammic areas the opposite sides and angles are equal to one
    another, and the diameter bisects the areas.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container34"></div> # **)

Lemma prop_34_1 : forall A B D C,
  A <> B /\ A <> D /\ B <> D -> parallelogram A B D C ->
  (congruentAngles A B D D C A /\ congruentAngles B D C C A B) /\
  (congruent A B D C /\ congruent A C B D).
Proof.
intros A B D C HDiff HPara; split; [apply plg_conga|apply plg_cong]; easy.
Qed.

(** * Proposition 35
    Parallelograms which are on the same base and in the same parallels are
    equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container35"></div> # **)

(** * Proposition 36
    Parallelograms which are on equal bases and in the same parallels are
    equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container36"></div> # **)

(** * Proposition 37
    Triangles which are on the same base and in the same parallels are equal
    to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container37"></div> # **)

(** * Proposition 38
    Triangles which are on equal bases and in the same parallels are equal to
    one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container38"></div> # **)

(** * Proposition 39
    Equal triangles which are on the same base and on the same side are also
    in the same parallels.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container39"></div> # **)

(** * Proposition 40
    Equal triangles which are on equal bases and on the same side are also in
    the same parallels.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container40"></div> # **)

(** * Proposition 41
    If a parallelogram have the same base with a triangle and be in the same
    parallels, the parallelogram is double of the triangle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container41"></div> # **)

(** * Proposition 42
    To construct, in a given rectilineal angle, a parallelogram equal to a
    given triangle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container42"></div> # **)

(** * Proposition 43
    In any parallelogram the complements of the parallelograms about the
    diameter are equal to one another.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container43"></div> # **)

(** * Proposition 44
    To a given straight line to apply, in a given rectilineal angle, a
    parallelogram equal to a given triangle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container44"></div> # **)

(** * Proposition 45
    To construct, in a given rectilineal angle, a parallelogram equal to a
    given rectilineal figure.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container45"></div> # **)

(** * Proposition 46
    On a given straight line to describe a square.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container46"></div> # **)

Lemma prop_46 : forall A B, A <> B -> exists E D, square A B E D.
Proof. exact exists_square. Qed.

(** * Proposition 47
    In right-angled triangles the square on the side subtending the right
    angle is equal to the squares on the sides containing the right angle.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container47"></div> # **)

(** This is the Pythagoras theorem.
    Pythagoras is tied to the parallel postulate, in the sense that we need
    the parallel postulate to express it. Here, we have a statement based on
    the geometric definition of addition and multiplication as predicates.
*)

Lemma prop_47 : forall O E E' A B C AC BC AB AC2 BC2 AB2,
  O <> E -> rightAngle B A C ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' B C BC ->
  Prod O E E' AC AC AC2 -> Prod O E E' BC BC BC2 -> Prod O E E' AB AB AB2 ->
  Sum O E E' AB2 AC2 BC2.
Proof.
intros O E E' A B C AC BC AB AC2 BC2 AB2 HOE HPer HL1 HL2 HL3 HP1 HP2 HP3.
apply pythagoras with B C A AB AC BC; try assumption;
apply length_sym; assumption.
Qed.

(** * Proposition 48
    If in a triangle the square on one of the sides be equal to the squares on
    the remaining two sides of the triangle, the angle contained by the
    remaining two sides of the triangle is right.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container48"></div> # **)

End Book_1_part_5.