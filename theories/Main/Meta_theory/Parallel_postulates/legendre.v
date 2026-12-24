Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Axioms.parallel_postulates.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.SPP_ID.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.TCP_tarski.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.alternate_interior_angles_proclus.
Require Export GeoCoq.Main.Meta_theory.Continuity.angle_archimedes.
Require Export GeoCoq.Main.Meta_theory.Continuity.archimedes.
Require Export GeoCoq.Main.Meta_theory.Continuity.aristotle.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.euclid_5_original_euclid.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.existential_triangle_rah.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.par_perp_perp_TCP.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.playfair_alternate_interior_angles.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.playfair_bis_playfair.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.playfair_universal_posidonius_postulate.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.proclus_SPP.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.rah_triangle.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.tarski_euclid.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.triangle_playfair_bis.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.triangle_existential_triangle.
Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.universal_posidonius_postulate_par_perp_perp.
Require Export GeoCoq.Main.Annexes.defect.

Section Legendre.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Theorem stronger_legendre_s_first_theorem :
  aristotle_s_axiom ->
  forall A B C D E F,
    sumAngles C A B A B C D E F ->
    sumAnglesLessThanStraightAngle D E F B C A.
Proof.
intros ari A B C D E F.
apply (t22_20 (aristotle__obtuse_case_elimination ari)).
Qed.

Theorem legendre_s_first_theorem :
  archimedes_axiom ->
  forall A B C D E F,
    sumAngles C A B A B C D E F ->
    sumAnglesLessThanStraightAngle D E F B C A.
Proof.
intros archi A B C D E F.
apply (t22_20 (archi__obtuse_case_elimination archi)).
Qed.

Theorem legendre_s_second_theorem :
  postulate_of_existence_of_a_triangle_whose_angles_sum_to_two_rights ->
  triangle_postulate.
Proof.
intro HE; exact (rah__triangle (existential_triangle__rah HE)).
Qed.

Lemma legendre_s_third_theorem_aux :
  aristotle_s_axiom ->
  triangle_postulate ->
  euclid_s_parallel_postulate.
Proof.
intros HA HT.
apply aristotle__greenberg in HA.
apply triangle__playfair_bis in HT; trivial.
apply playfair_bis__playfair in HT.
apply euclid_5__original_euclid, tarski_s_euclid_implies_euclid_5.
apply triangle_circumscription_implies_tarski_s_euclid.
apply inter_dec_plus_par_perp_perp_imply_triangle_circumscription.
- apply strong_parallel_postulate_implies_inter_dec.
  apply proclus_s_postulate_implies_strong_parallel_postulate.
  apply alternate_interior__proclus; trivial.
  apply playfair__alternate_interior, HT.
- apply universal_posidonius_postulate__perpendicular_transversal_postulate.
  apply playfair__universal_posidonius_postulate, HT.
Qed.

Theorem legendre_s_third_theorem :
  archimedes_axiom ->
  triangle_postulate ->
  euclid_s_parallel_postulate.
Proof.
intros HA HT; apply legendre_s_third_theorem_aux; [apply t22_24|]; assumption.
Qed.

Lemma legendre_aux :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C D B1 C1 P Q R S T U V W X,
    ~ collinear A B C -> congruentAngles A C B C B D ->
    congruent A C B D -> oppositeSides B C A D -> onRay A B B1 ->
    onRay A C C1 -> betweenNonStrict B1 D C1 ->
    sumAnglesDefect A B C P Q R -> sumAnglesDefect A B1 C1 S T U ->
    sumAngles P Q R P Q R V W X ->
    sumAnglesLessThanStraightAngle P Q R P Q R /\ lessEqualAngles V W X S T U.
Proof.
intros noah A B C D B1 C1 P Q R S T U V W X HNCol HConga HCong HTS HOutB HOutC
       HBet HDef HDef1 HSuma.
destruct (l11_49 A C B D B C) as [_ [HConga1 HConga2]];
[CongA|Cong..|assert_diffs; auto|].
assert (HPar : parallelNonReflexive A C B D).
  {
  apply par_not_col_strict with B; Col.
  apply par_left_comm, l12_21_b; Side; CongA.
  }
assert (HPar' : parallelNonReflexive A B C D).
  {
  apply par_not_col_strict with C; Col.
  apply par_left_comm, l12_21_b; Side; CongA.
  }
pose proof (par_strict_not_col_3 _ _ _ _ HPar') as HNCol3.
pose proof (par_strict_not_col_4 _ _ _ _ HPar') as HNCol4.
assert (HB : oppositeSides B D B1 C1 /\ betweenNonStrict A B B1).
  {
  apply par_strict_symmetry, (par_strict_col_par_strict B D A C C1) in HPar;
  [|assert_diffs; auto|Col].
  assert (HNCol' := par_strict_not_col_4 B D A C1 HPar).
  assert (HBB1 : B <> B1) by (intro; subst B1; apply HNCol'; Col).
  assert (HNCol5 : ~ collinear B1 B D) by (intro; apply HNCol4; ColR).
  assert (oppositeSides B D B1 C1) by (repeat split; Col; exists D; Col).
  split; [easy|apply col_two_sides_bet with D; Col; apply l9_8_2 with C1; Side].
  }
destruct HB as [HTS1 HBetB].
assert (HC : ~ collinear C D B1 /\ C <> C1 /\ betweenNonStrict A C C1).
  {
  apply par_strict_symmetry, (par_strict_col_par_strict C D A B B1) in HPar';
  [|assert_diffs; auto|Col].
  assert (HNCol' := par_strict_not_col_4 C D A B1 HPar').
  assert (HCC1 : C <> C1) by (intro; subst C1; apply HNCol'; Col).
  split; [|split]; [easy..|apply col_two_sides_bet with D; Col].
  apply l9_8_2 with B1; Side.
  repeat split; Col; [intro; apply HNCol3; ColR|exists D; Col].
  }
destruct HC as [HNCol6 [HCC1 HBetC]].
assert (HTS2 : oppositeSides B D C B1).
  {
  apply l9_8_2 with C1; Side.
  apply one_side_symmetry, l12_6, par_strict_col_par_strict with A; Col; Par.
  }
assert (HTS3 : oppositeSides C B1 B D).
  {
  apply l9_31; [|assert_diffs].
  - apply l9_17 with C1; trivial.
    exists A; repeat split; Col; try (intro; apply HNCol; ColR);
    [exists B|exists C]; split; Col; Between.
  - apply one_side_symmetry, l12_6, par_strict_col_par_strict with A; Col; Par.
  }
destruct (ts2__ex_bet2 B C D B1 HTS2 HTS3) as [Z [HZ1 HZ2]].
assert (HAB1 : A <> B1) by (assert_diffs; auto).
destruct (ex_defect A B1 C) as [G [H [I HDef2]]]; [assert_diffs; auto..|].
destruct (ex_defect B1 C C1) as [J [K [L HDef3]]]; [assert_diffs; auto..|].
destruct (ex_defect C B B1) as [M [N [O HDef4]]]; [assert_diffs; auto..|].
destruct (ex_defect B1 C D) as [A' [B' [C' HDef5]]]; [assert_diffs; auto..|].
destruct (ex_defect C D C1) as [D' [E' [F' HDef6]]]; [assert_diffs; auto..|].
destruct (ex_defect B1 B D) as [M' [N' [O' HDef7]]]; [assert_diffs; auto..|].
assert (Hd := defect_distincts A B1 C G H I HDef2).
assert (Hd2 := defect_distincts C B B1 M N O HDef4).
assert (Hd3 := defect_distincts B1 C D A' B' C' HDef5).
destruct (ex_suma G H I A' B' C') as [G' [H' [I' HSuma1]]]; [spliter; auto..|].
destruct (ex_suma M N O A' B' C') as [J' [K' [L' HSuma2]]]; [spliter; auto..|].
destruct (t22_16_1bis noah A B1 C1 C G H I J K L S T U) as [HIsi3 HSuma3]; auto.
destruct (t22_16_1bis noah B1 C C1 D A' B' C' D' E' F' J K L) as [HIsi4 HSuma4];
auto; destruct (t22_16_1bis noah A C B1 B P Q R M N O G H I) as [HIsi5 HSuma5];
auto; [apply defect_perm_132, HDef|apply defect_perm_132, HDef2|].
assert (HIsi1 : sumAnglesLessThanStraightAngle G H I A' B' C').
  {
  apply sams_lea2__sams with G H I J K L; [assert_diffs; Lea..|].
  apply sams_suma__lea123789 with D' E' F'; trivial.
  }
assert (HIsi2 : sumAnglesLessThanStraightAngle M N O A' B' C').
  {
  apply sams_lea2__sams with G H I A' B' C'; [Lea| |assert_diffs; Lea].
  apply sams_suma__lea456789 with P Q R; trivial.
  }
assert (HIsi6 : sumAnglesLessThanStraightAngle P Q R J' K' L')
  by (apply sams_assoc_1 with M N O A' B' C' G H I; trivial).
assert (HD: sumAnglesProper P Q R M' N' O' J' K' L').
  {
  eapply (t22_16_2 noah C B B1 D); eauto; [|apply defect_perm_231, HDef5|].
  - apply defect_perm_231, (conga3_defect__defect A B C _ _ _ _ _ _ HDef).
    split; [|split]; CongA.
  - split; easy.
  }
destruct HD as [HIsi8 HSuma8].
assert (HLea : lessEqualAngles P Q R J' K' L')
  by (apply sams_suma__lea123789 with M' N' O'; trivial).
split; [apply sams_lea2__sams with P Q R J' K' L'; assert_diffs; Lea|].
apply lea_trans with G' H' I'.
- apply sams_lea456_suma2__lea with P Q R P Q R J' K' L'; trivial.
  apply suma_assoc_1 with M N O A' B' C' G H I; trivial.
- apply sams_suma__lea123789 with D' E' F';
  [apply suma_assoc_2 with G H I A' B' C' J K L
  |apply sams_assoc_2 with G H I A' B' C' J K L]; trivial.
Qed.

Lemma legendre_aux1 : forall A B C B' C',
  ~ collinear A B C -> onRay A B B' -> onRay A C C' ->
  exists D', insideAngle D' B A C /\ congruentAngles A C' B' C' B' D' /\
             congruent A C' B' D' /\ oppositeSides B' C' A D'.
Proof.
intros A B C B' C' HNCol HOutB HOutC.
assert_diffs.
assert (HNCol' : ~ collinear A B' C') by (intro; apply HNCol; ColR).
destruct (midpoint_existence B' C') as [M HM].
destruct (symmetric_point_construction A M) as [D' HD].
assert (HNCol1 : ~ collinear A M B') by (intro; apply HNCol'; ColR).
assert (HNCol2 : ~ collinear D' B' C') by (intro; apply HNCol'; ColR).
exists D'.
assert_diffs; destruct HM as [HBM HCM]; destruct HD as [HBD HCD]; split.
- apply l11_25 with D' B' C'; try (apply out_trivial); auto.
  repeat split; auto.
  exists M; split; trivial.
  right; apply bet_out; auto.
- destruct (l11_49 A M C' D' M B') as [HCong1 [HConga1 HConga2]]; Cong;
  [apply l11_14; Between|].
  split; [apply (l11_10 A C' M M B' D'); Out; CongA|].
  split; Cong.
  repeat split; Col.
  exists M; split; Col.
Qed.

Lemma legendre_aux2 :
  ~ hypothesis_of_obtuse_saccheri_quadrilaterals ->
  forall A B C,
    ~ collinear A B C -> acute B A C ->
    (forall T,
       insideAngle T B A C ->
       exists X Y : Tpoint, onRay A B X /\ onRay A C Y /\
                            betweenNonStrict X T Y) ->
    forall P Q R S T U,
      sumAnglesDefect A B C P Q R -> GradAExp P Q R S T U ->
      exists B' C' P' Q' R',
        (onRay A B B' /\ onRay A C C' /\
         sumAnglesDefect A B' C' P' Q' R' /\ lessEqualAngles S T U P' Q' R').
Proof.
intros noah A B C HNCol HAcute legendre P Q R S T U HDef.
induction 1; rename A0 into P; rename B0 into Q; rename C0 into R.
- exists B, C, P, Q, R; assert_diffs.
  repeat (split; [Out|]); Lea.
- rename D into S; rename E into T; rename F into U.
  destruct IHGradAExp as [B' [C' [P' [Q' [R' [HOutB [HOutC [HDef' HLea]]]]]]]];
  trivial.
  destruct (legendre_aux1 A B C B' C') as [D' [HInangle [HConga [HCong HTS]]]];
  trivial.
  assert (HNCol' : ~ collinear A B' C') by (destruct HTS; Col).
  destruct (legendre D' HInangle) as [B'' [C'' [HOutB' [HOutC' HBet]]]].
  assert (Hd := defect_distincts A B' C' P' Q' R' HDef'); spliter; assert_diffs.
  destruct (ex_defect A B'' C'') as [P'' [Q'' [R'' HDef'']]]; auto;
  [intro; subst; apply HNCol; ColR|].
  exists B'', C'', P'', Q'', R''.
  repeat (split; trivial).
  destruct (ex_suma P' Q' R' P' Q' R') as [V [W [X HSuma1]]]; auto.
  destruct (legendre_aux noah A B' C' D' B'' C'' P' Q' R' P'' Q'' R'' V W X)
    as [HIsi1 HLea1]; trivial;
  [apply l6_7 with B; Out|apply l6_7 with C; Out|].
  apply lea_trans with V W X; trivial.
  apply sams_lea2_suma2__lea with S T U S T U P' Q' R' P' Q' R'; trivial.
Qed.

Lemma legendre_s_fourth_theorem_aux :
  archimedes_axiom ->
  legendre_s_parallel_postulate ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros archi legendre.
destruct legendre as [B [A [C [HNCol [HAcute legendre]]]]].
assert_diffs.
destruct (ex_defect A B C) as [P [Q [R HDef]]]; auto.
destruct (col_dec P Q R) as [HCol|HNCol1].
- apply archi__obtuse_case_elimination in archi.
  apply (defect_ncol_out__rah A B C P Q R); Col.
  apply not_bet_out; Col.
  intro HBet.
  apply HNCol.
  apply defect_perm_213 in HDef.
  destruct HDef as [D [E [F [[G [H [I [HSuma1 HSuma2]]]] HSuppa]]]].
  apply out_col, l6_6, out_lea__out with D E F.
    apply (bet_suppa__out P Q R); [|apply suppa_sym]; assumption.
  apply sams_suma__lea456789 with G H I; trivial.
  apply (t22_20 archi); trivial.
- destruct (archi__gradaexp_destruction archi P Q R HNCol1)
    as [S [T [U [HGAE HObtuse]]]].
  apply archi__obtuse_case_elimination in archi.
  apply not_col_permutation_4 in HNCol.
  destruct (legendre_aux2 archi A B C HNCol HAcute legendre P Q R S T U HDef
                          HGAE)
    as [B' [C' HInter]].
  destruct HInter as [P' [Q' [R' [HOutB [HOutC [HDef' HLea]]]]]].
  apply (lea_obtuse_obtuse P' Q' R'), obtuse__nsams in HObtuse; auto.
  exfalso.
  apply HObtuse.
  destruct (legendre_aux1 A B C B' C')
    as [D' [HInangle [HConga [HCong HTS]]]]; trivial.
  assert (HNCol' : ~ collinear A B' C') by (destruct HTS; Col).
  destruct (legendre D' HInangle) as [B'' [C'' [HOutB' [HOutC' HBet]]]].
  assert_diffs.
  destruct (ex_defect A B'' C'') as [S' [T' [U' HDef'']]]; auto;
  [intro; subst; apply HNCol; ColR|].
  destruct (ex_suma P' Q' R' P' Q' R') as [V [W [X HSuma]]]; auto.
  destruct (legendre_aux archi A B' C' D' B'' C'' P' Q' R' S' T' U' V W X);
  trivial;
  [apply l6_7 with B|apply l6_7 with C]; Out.
Qed.

Theorem legendre_s_fourth_theorem :
  archimedes_axiom ->
  legendre_s_parallel_postulate ->
  postulate_of_existence_of_a_triangle_whose_angles_sum_to_two_rights.
Proof.
intros HA HL.
apply triangle__existential_triangle, rah__triangle.
apply legendre_s_fourth_theorem_aux; assumption.
Qed.

End Legendre.
