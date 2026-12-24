Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.
Require Import GeoCoq.Main.Annexes.saccheri.

Section similar_rah.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** This is an adaptation of the proof of Martin's Theorem 23.6.
    It is more complicated because Martin uses the properties of the defect
    of a triangle, which are difficult to handle in our formalization. *)

Lemma similar__rah_aux : forall A B C D E F,
  ~ collinear A B C -> similarTriangles A B C D E F ->
  lessEqualAngles B C A A B C -> lessThan D E A B ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intros A B C D E F HNCol [HCongaB [HCongaC HCongaA]] Hlea Hlt.
destruct (conga_distinct A B C D E F HCongaB) as [_ [HAB [HCB [HDE HFE]]]].
destruct (conga_distinct C A B F D E HCongaA) as [_ [HCA [_ [HFD _]]]].
destruct (segment_construction_3 A B D E) as [G [HOut1 HCong1]]; [auto..|].
destruct (segment_construction_3 A C D F) as [H [HOut2 HCong2]]; [auto..|].
apply (cong2_lt__lt _ _ _ _ A G A B) in Hlt; [|Cong|Cong].
assert (HBet1 : betweenNonStrict A G B)
  by (apply l6_13_1; Le; apply l6_6; assumption).
assert (HBG : B <> G) by (intro; subst; destruct Hlt; Cong).
assert (HCongaA' : congruentAngles C A B H A G)
  by (apply out2__conga; apply l6_6; assumption).
destruct (l11_49 F D E H A G) as [_ [HConga1 HConga2]];
[apply (conga_trans _ _ _ C A B); CongA|Cong|Cong|assumption|].
apply (conga_trans _ _ _ _ _ _ A G H) in HCongaB; [|assumption].
apply (conga_trans _ _ _ _ _ _ G H A) in HCongaC; [|CongA].
clear dependent D; clear dependent E; clear dependent F.
rename HCongaA' into HCongaA.
assert (HNCol1 : ~ collinear A G H) by (apply (ncol_conga_ncol A B C); auto).
assert (HNCol2 : ~ collinear B G H) by (intro; apply HNCol1; ColR).
assert (HPars : parallelNonReflexive G H B C).
  {
  apply (par_not_col_strict _ _ _ _ B); Col.
  apply par_symmetry, (l12_22_b _ _ _ _ A); CongA.
  apply out_one_side; auto.
  }
assert (HNCol3 : ~ collinear G H C)
  by (apply (par_strict_not_col_4 _ _ B); auto).
assert (HNCol4 : ~ collinear B C G)
  by (apply (par_strict_not_col_3 _ H); auto).
assert (HNCol5 : ~ collinear H B C)
  by (apply (par_strict_not_col_2 G); auto).
assert (HHB : H <> B) by (intro; subst; apply HNCol5; Col).
assert (HHC : H <> C) by (intro; subst; apply HNCol5; Col).
assert (HCG : C <> G) by (intro; subst; apply HNCol4; Col).
assert (HGH : G <> H) by (intro; subst; apply HNCol1; Col).
assert (HAG : A <> G) by (intro; subst; apply HNCol1; Col).
assert (HAH : A <> H) by (intro; subst; apply HNCol1; Col).
assert (HOut3 : onRay C H A).
  {
  apply (col_one_side_out _ B); [Col|].
  apply invert_one_side, (one_side_transitivity _ _ _ G); [apply l12_6; Par|].
  apply out_one_side; [Col|apply bet_out; Between].
  }
assert (HBet2 : betweenNonStrict A H C)
  by (apply out2__bet; apply l6_6; assumption).
assert (HIsi1 : sumAnglesLessThanStraightAngle B G H H C B).
  {
  apply (sams_chara _ _ _ _ _ _ A); Between.
  apply (l11_30 B C A A B C); auto; apply conga_right_comm; auto.
  apply out2__conga; [apply out_trivial|]; auto.
  }
assert (HCongaG : congruentAngles A G H G B C)
  by (apply (l11_10 A G H A B C); try (apply out_trivial); CongA;
      apply bet_out; Between).
assert (HCongaH : congruentAngles G H A B C H)
  by (apply (l11_10 G H A B C A); try (apply out_trivial); CongA).
assert (HIsi2 : sumAnglesLessThanStraightAngle B G H C B G)
  by (apply (conga2_sams__sams B G H H G A); CongA; SumA).
assert (HIsi3 : sumAnglesLessThanStraightAngle C H G B C H)
  by (apply (conga2_sams__sams C H G G H A); CongA; SumA).
destruct (ex_suma B C G C G B) as [I [J [K HSumA1]]]; [auto..|].
destruct (ex_suma H C G C G H) as [L [M [N HSumA2]]]; [auto..|].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSumA1)
  as [_ [_ [_ [_ [HIJ HJK]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSumA2)
  as [_ [_ [_ [_ [HLM HMN]]]]].
destruct (ex_suma I J K G B C) as [O [P [Q HSumA3]]]; [auto..|].
destruct (ex_suma L M N G H C) as [R [S [T HSumA4]]]; [auto..|].
destruct (ex_suma I J K L M N) as [U [V [W HSumA5]]]; [auto..|].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSumA3)
  as [_ [_ [_ [_ [HOP HPQ]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSumA4)
  as [_ [_ [_ [_ [HRS HST]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSumA5)
  as [_ [_ [_ [_ [HUV HVW]]]]].
assert (HInter : sumAnglesLessThanStraightAngle I J K L M N /\
                 sumAngles H G B B C H U V W).
  {
  assert (HTS : oppositeSides G C B H).
    {
    apply invert_two_sides, l9_31; [Side|].
    apply (col_one_side _ A); [Col|auto|].
    apply invert_one_side, out_one_side; [Col|apply l6_6; assumption].
    }
  assert (HIsi4 : sumAnglesLessThanStraightAngle H G B B C G).
    {
    apply (sams_lea2__sams _ _ _ _ _ _ H G B B C H);
    try (apply lea_refl); SumA.
    apply inangle__lea, os_ts__inangle; Side.
    }
  destruct (ex_suma B C G H G B) as [X [Y [Z HSumA6]]]; [auto..|].
  assert (HSumA7 : sumAngles B G C C G H H G B) by SumA.
  assert (HIsi5 : sumAnglesLessThanStraightAngle B G C C G H).
    {
    apply os_ts__sams; [assumption|].
    apply (col_one_side _ A); [Col|auto|].
    apply invert_one_side, out_one_side; Col.
    }
  assert (HIsi6 : sumAnglesLessThanStraightAngle I J K C G H)
    by (apply (sams_assoc B C G C G B _ _ _ _ _ _ H G B); SumA).
  assert (HSumA8 : sumAngles I J K C G H X Y Z)
    by (apply (suma_assoc B C G C G B _ _ _ _ _ _ _ _ _ H G B); SumA).
  assert (HIsi7 : sumAnglesLessThanStraightAngle B C G H C G)
    by (apply sams_right_comm, os_ts__sams; Side).
  assert (HSumA9 : sumAngles B C G H C G H C B) by SumA.
  split.
  - assert (HIsi8 : sumAnglesLessThanStraightAngle X Y Z H C G)
      by (apply (sams_assoc H G B B C G _ _ _ _ _ _ H C B); SumA).
    apply (sams_assoc _ _ _ C G H H C G X Y Z); SumA.
  - assert (HSumA10 : sumAngles X Y Z H C G U V W)
      by (apply (suma_assoc I J K C G H _ _ _ _ _ _ _ _ _ L M N); SumA).
    apply (suma_assoc _ _ _ B C G H C G _ _ _ X Y Z); SumA.
  }
destruct HInter as [HIsi4 HSumA6].
destruct saccheri_s_three_hypotheses as [aah|[|oah]]; [exfalso| |exfalso].
- apply (nlta U V W).
  apply (sams_lta2_suma2__lta I J K L M N _ _ _ H G B B C H); SumA.
  + destruct (t22_14__sams_nbet aah C G B I J K O P Q) as [HIsi HNBet]; Col.
    apply (sams_lea_lta789_suma2__lta123 _ _ _ G B C O P Q _ _ _ G B C A G B);
    Lea.
    * split; Lea; intro; apply HNBet; apply (bet_conga__bet A G B); CongA.
    * apply (conga3_suma__suma B G H H G A A G B); CongA; SumA.
  + destruct (t22_14__sams_nbet aah C G H L M N R S T) as [HIsi HNBet]; Col.
    apply (sams_lea_lta789_suma2__lta123 _ _ _ G H C R S T _ _ _ G H C A H C);
    Lea.
    * split; Lea; intro; apply HNBet; apply (bet_conga__bet A H C); CongA.
    * apply (conga3_suma__suma A H G G H C A H C); CongA; SumA.
- auto.
- apply (nlta U V W).
  apply (sams_lta2_suma2__lta H G B B C H _ _ _ I J K L M N); SumA;
  apply nlea__lta; auto; intro.
  + apply (t22_14__nsams oah C G B I J K); Col.
    apply (sams_lea2__sams _ _ _ _ _ _ H G B G B C); Lea; SumA.
  + apply (t22_14__nsams oah C G H L M N); Col.
    apply (sams_lea2__sams _ _ _ _ _ _ B C H G H C); Lea; SumA.
Qed.

Lemma similar__rah :
  postulate_of_existence_of_similar_triangles ->
  postulate_of_right_saccheri_quadrilaterals.
Proof.
intro similar.
destruct similar as [A [B [C [D [E [F [HNCol [HNCong HSim]]]]]]]].
assert (HSim' : similarTriangles A B C D E F) by exact HSim.
destruct HSim as [HCongaB [HCongaC HCongaA]].
assert_diffs.
destruct (lea_total B C A A B C) as [HLea|HLea]; auto;
[destruct (le_cases D E A B) as [HLe|HLe]
|destruct (le_cases D F A C) as [HLe|HLe]].
- apply (similar__rah_aux A B C D E F); auto.
  split; Cong.
- apply (similar__rah_aux D E F A B C);
  [|apply similar_sym; assumption|..]; CongA;
  [apply (ncol_conga_ncol A B C); auto
  |apply (l11_30 B C A A B C); auto
  |split; auto].
- apply (similar__rah_aux A C B D F E);
  [|apply similar_perm_132; assumption|..]; Col; CongA;
  [apply lea_comm; trivial|].
  split; auto; intro; destruct (l11_50_1 A C B D F E); Col; CongA; Cong.
- apply (similar__rah_aux D F E A C B);
  [|apply similar_sym, similar_perm_132; assumption|..]; CongA;
  [apply (ncol_conga_ncol A C B); Col; CongA
  |apply (l11_30 A B C B C A); CongA|].
  split; auto; intro; destruct (l11_50_1 A C B D F E); Col; CongA; Cong.
Qed.

End similar_rah.
