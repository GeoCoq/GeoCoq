Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.parallel.
Require Import GeoCoq.Main.Meta_theory.Continuity.archimedes.
Require Import GeoCoq.Main.Annexes.suma.

(** This development is inspired by the proof of Lemma 35.1 in Geometry:
    Euclid and Beyond, by Robin Hartshorne *)

Section Archimedes_for_angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma grada_distincts : forall A B C D E F,
  GradA A B C D E F ->
  A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros A B C D E F HGA.
induction HGA as [A B C D E F HCongA|A B C D E F G H I HGA IH HIsi HSumA].
- apply conga_distinct, HCongA.
- destruct (suma_distincts D E F A B C G H I HSumA)
    as [_ [_ [HAB [HBC [HGH HHI]]]]].
  repeat split; auto.
Qed.

Lemma conga2_grada__grada : forall A B C D E F A' B' C' D' E' F',
  GradA A B C D E F ->
  congruentAngles A B C A' B' C' -> congruentAngles D E F D' E' F' ->
  GradA A' B' C' D' E' F'.
Proof.
intros A B C D E F A' B' C' D' E' F' HGA; revert A' B' C' D' E' F'.
induction HGA as [A B C D E F HCongA|A B C D E F G H I HGA IH HIsi HSumA];
intros A' B' C' D' E' F' HCongA1 HCongA2.
- apply grada_init, conga_trans with D E F; [|assumption].
  apply conga_trans with A B C; CongA.
- destruct (sams_distincts D E F A B C HIsi) as [HDE [HEF [HAB HBC]]].
  apply grada_stab with D E F.
  + apply (IH A' B' C' D E F); CongA.
  + apply (conga2_sams__sams D E F A B C); CongA.
  + apply (conga3_suma__suma D E F A B C G H I); CongA.
Qed.

Lemma grada__lea : forall A B C D E F,
  GradA A B C D E F -> lessEqualAngles A B C D E F.
Proof.
intros A B C D E F HGA.
induction HGA as [A B C D E F HCongA|A B C D E F G H I HGA IH HIsi HSumA];
[Lea|].
apply lea_trans with D E F; [assumption|].
apply sams_suma__lea123789 with A B C; assumption.
Qed.

Lemma grada_out__out : forall A B C D E F,
  onRay E D F -> GradA A B C D E F ->
  onRay B A C.
Proof.
intros A B C D E F HOut HGA.
apply out_lea__out with D E F; [assumption|apply grada__lea, HGA].
Qed.

Lemma grada2_sams_suma__grada : forall A B C D E F G H I K L M,
  GradA A B C D E F -> GradA A B C G H I ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles D E F G H I K L M ->
  GradA A B C K L M.
Proof.
intros A B C D E F G H I K L M HGA1 HGA2 HIsi; revert K L M.
induction HGA2 as [A B C G H I HCongA
                  |A B C G H I G' H' I' HGA2 IH HIsi1 HSumA1];
intros K L M HSumA.
- destruct (suma_distincts D E F G H I K L M HSumA)
    as [HDE [HEF [HGH [HHI [HKL HLM]]]]].
  apply grada_stab with D E F; [assumption|..].
  + apply (conga2_sams__sams D E F G H I); CongA.
  + apply (conga3_suma__suma D E F G H I K L M); CongA.
- destruct (sams_distincts G H I A B C HIsi1) as [HGH [HHI [HAB HBC]]].
  destruct (sams_distincts D E F G' H' I' HIsi) as [HDE [HEF _]].
  destruct (ex_suma D E F G H I) as [K' [L' [M' HSumA2]]]; auto.
  assert (HIsi2 : sumAnglesLessThanStraightAngle D E F G H I).
    {
    apply sams_lea2__sams with D E F G' H' I'; [assumption|Lea|].
    apply sams_suma__lea123789 with A B C; assumption.
    }
  apply grada_stab with K' L' M'.
  + apply IH; assumption.
  + apply sams_assoc_2 with D E F G H I G' H' I'; assumption.
  + apply suma_assoc_2 with D E F G H I G' H' I'; assumption.
Qed.

Lemma gradaexp__grada : forall A B C D E F,
  GradAExp A B C D E F -> GradA A B C D E F.
Proof.
intros A B C D E F HGAE.
induction HGAE as [A B C D E F HCongA|A B C D E F G H I HGAE IH HIsi HSumA].
- apply grada_init, HCongA.
- apply grada2_sams_suma__grada with D E F D E F; assumption.
Qed.

Lemma acute_archi_aux : forall O A B C D E,
  rightAngle O A B -> O <> A -> B <> A -> D <> E ->
  betweenNonStrict A C D -> betweenNonStrict C D E -> betweenNonStrict D E B ->
  congruentAngles C O D D O E ->
  lessThan C D D E.
Proof.
intros O A B C D E HPer HOA HBA HDE HBet1 HBet2 HBet3 HCongA.
destruct (eq_dec_points C D) as [|HCD]; [subst D; apply lt1123; assumption|].
assert (HNCol1 : ~ collinear O A B) by (apply per_not_col; auto).
assert (HAD : A <> D) by (intro; treat_equalities; auto).
assert (HNCol2 : ~ collinear O A D) by (intro; apply HNCol1; ColR).
assert (HOD : O <> D) by (intro; subst; apply HNCol2; Col).
destruct (angle_construction_1 A D O O D E) as [P [HCongA1 HOS]];
[intro; apply HNCol2; Col|intro; apply HNCol2; ColR|].
assert (HAcute : acute A D O)
  by (apply l11_43_aux; [assumption|auto|]; left;
      apply l8_2, per_col with B; [auto|assumption|ColR]).
assert (HF : insideAngle P O D E).
  {
  apply lea_in_angle; [|Side].
  apply (l11_30 A D O E D O); [|assumption|CongA].
  destruct (acute_chara A D O E) as [HLta _]; [eBetween|assumption|].
  apply lta__lea, HLta, HAcute.
  }
destruct HF as [_ [_ [HDP [F [HBet4 [Heq|HOut]]]]]];
[exfalso; subst F; apply HNCol2; ColR|].
assert (HCongA2 : congruentAngles A D O O D F)
  by (apply (l11_10 A D O O D P); try apply out_trivial; auto).
assert (HCongA3 : congruentAngles O D C A D O).
  {
  apply conga_left_comm, out2__conga; [|apply out_trivial; auto].
  apply l6_6, bet_out; Between.
  }
clear dependent P.
assert (HNCol3 : ~ collinear O D F)
  by (apply (ncol_conga_ncol A D O); Col).
assert (HCongA4 : congruentAngles D O C D O F).
  {
  destruct (conga_distinct C O D D O E HCongA) as [_ [HCO [_ [_ HEO]]]].
  apply (l11_10 D O C D O E); [CongA|apply out_trivial; auto..|].
  apply bet_out; [intro; subst; apply HNCol3; Col|assumption].
  }
destruct (l11_50_1 O D C O D F) as [HCong1 [HCong2 HCongA5]];
[intro; apply HNCol2; ColR|assumption|
 apply conga_trans with A D O; assumption|Cong|].
apply (cong2_lt__lt D F D E); [|Cong|Cong].
assert (HNCol4 : ~ collinear E D F).
  {
  intro HCol; destruct (eq_dec_points E F) as [|HEF]; [|apply HNCol3; ColR].
  subst F; apply (acute_not_per A D O); [assumption|].
  apply l8_2, per_col with C; [auto| |Col].
  exists E; repeat split; Cong.
  }
apply l11_44_2_b, lta_trans with F D O.
- destruct (l11_41 D E O C) as [_ HLta];
  [intro; apply HNCol3; ColR|Between|auto|].
  apply (conga_preserves_lta D E O O D C); [| |assumption].
  + apply out2__conga; [apply out_trivial; auto|].
    apply bet_out; [intro; subst F; apply HNCol4; Col|Between].
  + apply conga_trans with A D O; CongA.
- destruct (l11_41 F O D E) as [HLta _];
  [Col|assumption|intro; subst; apply HNCol4; Col|assumption].
Qed.

Lemma acute_archi_aux1 : forall O A0 A1 B P Q R,
  rightAngle O A0 B -> betweenNonStrict A0 A1 B ->
  GradA A0 O A1 P Q R -> A0 <> A1 ->
  lessEqualAngles A0 O B P Q R \/
  exists A, betweenNonStrict A0 A1 A /\ betweenNonStrict A0 A B /\
            congruentAngles P Q R A0 O A.
Proof.
intros O A0 A1 B P Q R HPer HBet HGA HA0A1.
destruct (eq_dec_points B A0) as [|HBA0]; [treat_equalities; intuition|].
destruct (grada_distincts A0 O A1 P Q R HGA) as [HA0O [HA1O [HPQ HRQ]]].
assert (HNCol : ~ collinear O A0 B) by (apply per_not_col; auto).
assert (HBO : B <> O) by (intro; subst; apply HNCol; Col).
destruct (lea_total A0 O B P Q R) as [|HLea]; [auto..|left; assumption|right].
assert (HNCol2 : ~ collinear P Q R).
  {
  intro HCol.
  assert (HBet1 : betweenNonStrict P Q R).
    {
    apply not_out_bet; [assumption|intro HOut].
    assert (HOut' : onRay O A0 A1)
      by (apply grada_out__out with P Q R; assumption).
    apply HNCol; ColR.
    }
  assert (HBet2 : betweenNonStrict A0 O B)
    by (apply bet_lea__bet with P Q R; assumption).
  apply HNCol; Col.
  }
destruct (angle_construction_1 P Q R A0 O B) as [C [HCongA HOS]];
[assumption|Col|].
assert (HA : insideAngle C A0 O B)
  by (apply lea_in_angle; Side; apply (l11_30 P Q R A0 O B); CongA).
destruct HA as [_ [_ [HCO [A [HA [Heq|HOut]]]]]];
[exfalso; treat_equalities; apply HNCol; Col|].
exists A.
assert (HCongA1 : congruentAngles P Q R A0 O A)
  by (apply l11_10 with P R A0 C; trivial; apply out_trivial; auto).
split; [|split; assumption].
destruct (eq_dec_points A1 A) as [|HAA1]; [subst A; Between|].
apply (ncol_conga_ncol P Q R A0 O A) in HNCol2; [|assumption].
assert (HInAngle : insideAngle A1 A0 O A).
  {
  apply lea_in_angle.
  - apply (l11_30 A0 O A1 P Q R); CongA; apply grada__lea; assumption.
  - apply out_one_side; [left; intro; apply HNCol2; Col|].
    apply l6_7 with B; [|apply l6_6]; apply bet_out; auto.
    intro; subst; apply HNCol2; Col.
  }
destruct HInAngle as [_ [_ [_ [X [HX1 [HX2|HX2]]]]]];
[exfalso; subst X; apply HNCol2; Col|].
destruct (eq_dec_points X A1) as [|HXA1]; [subst X; assumption|].
exfalso; apply HNCol2; ColR.
Qed.

Lemma acute_archi_aux2 : forall O A0 A1 B C,
  rightAngle O A0 B -> O <> A0 -> betweenNonStrict A0 A1 B -> A0 <> A1 ->
  Grad A0 A1 C ->
  exists P Q R, GradA A0 O A1 P Q R /\
                (lessEqualAngles A0 O B P Q R \/
                 exists A', betweenNonStrict A0 A1 A' /\
                            betweenNonStrict A0 A' B /\
                            congruentAngles P Q R A0 O A' /\
                            lessEqual A0 C A0 A' /\
                            exists A, betweenNonStrict A0 A A' /\
                                      congruentAngles A O A' A0 O A1 /\
                                      lessEqual A0 A1 A A').
Proof.
intros O A0 A1 B E HPer HOA0 HBet HA0A1 HGrad.
destruct (eq_dec_points B A0) as [|HBA0]; [treat_equalities; intuition|].
assert (HNCol : ~ collinear O A0 B) by (apply per_not_col; auto).
assert (HNCol1 : ~ collinear A0 O A1) by (intro; apply HNCol; ColR).
assert (HOA1 : O <> A1) by (intro; subst; apply HNCol1; Col).
assert (HOB : O <> B) by (intro; subst; apply HNCol; Col).
induction HGrad as [A0 A1|A0 A1 C C' HGrad IH HBet1 HCong].
- exists A0, O, A1; split; [apply grada_init; CongA|].
  right; exists A1; repeat (split; CongA); Between; Le.
  exists A0; repeat (split; CongA); Between; Le.
- destruct IH as [P [Q [R [HGA [HLea|HA']]]]]; [assumption..|
  exists P, Q, R; split; [assumption|left; assumption]|].
  destruct HA' as [A' [HBet1' [HBet2' [HCongA' [HLe' HA]]]]].
  destruct HA as [A [HBet3 [HCongA HLe]]].
  assert (HOA' : O <> A') by (intro; subst; apply HNCol; Col).
  assert (HIsi : sumAnglesLessThanStraightAngle P Q R A0 O A1).
    {
    apply sams_lea2__sams with A0 O B A0 O B.
    - apply acute__sams, l11_43_aux; Col.
    - apply (l11_30 A0 O A' A0 O B); CongA.
      exists A'; split; [|CongA].
      repeat split; auto.
      exists A'; split; [assumption|right; apply out_trivial; auto].
    - exists A1; split; [|CongA].
      repeat split; auto.
      exists A1; split; [assumption|right; apply out_trivial; auto].
    }
  destruct (grada_distincts A0 O A1 P Q R HGA) as [_ [_ [HPQ HRQ]]].
  destruct (ex_suma P Q R A0 O A1) as [P' [Q' [R' HSumA]]]; auto.
  assert (HGA' : GradA A0 O A1 P' Q' R')
    by (apply grada_stab with P Q R; assumption).
  exists P', Q', R'; split; [assumption|].
  destruct (acute_archi_aux1 O A0 A1 B P' Q' R') as [HLea|HA''];
  [assumption..|left; assumption|right].
  destruct HA'' as [A'' [HBet1'' [HBet2'' HCongA'']]].
  assert (HNCol2 : ~ collinear A O A')
    by (apply (ncol_conga_ncol A0 O A1); Col; CongA).
  assert (HNCol3 : ~ collinear A0 O A') by (intro; apply HNCol; ColR).
  assert (HNCol4 : ~ collinear A' O A'').
    {
    intro HCol; apply HNCol1.
    destruct (eq_dec_points A' A'') as [|HA'A'']; [|ColR].
    subst A''.
    assert (HSumA2 : sumAngles A0 O A' A0 O A1 A0 O A')
      by (apply (conga3_suma__suma P Q R A0 O A1 P' Q' R'); CongA).
    apply sams_suma__out546 in HSumA2; Col.
    apply (conga2_sams__sams P Q R A0 O A1); CongA.
    }
  assert (HNCol5 : ~ collinear A0 O A'') by (intro; apply HNCol4; ColR).
  assert (HA0A' : A0 <> A') by (intro; subst; apply HNCol3; Col).
  assert (HA0A'' : A0 <> A'') by (intro; subst; apply HNCol5; Col).
  assert (HOA'' : O <> A'') by (intro; subst; apply HNCol5; Col).
  assert (HBet4 : betweenNonStrict A0 A' A'').
    {
    apply col_two_sides_bet with O; [ColR|].
    apply in_angle_two_sides; [Col|Col|].
    apply lea_in_angle.
    - apply (l11_30 P Q R P' Q' R'); CongA.
      apply sams_suma__lea123789 with A0 O A1; assumption.
    - apply out_one_side; [left; Col|].
      apply l6_7 with B; [|apply l6_6]; apply bet_out; auto.
    }
  assert (HCongA4 : congruentAngles A O A' A' O A'').
    {
    assert (HNOS : ~ sameSide O A' A0 A'')
      by (apply l9_9; repeat split; Col; exists A'; split; Col).
    apply conga_trans with A0 O A1; [assumption|].
    apply sams2_suma2__conga456 with P Q R P' Q' R'; [assumption| |assumption|].
    - apply (conga2_sams__sams A0 O A' A' O A''); CongA.
      split; [auto|split; [right; intro; Col|]].
      exists A''; repeat (split; CongA); Cop.
      apply l9_9_bis, out_one_side; [Col|].
      apply bet_out; auto.
    - apply (conga3_suma__suma A0 O A' A' O A'' A0 O A''); CongA.
      exists A''; repeat (split; CongA); Cop.
    }
  assert (HLe'' : lessEqual A0 A1 A' A'').
    {
    apply le_transitivity with A A'; [assumption|].
    apply lt__le, acute_archi_aux with O A0 B; eBetween.
    intro; subst; apply HNCol4; Col.
    }
  exists A''; repeat (split; [assumption|]); split.
  + apply bet2_le2__le1346 with C A'; [assumption|eBetween|assumption|].
    apply (l5_6 A0 A1 A' A''); Cong.
  + exists A'; split; [assumption|split; [|assumption]].
    apply conga_trans with A O A'; CongA.
Qed.

Lemma archi_in_acute_angles :
  archimedes_axiom ->
  forall A B C D E F,
    ~ collinear A B C -> acute D E F ->
    exists P Q R, GradA A B C P Q R /\ lessEqualAngles D E F P Q R.
Proof.
intros archi A B C D E F HNCol HAcute.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HCB : C <> B) by (intro; subst; apply HNCol; Col).
destruct (acute_distincts D E F HAcute) as [HDE HFE].
destruct (col_dec D E F) as [HCol|HNCol1].
- exists A, B, C; split; [apply grada_init; CongA|].
  apply l11_31_1; auto; apply not_bet_out; [assumption|].
  intro HBet; apply (nlta D E F), acute_obtuse__lta; [assumption|].
  apply bet__obtuse; auto.
- destruct (lea_total D E F A B C) as [HLea|HLea]; auto;
  [exists A, B, C; split; [apply grada_init; CongA|assumption]|].
  destruct (l8_18_existence D E F) as [D0 [HD0 HD0']]; [assumption|].
  assert (HOut : onRay E D0 D)
    by (apply acute_col_perp__out with F; [apply acute_sym|Col|Perp];
        assumption).
  assert (HD0E : D0 <> E) by (destruct HOut; auto).
  assert (HCongA : congruentAngles D E F D0 E F)
    by (apply out2__conga; [assumption|apply out_trivial; auto]).
  apply (acute_conga__acute D E F D0 E F) in HAcute; [|assumption].
  apply (l11_30 A B C D E F A B C D0 E F) in HLea; [|CongA|assumption].
  apply (ncol_conga_ncol D E F D0 E F) in HNCol1; [|assumption].
  assert (HPer : rightAngle E D0 F)
    by (apply perp_per_1, perp_left_comm, perp_col with D; Perp; Col).
  clear HD0 HD0' HOut.
  destruct (angle_construction_1 A B C D0 E F) as [D1' [HCongA1 HOS]];
  [assumption..|].
  destruct (lea_in_angle D0 E F D1') as [_ [_ [_ [D1 [HBet [Heq|HOut]]]]]];
  [apply (l11_30 A B C D0 E F); CongA|Side|
   exfalso; subst D1; apply HNCol1; Col|].
  assert (HCongA2 : congruentAngles A B C D0 E D1)
    by (apply (l11_10 A B C D0 E D1'); trivial; apply out_trivial; auto).
  apply one_side_not_col123 in HOS.
  assert (HD0D1 : D0 <> D1) by (intro; subst D1; apply HOS; Col).
  clear dependent D1'.
  destruct (segment_construction D0 F D0 F) as [F' [HF'1 HF'2]].
  destruct (archi D0 D1 D0 F') as [G [HG1 HG2]]; [assumption|].
  destruct (acute_archi_aux2 E D0 D1 F G)
    as [P [Q [R [HGA [HLea2|HAbs]]]]]; [assumption|auto|assumption..| |].
  + destruct (grada_distincts D0 E D1 P Q R HGA) as [_ [_ [HPQ HRQ]]].
    exists P, Q, R; split.
    * apply (conga2_grada__grada D0 E D1 P Q R); CongA.
    * apply (l11_30 D0 E F P Q R); CongA.
  + exfalso.
    destruct HAbs as [A' [HBet2 [HBet3 [HCongA3 [HLe HA]]]]].
    apply (le__nlt D0 F' D0 G); [assumption|].
    apply le1234_lt__lt with D0 F; [apply le_transitivity with D0 A'; Le|].
    split; [Le|intro HCong].
    assert (F = F') by (apply between_cong with D0; assumption).
    treat_equalities; auto.
Qed.

Lemma angles_archi_aux : forall A B C D E F G H I,
  GradA A B C D E F -> GradA A B C G H I ->
  ~ sumAnglesLessThanStraightAngle D E F G H I ->
  exists P Q R, GradA A B C P Q R /\
                ~ sumAnglesLessThanStraightAngle P Q R A B C.
Proof.
intros A B C D E F G H I HGA1 HGA2.
induction HGA2 as [A B C G H I HCongA
                  |A B C G H I G' H' I' HGA2 IH HIsi HSumA];
intro HNIsi.
- exists D, E, F; split; [assumption|].
  destruct (grada_distincts A B C D E F HGA1) as [HAB [HCB [HDE HFE]]].
  intro HIsi; apply HNIsi, (conga2_sams__sams D E F A B C); CongA.
- destruct (sams_dec D E F G H I) as [HIsi1|]; [|apply IH; assumption].
  clear IH.
  destruct (sams_distincts D E F G H I HIsi1) as [HDE [HEF [HGH HHI]]].
  destruct (ex_suma D E F G H I) as [P [Q [R HSumA1]]]; auto.
  exists P, Q, R; split.
  + apply grada2_sams_suma__grada with D E F G H I; assumption.
  + intro HIsi2; apply HNIsi, sams_assoc_1 with G H I A B C P Q R; assumption.
Qed.

Lemma angles_archi_aux1 :
  archimedes_axiom ->
  forall A B C D E F,
    ~ collinear A B C -> ~ betweenNonStrict D E F ->
    exists P Q R, GradA A B C P Q R /\
                  (lessEqualAngles D E F P Q R \/
                   ~ sumAnglesLessThanStraightAngle P Q R A B C).
Proof.
intros archi A B C D E F HNCol HNBet.
assert (HDE : D <> E) by (intro; subst; Between).
assert (HFE : F <> E) by (intro; subst; Between).
destruct (angle_bisector D E F) as [F1 [HInAngle HCongA]]; [auto..|].
destruct (inangle_distincts D E F F1 HInAngle) as [_ [_ HF1E]].
assert (HNOS : ~ sameSide E F1 D F).
  {
  destruct (col_dec D E F1) as [HCol|HNCol1]; [apply col123__nos; Col|].
  apply l9_9, invert_two_sides, in_angle_two_sides; Col.
  apply not_col_permutation_1, (ncol_conga_ncol D E F1); CongA.
  }
assert (HSumA : sumAngles D E F1 D E F1 D E F)
  by (exists F; repeat (split; CongA); Cop).
destruct (archi_in_acute_angles archi A B C D E F1)
  as [P1 [Q1 [R1 [HGA HLea]]]]; [assumption| |].
  {
  apply nbet_sams_suma__acute with D E F; [assumption| |assumption].
  split; [auto|split].
  - right; intro HBet; apply HNBet, bet_in_angle_bet with F1; assumption.
  - exists F; repeat (split; CongA); Cop.
    destruct (col_dec D E F1) as [HCol|HNCol1];
    [intro HTS; destruct HTS; Col|].
    destruct (col_dec D E F) as [HCol|HNCol2];
    [intro HTS; destruct HTS as [_ []]; Col|].
    apply l9_9_bis, in_angle_one_side; Col.
  }
destruct (grada_distincts A B C P1 Q1 R1 HGA) as [_ [_ [HP1Q1 HR1Q1]]].
destruct (sams_dec P1 Q1 R1 P1 Q1 R1) as [HIsi|HNIsi].
- destruct (ex_suma P1 Q1 R1 P1 Q1 R1) as [P [Q [R HSumA1]]]; auto.
  exists P, Q, R; split.
  + apply grada2_sams_suma__grada with P1 Q1 R1 P1 Q1 R1; assumption.
  + left; apply sams_lea2_suma2__lea with D E F1 D E F1 P1 Q1 R1 P1 Q1 R1;
    assumption.
- destruct (angles_archi_aux A B C P1 Q1 R1 P1 Q1 R1)
    as [P [Q [R [HGA1 HNIsi1]]]]; [assumption..|].
  exists P, Q, R; split; auto.
Qed.

(** Inspired by Hartshorne's demonstration of Lemma 35.1 in Geometry Euclid
    and Beyond *)

Lemma archi_in_angles :
  archimedes_axiom ->
  forall A B C D E F,
    ~ collinear A B C -> D <> E -> F <> E ->
    exists P Q R, GradA A B C P Q R /\
                  (lessEqualAngles D E F P Q R \/
                   ~ sumAnglesLessThanStraightAngle P Q R A B C).
Proof.
intros archi A B C D E F HNCol HDE HFE.
destruct (bet_dec D E F) as [HBet1|]; [|apply angles_archi_aux1; assumption].
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HCB : C <> B) by (intro; subst; apply HNCol; Col).
destruct (segment_construction A B A B) as [A0 [HBet HCong]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
assert (HNCol1 : ~ collinear A0 B C) by (intro; apply HNCol; ColR).
destruct (angles_archi_aux1 archi A B C C B A0) as [P1 [Q1 [R1 [HGA HUn]]]];
[assumption|intro; apply HNCol1; Col|].
destruct (sams_dec P1 Q1 R1 A B C) as [HIsi|];
[|exists P1, Q1, R1; auto].
destruct HUn as [HLea|HNIsi]; [|exfalso; auto].
destruct (grada_distincts A B C P1 Q1 R1 HGA) as [_ [_ [HP1Q1 HR1Q1]]].
destruct (ex_suma P1 Q1 R1 A B C) as [P [Q [R HSumA]]]; auto.
exists P, Q, R; split; [apply grada_stab with P1 Q1 R1; assumption|].
destruct (suma_distincts P1 Q1 R1 A B C P Q R HSumA)
  as [_ [_ [_ [_ [HPQ HQR]]]]].
left; apply l11_31_2; auto.
apply (bet_lea__bet A B A0); [assumption|].
apply sams_lea2_suma2__lea with A0 B C A B C P1 Q1 R1 A B C; Lea.
exists A; repeat (split; CongA); Cop.
apply l9_9; repeat split; [Col|Col|exists B; split; [Col|Between]].
Qed.

(** If Archimedes' postulate holds, every nondegenerate angle can be repeated
    until exceeding 180° *)

Lemma archi__grada_destruction :
  archimedes_axiom ->
  forall A B C,
    ~ collinear A B C ->
    exists P Q R, GradA A B C P Q R /\
                  ~ sumAnglesLessThanStraightAngle P Q R A B C.
Proof.
intros archi A B C HNCol.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
destruct (segment_construction A B A B) as [A0 [HBet HCong]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
destruct (archi_in_angles archi A B C A B A0) as [P [Q [R [HGA HUn]]]];
[assumption..|].
exists P, Q, R; split; [assumption|].
destruct HUn as [HLea|]; [|assumption].
intros [_ [[HOut|HNBet] _]]; [apply HNCol; Col|].
apply HNBet, (bet_lea__bet A B A0); assumption.
Qed.

Lemma gradaexp_destruction_aux : forall A B C P Q R,
  GradA A B C P Q R ->
  exists S T U, GradAExp A B C S T U /\
                (obtuse S T U \/ lessEqualAngles P Q R S T U).
Proof.
intros A B C P Q R HGA.
induction HGA as [A B C D E F HCongA|A B C D E F G H I HGA IH HIsi HSumA].
- destruct (conga_distinct A B C D E F HCongA) as [_ [HAB [HCB [HDE HFE]]]].
  exists D, E, F; split; [apply gradaexp_init|right]; Lea.
- destruct IH as [P [Q [R [HGAE HUn]]]].
  destruct (grada_distincts A B C P Q R (gradaexp__grada A B C P Q R HGAE))
    as [_ [_ [HPQ HRQ]]].
  destruct (sams_dec P Q R P Q R) as [HIsi1|HNIsi].
  + destruct HUn as [HObtuse|HLea];
    [exfalso; apply (obtuse__nsams P Q R HObtuse HIsi1)|].
    destruct (ex_suma P Q R P Q R) as [S [T [U HSumA1]]]; auto.
    exists S, T, U; split; [apply gradaexp_stab with P Q R; assumption|].
    right; apply sams_lea2_suma2__lea with D E F A B C P Q R P Q R;
    [assumption|apply grada__lea, gradaexp__grada, HGAE|assumption..].
  + exists P, Q, R; split; [assumption|left; apply nsams__obtuse; auto].
Qed.

(** If Archimedes' postulate holds, every nondegenerate angle can be doubled
    until exceeding 90° *)

Lemma archi__gradaexp_destruction :
  archimedes_axiom ->
  forall A B C,
    ~ collinear A B C ->
    exists P Q R, GradAExp A B C P Q R /\ obtuse P Q R.
Proof.
intros archi A B C HNCol.
destruct (archi__grada_destruction archi A B C HNCol)
  as [D [E [F [HGA HNIsi]]]].
destruct (gradaexp_destruction_aux A B C D E F HGA)
  as [P [Q [R [HGAE [HObtuse|HLea]]]]];
exists P, Q, R; split; [assumption..|].
destruct (grada_distincts A B C P Q R (gradaexp__grada A B C P Q R HGAE))
  as [_ [_ [HPQ HRQ]]].
apply nsams__obtuse; [assumption|auto|].
intro HIsi; apply HNIsi, sams_lea2__sams with P Q R P Q R;
[assumption|assumption|apply grada__lea, gradaexp__grada, HGAE].
Qed.

End Archimedes_for_angles.