Require Export GeoCoq.Main.Annexes.angles.

Section Suma_1.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma suma_distincts : forall A B C D E F G H I,
  sumAngles A B C D E F G H I ->
  A <> B /\ B <> C /\ D <> E /\ E <> F /\ G <> H /\ H <> I.
Proof.
intros A B C D E F G H I [J [HCongA1 [_ [_ HCongA2]]]].
assert_diffs; repeat split; auto.
Qed.

Lemma trisuma_distincts : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  A <> B /\ B <> C /\ A <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F [G [H [I [HSuma1 HSuma2]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1) as [HAB [HBC [_ [HCA _]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2) as [_ [_ [_ [_ [HDE HEF]]]]].
repeat split; auto.
Qed.

Lemma ex_suma : forall A B C D E F,
  A <> B -> B <> C -> D <> E -> E <> F ->
  exists G H I, sumAngles A B C D E F G H I.
Proof.
intros A B C D E F HAB HBC HDE HEF.
exists A, B.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (angle_construction_4 D E F C B A) as [J [HCongA HCop]]; auto.
  assert_diffs; exists J, J; repeat (split; CongA);
  [apply col123__nos; Col|Cop].
- destruct (col_dec D E F) as [HCol'|HNCol'].
  + destruct (bet_dec D E F) as [HBet|HNBet].
    * destruct (symmetric_point_construction C B) as [J [HBet' HCong]].
      assert_diffs; exists J, J; repeat (split; CongA);
      [apply col124__nos; Col|Cop].
    * exists C, C; repeat (split; CongA); [|apply col124__nos; Col|Cop].
      apply l11_21_b; [apply out_trivial|apply l6_4_2]; auto.
  + destruct (ex_conga_ts D E F C B A) as [J [HCongA HTS]]; Col.
    assert_diffs; exists J, J; repeat (split; CongA); [Side|Cop].
Qed.

(** Unicity of the sum. *)

Lemma suma2__conga : forall A B C D E F G H I G' H' I',
  sumAngles A B C D E F G H I -> sumAngles A B C D E F G' H' I' ->
  congruentAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I G' H' I'
       [J [HJ1 [HJ2 [HJ3 HJ4]]]] [J' [HJ'1 [HJ'2 [HJ'3 HJ'4]]]].
assert (HCongA : congruentAngles C B J C B J')
  by (apply (conga_trans C B J D E F); CongA).
apply (conga_trans G H I A B J); [CongA|].
apply (conga_trans A B J A B J'); [|exact HJ'4].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C) as [HBet|HNBet].
  + assert_diffs; apply (l11_13 C B J C B J'); Between.
  + assert (HOut : onRay B A C) by (apply l6_4_2; auto).
    assert_diffs; apply (l11_10 C B J C B J'); try apply out_trivial; auto.
- destruct (col_dec D E F) as [HCol'|HNCol'].
  + destruct (bet_dec D E F) as [HBet|HNBet].
    * assert_diffs; apply out2__conga; [apply out_trivial; auto|].
      apply l6_3_2; repeat split; auto.
      exists C; split; auto; split; apply (bet_conga__bet D E F); CongA.
    * assert (HOut : onRay E D F) by (apply l6_4_2; auto).
      assert_diffs; apply out2__conga; [apply out_trivial; auto|].
      apply l6_7 with C; apply (l11_21_a D E F); CongA.
  + assert_diffs; apply (l11_22a A B J C A B J' C).
    repeat (split; try apply cop_nos__ts; CongA); Cop;
    apply (ncol_conga_ncol D E F); CongA.
Qed.

(** Commutativity of the sum. *)

Lemma suma_sym : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAngles D E F A B C G H I.
Proof.
intros A B C D E F G H I [J [HCongA1 [HNOS [HCop HCongA2]]]].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C) as [HBet|HNBet].
  + destruct (symmetric_point_construction F E) as [K [HBet' HCong]].
    exists K; split; [assert_diffs; CongA|].
    split; [apply col124__nos; Col|split; [Cop|]].
    apply (conga_trans D E K A B J); [|exact HCongA2].
    assert_diffs; apply conga_left_comm, (l11_13 F E D C B J); Between; CongA.
  + assert (HOut : onRay B A C) by (apply l6_4_2; auto).
    exists F; split; [assert_diffs; apply l11_21_b; Out|].
    split; [apply col124__nos; Col|split; [Cop|]].
    apply (conga_trans D E F A B J); [|exact HCongA2].
    assert_diffs; apply conga_sym, (l11_10 C B J D E F);
    try apply out_trivial; auto.
- destruct (col_dec D E F) as [HCol'|HNCol'].
  + destruct (angle_construction_3 A B C F E) as [K HCongA];
    [assert_diffs; auto..|].
    exists K; split; [CongA|split; [apply col123__nos; Col|split; [Cop|]]].
    apply (conga_trans D E K A B J); [|exact HCongA2].
    destruct (bet_dec D E F) as [HBet|HNBet].
    * assert_diffs; apply conga_sym, conga_left_comm, (l11_13 C B A F);
      CongA; Between.
      apply (bet_conga__bet D E F); CongA.
    * assert (HOut : onRay E D F) by (apply l6_4_2; auto).
      assert_diffs; apply conga_sym, (l11_10 A B C F E K);
      try apply out_trivial; auto.
      apply (l11_21_a D E F); CongA.
  + destruct (ex_conga_ts A B C F E D) as [K [HCongA HTS]]; Col.
    exists K; split; [CongA|].
    split; [apply l9_9, l9_2, invert_two_sides, HTS|split; [Cop|]].
    apply (conga_trans D E K A B J); [|exact HCongA2].
    apply conga_sym, conga_right_comm, (l11_22a A B J C K E D F).
    split; [apply cop_nos__ts; Cop; apply (ncol_conga_ncol D E F); CongA|].
    split; [Side|split; CongA].
Qed.

(** CongA preserves SumA. *)

Lemma conga3_suma__suma : forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  sumAngles A B C D E F G H I -> congruentAngles A B C A' B' C' ->
  congruentAngles D E F D' E' F' -> congruentAngles G H I G' H' I' ->
  sumAngles A' B' C' D' E' F' G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HSuma HCongA1 HCongA2 HCongA3.
assert (HSuma' : sumAngles D' E' F' A B C G' H' I').
  {
  apply suma_sym; destruct HSuma as [J [HJ1 [HJ2 [HJ3 HJ4]]]].
  exists J; split; [apply (conga_trans C B J D E F); assumption|].
  split; [assumption|split; [assumption|]].
  apply (conga_trans A B J G H I); assumption.
  }
apply suma_sym; destruct HSuma' as [J [HJ1 [HJ2 [HJ3 HJ4]]]].
exists J; split; [apply (conga_trans F' E' J A B C); assumption|].
split; [assumption|split; assumption].
Qed.

(** Out preserves SumA. *)

Lemma out6_suma__suma : forall A B C D E F G H I A' C' D' F' G' I',
  sumAngles A B C D E F G H I -> onRay B A A' -> onRay B C C' -> onRay E D D' ->
  onRay E F F' -> onRay H G G' -> onRay H I I' ->
  sumAngles A' B C' D' E F' G' H I'.
Proof.
intros A B C D E F G H I A' C' D' F' G' I'
       HSuma HOut1 HOut2 HOut3 HOut4 HOut5 HOut6.
apply (conga3_suma__suma A B C D E F G H I); [exact HSuma|..];
apply conga_sym, out2__conga; assumption.
Qed.

(** ABC + 0 =  ABC (two lemmas) *)

Lemma out546_suma__conga : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> onRay E D F -> congruentAngles A B C G H I.
Proof.
intros A B C D E F G H I HSuma HOut.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
apply (suma2__conga A B C D E F A B C); [|exact HSuma].
exists C; split; [apply l11_21_b; [apply out_trivial; auto|exact HOut]|].
split; [apply col124__nos; Col|split; [Cop|CongA]].
Qed.

Lemma out546__suma : forall A B C D E F,
  A <> B -> B <> C -> onRay E D F -> sumAngles A B C D E F A B C.
Proof.
intros A B C D E F HAB HBC HOut.
assert (HDE : D <> E) by (assert_diffs; auto).
assert (HEF : E <> F) by (assert_diffs; auto).
destruct (ex_suma A B C D E F) as [G [H [I HSuma]]]; auto.
apply (conga3_suma__suma A B C D E F G H I); [exact HSuma|CongA|CongA|].
apply conga_sym, out546_suma__conga with D E F; assumption.
Qed.

(** 0 + DEF = DEF (two lemmas) *)

Lemma out213_suma__conga : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> onRay B A C -> congruentAngles D E F G H I.
Proof.
intros A B C D E F G H I HSuma HOut.
apply (out546_suma__conga D E F A B C); [apply suma_sym|]; assumption.
Qed.

Lemma out213__suma : forall A B C D E F,
  D <> E -> E <> F -> onRay B A C -> sumAngles A B C D E F D E F.
Proof.
intros A B C D E F HDE HEF HOut; apply suma_sym, out546__suma; assumption.
Qed.

(** Some permutation properties:*)

Lemma suma_left_comm : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAngles C B A D E F G H I.
Proof.
intros A B C D E F G H I HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (conga3_suma__suma A B C D E F G H I); CongA.
Qed.

Lemma suma_middle_comm : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAngles A B C F E D G H I.
Proof.
intros A B C D E F G H I HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (conga3_suma__suma A B C D E F G H I); CongA.
Qed.

Lemma suma_right_comm : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAngles A B C D E F I H G.
Proof.
intros A B C D E F G H I HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (conga3_suma__suma A B C D E F G H I); CongA.
Qed.

Lemma suma_comm : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAngles C B A F E D I H G.
Proof.
intros A B C D E F G H I HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (conga3_suma__suma A B C D E F G H I); CongA.
Qed.

(** Basic cases of sum *)

Lemma ts__suma : forall A B C D,
  oppositeSides A B C D -> sumAngles C B A A B D C B D.
Proof.
intros A B C D HTS.
assert_diffs; exists D; repeat (split; CongA); [Side|Cop].
Qed.

Lemma ts__suma_1 : forall A B C D,
  oppositeSides A B C D -> sumAngles C A B B A D C A D.
Proof.
intros A B C D HTS; apply ts__suma, invert_two_sides, HTS.
Qed.

Lemma inangle__suma : forall A B C P,
  insideAngle P A B C -> sumAngles A B P P B C A B C.
Proof.
intros A B C P HIn.
destruct (inangle_distincts A B C P HIn) as [HAB [HCB HPB]].
exists C; repeat (split; CongA); [|Cop].
destruct (col_dec B P A) as [HCol|HNCol]; [apply col123__nos, HCol|].
destruct (col_dec B P C) as [HCol'|HNCol']; [apply col124__nos, HCol'|].
apply l9_9, invert_two_sides, in_angle_two_sides; Col.
Qed.

Lemma bet__suma : forall A B C P,
  A <> B -> B <> C -> P <> B -> betweenNonStrict A B C ->
  sumAngles A B P P B C A B C.
Proof.
intros A B C P HAB HBC HPB HBet; apply inangle__suma; Side.
Qed.


(** Characterization of SAMS using LeA. *)

Lemma sams_chara : forall A B C D E F A',
  A <> B -> A' <> B -> betweenNonStrict A B A' ->
  (sumAnglesLessThanStraightAngle A B C D E F <-> lessEqualAngles D E F C B A').
Proof.
intros A B C D E F A' HAB HA'B HBet; split.
- intros [_ [HUn [J [HCongA [HNOS [HNTS HCop]]]]]].
  destruct (conga_distinct _ _ _ _ _ _ HCongA) as [_ [HCB [HJB [HDE HFE]]]].
  destruct HUn as [HOut|HNBet]; [apply l11_31_1; auto|].
  destruct (col_dec A B C) as [HCol|HNCol].
  + apply l11_31_2; auto.
    apply (bet_out_out_bet A B A'); [exact HBet|apply l6_4_2; Col|].
    apply out_trivial; auto.
  + destruct (col_dec D E F) as [HCol'|HNCol'].
    * destruct (bet_dec D E F) as [HBet'|HNBet'];
      [|apply l11_31_1; auto; apply l6_4_2; auto].
      exfalso; apply HNTS.
      assert (HBet'' : betweenNonStrict C B J)
        by (apply (bet_conga__bet D E F); CongA).
      repeat split; [Col|intro; apply HNCol; ColR|exists B; split; Col].
    * apply (lea_trans D E F C B J); [apply conga__lea456123, HCongA|].
      assert (HTS : oppositeSides B C A J).
        {
        apply cop_nos__ts; [Cop|Col| |exact HNOS].
        intro; apply HNCol', (col_conga_col C B J); Col.
        }
      assert (HOS : sameSide B C J A').
        {
        apply l9_8_1 with A; [apply l9_2, HTS|].
        apply bet__ts; [auto|intro; apply HNCol; ColR|Between].
        }
      destruct (col_dec A B J) as [HColJ|HNColJ].
      -- apply conga__lea, out2__conga; [apply out_trivial; auto|].
         apply col_one_side_out with C; [ColR|Side].
      -- apply inangle__lea, os2__inangle; [Side|].
         apply (col_one_side B A); [Col|auto|].
         apply invert_one_side, cop_nts__os; Col; Cop.
- intro HLeA.
  destruct (lea_distincts D E F C B A' HLeA) as [HDE [HFE [HCB _]]].
  split; [exact HAB|].
  destruct (col_dec A B C) as [HCol|HNCol].
  + destruct (bet_dec A B C) as [HBet'|HNBet].
    * assert (HOut : onRay E D F).
        {
        assert (HOut' : onRay B C A') by (apply l6_2 with A; Between).
        apply (l11_21_a C B A'); [exact HOut'|].
        apply lea_asym; [apply l11_31_1|]; auto.
        }
      split; [left; exact HOut|].
      exists C; split; [apply l11_21_b; [apply out_trivial|]; auto|].
      split; [apply col124__nos; Col|split; [apply not_two_sides_id|Cop]].
    * split; [right; exact HNBet|].
      destruct (angle_construction_3 D E F C B) as [J HCongA]; auto.
      exists J; split; [CongA|split; [apply col123__nos; Col|split]]; [|Cop].
      intros [HNCol _]; Col.
  + assert (HNColA' : ~ collinear A' B C) by (intro; apply HNCol; ColR).
    destruct (col_dec D E F) as [HCol'|HNCol'].
    * assert (HOut : onRay E D F).
        {
        apply not_bet_out; [Col|intro HBet'; apply HNColA'].
        apply bet_col, between_symmetry, (bet_lea__bet D E F); assumption.
        }
      split; [left; exact HOut|].
      exists C; split; [apply l11_21_b; [apply out_trivial|]; auto|].
      split; [apply col124__nos; Col|split; [apply not_two_sides_id|Cop]].
    * split; [right; intro; Col|].
      destruct (ex_conga_ts D E F C B A) as [J [HCongA HTS]]; Col.
      exists J; split; [CongA|].
      split; [apply l9_9, l9_2, invert_two_sides, HTS|split; [|Cop]].
      destruct (col_dec A B J) as [HColJ|HNColJ];
      [intros [_ [HNColJ _]]; Col|].
      intro HTS'; apply (l9_9_bis B A' C J);
      [|apply (col_preserves_two_sides A B); Col].
      apply invert_one_side, one_side_symmetry, in_angle_one_side;
      [Col|intro; apply HNColJ; ColR|apply l11_24].
      destruct HLeA as [K [HIn HCongAK]].
      apply (conga_preserves_in_angle C B A' K); [CongA| |exact HIn|];
      [apply (conga_trans C B K D E F); CongA|].
      exists A; split; [exact HTS|apply l9_2, invert_two_sides, bet__ts; Col].
Qed.

Lemma sams_distincts : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  A <> B /\ B <> C /\ D <> E /\ E <> F.
Proof.
intros A B C D E F [HAB [_ [J [HCongA _]]]].
assert_diffs; repeat split; auto.
Qed.

Lemma sams_sym : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F A B C.
Proof.
intros A B C D E F HSams.
destruct (sams_distincts A B C D E F HSams) as [HAB [HBC [HDE HEF]]].
destruct (symmetric_point_construction D E) as [D' [HBet1 HCong1]].
destruct (symmetric_point_construction A B) as [A' [HBet2 HCong2]].
assert (HD'E : D' <> E) by (intro; treat_equalities; auto).
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
apply (sams_chara D E F A B C D'); [auto|auto|exact HBet1|].
apply lea_right_comm, (l11_36 D _ _ A'); Between.
apply lea_right_comm, (sams_chara A); auto.
Qed.

Lemma sams_right_comm : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle A B C F E D.
Proof.
intros A B C D E F [HAB [HUn [J [HJ1 HJ2]]]].
split; [exact HAB|split].
- destruct HUn; [left; apply l6_6|right]; assumption.
- exists J; split; [CongA|exact HJ2].
Qed.

Lemma sams_left_comm : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle C B A D E F.
Proof.
intros A B C D E F HSams; apply sams_sym, sams_right_comm, sams_sym, HSams.
Qed.

Lemma sams_comm : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle C B A F E D.
Proof.
intros A B C D E F HSams; apply sams_left_comm, sams_right_comm, HSams.
Qed.

Lemma conga2_sams__sams : forall A B C D E F A' B' C' D' E' F',
  congruentAngles A B C A' B' C' -> congruentAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F'.
Proof.
intros A B C D E F A' B' C' D' E' F' HCongA1 HCongA2 HSams.
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HAB [HCB [HA'B' HC'B']]]].
destruct (symmetric_point_construction A B) as [A0 [HBet1 HCong1]].
destruct (symmetric_point_construction A' B') as [A'0 [HBet2 HCong2]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
assert (HA'0B' : A'0 <> B') by (intro; treat_equalities; auto).
apply (sams_chara _ _ _ _ _ _ A'0); [auto|auto|exact HBet2|].
apply (l11_30 D E F C B A0); [apply (sams_chara A); auto|exact HCongA2|].
apply conga_comm, (l11_13 A B C A'); auto.
Qed.

Lemma out546__sams : forall A B C D E F,
  A <> B -> B <> C -> onRay E D F -> sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F HAB HBC HOut.
destruct (segment_construction A B A B) as [A' [HBet HCong]].
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
apply sams_chara with A'; [auto|auto|exact HBet|].
assert_diffs; apply l11_31_1; auto.
Qed.

Lemma out213__sams : forall A B C D E F,
  D <> E -> E <> F -> onRay B A C -> sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F HDE HEF HOut; apply sams_sym, out546__sams; assumption.
Qed.

Lemma bet_suma__sams : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> betweenNonStrict G H I ->
  sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F G H I [A' [HCongA1 [HNOS [HCop HCongA2]]]] HBet.
apply (bet_conga__bet _ _ _ A B A') in HBet; [|CongA].
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HCB [HA'B [HDE HFE]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [HAB _]].
split; [exact HAB|split].
- destruct (bet_dec A B C) as [HBet'|HNBet]; [left|right; exact HNBet].
  apply (l11_21_a C B A'); [apply l6_2 with A; Between|exact HCongA1].
- exists A'; split; [exact HCongA1|split; [exact HNOS|split; [|exact HCop]]].
  intros [_ [HNCol _]]; apply HNCol; Col.
Qed.

Lemma bet__sams : forall A B C P,
  A <> B -> B <> C -> P <> B -> betweenNonStrict A B C ->
  sumAnglesLessThanStraightAngle A B P P B C.
Proof.
intros A B C P HAB HBC HPB HBet.
apply bet_suma__sams with A B C; [apply bet__suma|]; assumption.
Qed.

Lemma suppa__sams : forall A B C D E F,
  supplementary A B C D E F -> sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F [HAB [A' [HBet HCongA]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA) as [_ [HDE [HFE [HCB HA'B]]]].
apply (conga2_sams__sams A B C C B A'); [CongA|CongA|apply bet__sams; auto].
Qed.

Lemma os_ts__sams : forall A B C P,
  oppositeSides B P A C -> sameSide A B P C ->
  sumAnglesLessThanStraightAngle A B P P B C.
Proof.
intros A B C P HTS HOS.
split; [assert_diffs; auto|split].
- right; intro; apply (one_side_not_col123 A B P C); Col.
- assert_diffs; exists C; split; [CongA|repeat split; Side; Cop].
Qed.

Lemma os2__sams : forall A B C P,
  sameSide A B P C -> sameSide C B P A ->
  sumAnglesLessThanStraightAngle A B P P B C.
Proof.
intros A B C P HOS1 HOS2; apply os_ts__sams; [apply l9_31; Side|exact HOS1].
Qed.

Lemma inangle__sams : forall A B C P,
  insideAngle P A B C -> sumAnglesLessThanStraightAngle A B P P B C.
Proof.
intros A B C P HIn.
destruct (inangle_distincts A B C P HIn) as [HAB [HCB HPB]].
destruct (or_bet_out A B C) as [HBet|[HOut|HNCol]].
- apply bet__sams; auto.
- apply out213__sams; auto; apply in_angle_out with C; assumption.
- assert (HNBet : ~ betweenNonStrict A B C) by (intro; apply HNCol; Col).
  destruct (col_dec B A P) as [HCol|HNCol1].
  + apply out213__sams; auto; apply col_in_angle_out with C; assumption.
  + destruct (col_dec B C P) as [HCol|HNCol2].
    * apply out546__sams; auto.
      apply l6_6, col_in_angle_out with A; [Col|Between|apply l11_24, HIn].
    * apply os_ts__sams;
      [apply invert_two_sides, in_angle_two_sides|apply in_angle_one_side];
      assumption.
Qed.

End Suma_1.

Ltac assert_diffs_new_suma :=
  match goal with
  | H : sumAngles ?A ?B ?C ?D ?E ?F ?G ?I ?J |- _ =>
      let T := fresh in
      not_exist_hyp6 A B B C D E E F G I I J;
      assert (T := suma_distincts A B C D E F G I J H);
      decompose [and] T; clear T
  | H : sumAnglesTriangleCongruent ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp5 A B B C A C D E E F;
      assert (T := trisuma_distincts A B C D E F H);
      decompose [and] T; clear T
  | H : sumAnglesLessThanStraightAngle ?A ?B ?C ?D ?E ?F |- _ =>
      let T := fresh in
      not_exist_hyp4 A B B C D E E F;
      assert (T := sams_distincts A B C D E F H);
      decompose [and] T; clear T
  end.

(** The new cases are added to the step of Ch11, so that the assert_diffs
    of Ch11 and of the later chapters (e.g. Ch12) also use them. *)
Ltac assert_diffs_step_ch11 ::=
  first [assert_diffs_step_ch09|assert_diffs_new_ch11|assert_diffs_new_suma].

#[global]
Hint Resolve suma_sym suma_left_comm suma_middle_comm suma_right_comm
             suma_comm ts__suma ts__suma_1 inangle__suma bet__suma
             sams_right_comm sams_comm sams_left_comm sams_sym
             out213__sams out546__sams bet__sams suppa__sams inangle__sams
             suppa_sym suppa_comm suppa_left_comm suppa_right_comm : suma.

Ltac SumA := auto with suma.

Section Suma_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** ABC <= ABC + DEF. *)

Lemma sams_suma__lea123789 : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAnglesLessThanStraightAngle A B C D E F ->
  lessEqualAngles A B C G H I.
Proof.
intros A B C D E F G H I HSuma HSams.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C) as [HBet|HNBet].
  + destruct HSams as [_ [[HOut|HNBet] _]]; [|exfalso; auto].
    apply conga__lea, (out546_suma__conga _ _ _ D E F); assumption.
  + apply l11_31_1; [apply not_bet_out|..]; auto.
- destruct (col_dec D E F) as [HCol'|HNCol'].
  + destruct (bet_dec D E F) as [HBet|HNBet].
    * apply sams_sym in HSams.
      destruct HSams as [_ [[HOut|HNBet] _]];
      [apply l11_31_1; auto|exfalso; auto].
    * apply conga__lea, (out546_suma__conga _ _ _ D E F);
      [|apply not_bet_out]; assumption.
  + destruct (col_dec G H I) as [HCol''|HNCol''].
    * destruct (bet_dec G H I) as [HBet|HNBet]; [apply l11_31_2; auto|exfalso].
      destruct HSams as [_ [[HOut|HNBet'] _]]; [apply HNCol'; Col|].
      destruct HSuma as [J [HJ1 [HJ2 [HJ3 HJ4]]]].
      assert (HOut : onRay B A J)
        by (apply (l11_21_a G H I); [apply not_bet_out|]; CongA).
      apply HJ2, (l9_19 _ _ _ _ B); [Col|Col|split; Col].
    * destruct HSams as [_ [_ [J [HJ1 [HJ2 [HJ3 HJ4]]]]]].
      destruct (conga_distinct _ _ _ _ _ _ HJ1) as [_ [_ [HJB _]]].
      assert (HNColJ : ~ collinear C B J)
        by (apply (ncol_conga_ncol D E F); CongA).
      assert (HCongA : congruentAngles A B J G H I).
        {
        apply (suma2__conga A B C D E F); [|exact HSuma].
        exists J; split; [exact HJ1|].
        split; [exact HJ2|split; [exact HJ4|CongA]].
        }
      assert (HNColJ' : ~ collinear A B J)
        by (apply (ncol_conga_ncol G H I); CongA).
      apply (l11_30 A B C A B J); [|CongA|exact HCongA].
      apply inangle__lea, os_ts__inangle; [apply cop_nos__ts; Col; Cop|].
      apply invert_one_side, cop_nts__os; Col; Cop.
      intro; apply HJ3; Side.
Qed.

(** DEF <= ABC + DEF. *)

Lemma sams_suma__lea456789 : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> sumAnglesLessThanStraightAngle A B C D E F ->
  lessEqualAngles D E F G H I.
Proof.
intros A B C D E F G H I HSuma HSams.
apply (sams_suma__lea123789 D E F A B C G H I); SumA.
Qed.

(** LeA preserves SAMS. *)

Lemma sams_lea2__sams : forall A B C D E F A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F A' B' C' D' E' F' HSams HLeA1 HLeA2.
destruct (lea_distincts _ _ _ _ _ _ HLeA1) as [HAB [HCB [HA'B' HC'B']]].
destruct (symmetric_point_construction A B) as [A0 [HBet1 HCong1]].
destruct (symmetric_point_construction A' B') as [A'0 [HBet2 HCong2]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
assert (HA'0B' : A'0 <> B') by (intro; treat_equalities; auto).
apply (sams_chara _ _ _ _ _ _ A0); [auto|auto|exact HBet1|].
apply (lea_trans D E F D' E' F'); [exact HLeA2|].
apply (lea_trans D' E' F' C' B' A'0); [apply (sams_chara A'); auto|].
apply lea_comm, (l11_36 A B C A'); Between.
Qed.

Lemma sams_lea456_suma2__lea : forall A B C D E F G H I D' E' F' G' H' I',
  lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A B C D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A B C D' E' F' G' H' I' ->
  lessEqualAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I D' E' F' G' H' I' HLeA HSams HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma')
as [_ [_ [HD'E' [HE'F' [HG'H' HH'I']]]]].
destruct (out_dec E' D' F') as [HOut|HNOut].
- apply conga__lea, (conga_trans _ _ _ A B C).
  + apply conga_sym, (out546_suma__conga _ _ _ D E F); [exact HSuma|].
    apply (out_lea__out _ _ _ D' E' F'); assumption.
  + apply (out546_suma__conga _ _ _ D' E' F'); assumption.
- destruct (col_dec A B C) as [HCol|HNCol].
  + destruct HSams as [_ [[HOut|HNBet] _]]; [exfalso; auto|].
    apply not_bet_out in HCol; [|exact HNBet].
    apply (l11_30 D E F D' E' F'); [exact HLeA|..];
    apply (out213_suma__conga A B C); assumption.
  + destruct (col_dec D' E' F') as [HCol'|HNCol'].
    * exfalso; apply sams_sym in HSams.
      destruct HSams as [_ [[HOut|HNBet] _]]; [apply HNCol; Col|].
      apply HNOut, not_bet_out; assumption.
    * destruct (col_dec D E F) as [HCol''|HNCol''].
      -- assert (HNBet : ~ betweenNonStrict D E F)
           by (intro; apply HNCol', bet_col, (bet_lea__bet D E F); assumption).
         apply (l11_30 A B C G' H' I'); [| |CongA].
         ++ apply (sams_suma__lea123789 _ _ _ D' E' F'); assumption.
         ++ apply (out546_suma__conga _ _ _ D E F); [exact HSuma|].
            apply not_bet_out; assumption.
      -- destruct (col_dec G' H' I') as [HColG|HNColG].
         ++ destruct (bet_dec G' H' I') as [HBet|HNBet];
            [apply l11_31_2; auto|].
            exfalso; apply HNCol, col_permutation_4, out_col.
            apply (out_lea__out _ _ _ G' H' I');
            [apply not_bet_out; assumption|].
            apply (sams_suma__lea123789 _ _ _ D' E' F'); assumption.
         ++ destruct HSams as [_ [_ [F'1 [HCongA1 [HNOS [HNTS HCop]]]]]].
            destruct (conga_distinct _ _ _ _ _ _ HCongA1)
            as [_ [_ [HF'1B _]]].
            apply (l11_30 _ _ _ _ _ _ D E F C B F'1) in HLeA; [|CongA|CongA].
            destruct HLeA as [F1 [HIn HCongA2]].
            assert (HCongA3 : congruentAngles A B F'1 G' H' I').
              {
              apply (suma2__conga A B C D' E' F'); [|exact HSuma'].
              exists F'1; split; [exact HCongA1|].
              split; [exact HNOS|split; [exact HCop|CongA]].
              }
            assert (HNCol1 : ~ collinear A B F'1)
              by (apply (ncol_conga_ncol G' H' I'); CongA).
            assert (HNCol2 : ~ collinear C B F'1)
              by (apply (ncol_conga_ncol D' E' F'); CongA).
            assert (HTS : oppositeSides B C A F'1)
              by (apply cop_nos__ts; Col; Cop).
            apply (l11_30 A B F1 A B F'1); [| |exact HCongA3].
            ** apply inangle__lea, l11_24, (in_angle_trans _ _ _ C);
               [apply l11_24, HIn|apply l11_24, os_ts__inangle; [exact HTS|]].
               apply invert_one_side, cop_nts__os; Col; Cop.
               intro; apply HNTS; Side.
            ** destruct (inangle_distincts _ _ _ _ HIn) as [_ [_ HF1B]].
               apply (suma2__conga A B C D E F); [|exact HSuma].
               assert (HTS' : oppositeSides B C F1 A).
                 {
                 apply (l9_8_2 _ _ F'1); [apply l9_2, HTS|].
                 apply invert_one_side, one_side_symmetry, in_angle_one_side;
                 [Col| |exact HIn].
                 intro; apply HNCol'', (col_conga_col C B F1); [Col|CongA].
                 }
               exists F1; split; [CongA|split; [Side|split; [Cop|CongA]]].
Qed.

Lemma sams_lea123_suma2__lea : forall A B C D E F G H I A' B' C' G' H' I',
  lessEqualAngles A B C A' B' C' ->
  sumAnglesLessThanStraightAngle A' B' C' D E F ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D E F G' H' I' ->
  lessEqualAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' G' H' I' HLeA HSams HSuma HSuma'.
apply (sams_lea456_suma2__lea D E F A B C _ _ _ A' B' C'); SumA.
Qed.

(** SumA preserves LeA. *)

Lemma sams_lea2_suma2__lea :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G' H' I' ->
  lessEqualAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA1 HLeA2 HSams HSuma HSuma'.
destruct (lea_distincts _ _ _ _ _ _ HLeA1) as [HAB [HCB _]].
destruct (lea_distincts _ _ _ _ _ _ HLeA2) as [_ [_ [HD'E' HF'E']]].
destruct (ex_suma A B C D' E' F') as [G'' [H'' [I'' HSuma'']]]; auto.
apply (lea_trans _ _ _ G'' H'' I'').
- apply (sams_lea456_suma2__lea A B C D E F _ _ _ D' E' F');
  [exact HLeA2| |exact HSuma|exact HSuma''].
  apply (sams_lea2__sams _ _ _ _ _ _ A' B' C' D' E' F'); Lea.
- apply (sams_lea123_suma2__lea A B C D' E' F' _ _ _ A' B' C'); assumption.
Qed.

(** Unicity of the difference of angles. *)

Lemma sams2_suma2__conga456 : forall A B C D E F D' E' F' G H I,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle A B C D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A B C D' E' F' G H I ->
  congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F D' E' F' G H I HSams HSams' HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma')
as [_ [_ [HD'E' [HE'F' _]]]].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C) as [HBet|HNBet].
  + destruct HSams as [_ [[HOut|HNBet] _]]; [|exfalso; auto].
    destruct HSams' as [_ [[HOut'|HNBet] _]]; [|exfalso; auto].
    apply l11_21_b; assumption.
  + apply not_bet_out in HNBet; [|exact HCol].
    apply (conga_trans _ _ _ G H I); [|apply conga_sym];
    apply (out213_suma__conga A B C); assumption.
- destruct HSams as [_ [_ [J [HJ1 [HJ2 [HJ3 HJ4]]]]]].
  destruct HSams' as [_ [_ [J' [HJ'1 [HJ'2 [HJ'3 HJ'4]]]]]].
  destruct (conga_distinct _ _ _ _ _ _ HJ1) as [_ [_ [HJB _]]].
  destruct (conga_distinct _ _ _ _ _ _ HJ'1) as [_ [_ [HJ'B _]]].
  apply (conga_trans _ _ _ C B J); [CongA|].
  apply (conga_trans _ _ _ C B J'); [|exact HJ'1].
  assert (HCongA : congruentAngles A B J A B J').
    {
    apply (conga_trans _ _ _ G H I).
    - apply (suma2__conga A B C D E F); [|exact HSuma].
      exists J; split; [exact HJ1|split; [exact HJ2|split; [exact HJ4|CongA]]].
    - apply (suma2__conga A B C D' E' F'); [exact HSuma'|].
      exists J'; split; [exact HJ'1|].
      split; [exact HJ'2|split; [exact HJ'4|CongA]].
    }
  destruct (conga_cop__or_out_ts A B J J') as [HOut|HTS];
  [apply coplanar_trans_1 with C; Cop; Col|exact HCongA| |].
  + apply out2__conga; [apply out_trivial; auto|apply l6_6, HOut].
  + exfalso; apply HJ'3, (l9_8_2 _ _ J); [exact HTS|].
    apply one_side_symmetry, cop_nts__os; [Cop|Col| |exact HJ3].
    destruct HTS as [HNColJ _]; exact HNColJ.
Qed.

(** Unicity of the difference on the left. *)

Lemma sams2_suma2__conga123 : forall A B C A' B' C' D E F G H I,
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle A' B' C' D E F ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D E F G H I ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' D E F G H I HSams HSams' HSuma HSuma'.
apply (sams2_suma2__conga456 D E F _ _ _ _ _ _ G H I); SumA.
Qed.

Lemma suma_assoc_1 : forall A B C D E F G H I K L M A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  sumAngles A' B' C' G H I K L M -> sumAngles A B C D' E' F' K L M.
Proof.
intros A B C D E F G H I K L M A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2 HSuma3.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1)
as [HAB [HBC [HDE [HEF [HA'B' HB'C']]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2)
as [_ [_ [HGH [HHI [HD'E' HE'F']]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma3)
as [_ [_ [_ [_ [HKL HLM]]]]].
destruct (out_dec E D F) as [HOutE|HNOutE].
- apply (conga3_suma__suma A' B' C' G H I K L M); [exact HSuma3| | |CongA].
  + apply conga_sym, (out546_suma__conga _ _ _ D E F); assumption.
  + apply (out213_suma__conga D E F); assumption.
- destruct (out_dec B A C) as [HOutB|HNOutB].
  + apply (conga3_suma__suma A B C D' E' F' D' E' F');
    [apply out213__suma; auto|CongA|CongA|].
    apply (suma2__conga D E F G H I); [exact HSuma2|].
    apply (conga3_suma__suma A' B' C' G H I K L M);
    [exact HSuma3| |CongA|CongA].
    apply conga_sym, (out213_suma__conga A B C); assumption.
  + destruct (out_dec H G I) as [HOutH|HNOutH].
    * apply (conga3_suma__suma A B C D E F A' B' C'); [exact HSuma1|CongA| |];
      apply (out546_suma__conga _ _ _ G H I); assumption.
    * assert (HNCol1 : ~ collinear A B C).
        {
        destruct HSams1 as [_ [[|HNBet] _]]; [contradiction|].
        intro; apply HNOutB, not_bet_out; assumption.
        }
      assert (HNCol2 : ~ collinear D E F).
        {
        destruct HSams2 as [_ [[|HNBet] _]]; [contradiction|].
        intro; apply HNOutE, not_bet_out; assumption.
        }
      destruct HSams1 as [_ [_ [C1 [HCongA1 [HNOS1 [HNTS1 HCop1]]]]]].
      destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [_ [HC1B _]]].
      assert (HNColC1 : ~ collinear C B C1)
        by (apply (ncol_conga_ncol D E F); CongA).
      assert (HCongA2 : congruentAngles A B C1 A' B' C').
        {
        apply (suma2__conga A B C D E F); [|exact HSuma1].
        exists C1; split; [exact HCongA1|].
        split; [exact HNOS1|split; [exact HCop1|CongA]].
        }
      assert (HSams3 : sumAnglesLessThanStraightAngle C B C1 G H I)
        by (apply (conga2_sams__sams D E F G H I); CongA).
      destruct HSams3 as [_ [_ [J [HCongA3 [HNOS2 [HNTS2 HCop2]]]]]].
      destruct (conga_distinct _ _ _ _ _ _ HCongA3) as [_ [_ [HJB _]]].
      assert (HCongA4 : congruentAngles C B J D' E' F').
        {
        apply (suma2__conga D E F G H I); [|exact HSuma2].
        apply (conga3_suma__suma C B C1 C1 B J C B J); [|CongA..].
        exists J; split; [CongA|split; [exact HNOS2|split; [Cop|CongA]]].
        }
      assert (HNOS3 : ~ sameSide B C1 A J).
        {
        destruct (col_dec B C1 A) as [HCol|HNCol].
        - intro HOS; apply (one_side_not_col123 B C1 A J); assumption.
        - intro HOS; apply HNOS2, one_side_transitivity with A; [|exact HOS].
          apply invert_one_side, in_angle_one_side; [Col|Col|].
          apply l11_24, os_ts__inangle; [apply cop_nos__ts; Col; Cop|].
          apply cop_nts__os; [Cop|Col|Col|intro; apply HNTS1; Side].
        }
      apply (conga3_suma__suma A B C C B J A B J); [|CongA|exact HCongA4|].
      -- exists J; split; [CongA|split; [|split; [|CongA]]].
         ++ destruct (col_dec B C J) as [HColJ|HNColJ];
            [apply col124__nos; Col|].
            apply l9_9, l9_2, (l9_8_2 _ _ C1);
            [apply l9_2, cop_nos__ts; Col; Cop|].
            apply cop_nts__os; [Cop|Col|Col|].
            intro; apply HNTS2, invert_two_sides; assumption.
         ++ apply coplanar_pseudo_trans with C B C1; Cop.
      -- apply (suma2__conga A' B' C' G H I); [|exact HSuma3].
         apply (conga3_suma__suma A B C1 C1 B J A B J); [|CongA..].
         exists J; split; [CongA|split; [exact HNOS3|split; [|CongA]]].
         apply coplanar_pseudo_trans with C B C1; Cop.
Qed.

Lemma suma_assoc_2 : forall A B C D E F G H I K L M A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  sumAngles A B C D' E' F' K L M -> sumAngles A' B' C' G H I K L M.
Proof.
intros A B C D E F G H I K L M A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2 HSuma3.
apply suma_sym, (suma_assoc_1 G H I D E F A B C K L M D' E' F'); SumA.
Qed.

(** Associativity of the sum of angles. *)

Lemma suma_assoc : forall A B C D E F G H I K L M A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  (sumAngles A' B' C' G H I K L M <-> sumAngles A B C D' E' F' K L M).
Proof.
intros A B C D E F G H I K L M A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2.
split; [apply (suma_assoc_1 _ _ _ D E F)|apply (suma_assoc_2 _ _ _ D E F)];
assumption.
Qed.

Lemma sams_nos__nts : forall A B C J,
  sumAnglesLessThanStraightAngle A B C C B J -> ~ sameSide B C A J ->
  ~ oppositeSides A B C J.
Proof.
intros A B C J [_ [_ [J' [HCongA [HNOS' [HNTS HCop]]]]]] HNOS HTS.
destruct (conga_distinct _ _ _ _ _ _ HCongA) as [_ [HCB [HJ'B _]]].
assert (HCop' : Coplanar C B J J')
  by (apply coplanar_trans_1 with A; Cop; apply two_sides_not_col in HTS; Col).
destruct (conga_cop__or_out_ts C B J J') as [HOut|HTS1];
[exact HCop'|assert_diffs; CongA| |].
- apply HNTS, l9_2, l9_8_2 with J; [Side|].
  apply invert_one_side, out_one_side; [|exact HOut].
  destruct HTS as [_ [HNCol _]]; left; Col.
- destruct HTS as [HNCol1 [HNCol2 _]].
  absurd (sameSide B C J J'); [apply l9_9, invert_two_sides, HTS1|].
  destruct HTS1 as [HNColJ [HNColJ' _]].
  exists A; split; apply cop_nos__ts; Col; Side;
  [apply coplanar_trans_1 with J'; Col; Cop|Cop].
Qed.

Lemma sams_assoc_1 : forall A B C D E F G H I A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' G H I ->
  sumAnglesLessThanStraightAngle A B C D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2 HSams3.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1)
as [HAB [HBC [HDE [HEF [HA'B' HB'C']]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2)
as [_ [_ [HGH [HHI [HD'E' HE'F']]]]].
destruct (out_dec E D F) as [HOutE|HNOutE].
- apply (conga2_sams__sams A' B' C' G H I); [| |exact HSams3].
  + apply conga_sym, (out546_suma__conga _ _ _ D E F); assumption.
  + apply (out213_suma__conga D E F); assumption.
- destruct (out_dec B A C) as [HOutB|HNOutB]; [apply out213__sams; auto|].
  destruct (out_dec H G I) as [HOutH|HNOutH].
  + apply (conga2_sams__sams A B C D E F); [CongA| |exact HSams1].
    apply (out546_suma__conga _ _ _ G H I); assumption.
  + assert (HNCol1 : ~ collinear A B C).
      {
      destruct HSams1 as [_ [[|HNBet] _]]; [contradiction|].
      intro; apply HNOutB, not_bet_out; assumption.
      }
    assert (HNCol2 : ~ collinear D E F).
      {
      destruct HSams2 as [_ [[|HNBet] _]]; [contradiction|].
      intro; apply HNOutE, not_bet_out; assumption.
      }
    assert (HNCol3 : ~ collinear A' B' C').
      {
      intro HCol; destruct (bet_dec A' B' C') as [HBet|HNBet].
      - destruct HSams3 as [_ [[|HNBet] _]]; contradiction.
      - apply HNOutB, (out_lea__out _ _ _ A' B' C');
        [apply not_bet_out; assumption|].
        apply (sams_suma__lea123789 _ _ _ D E F); assumption.
      }
    split; [exact HAB|split; [right; intro; apply HNCol1; Col|]].
    destruct HSams1 as [_ [_ [C1 [HCongA1 [HNOS1 [HNTS1 HCop1]]]]]].
    destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [_ [HC1B _]]].
    assert (HNColC1 : ~ collinear C B C1)
      by (apply (ncol_conga_ncol D E F); CongA).
    assert (HCongA2 : congruentAngles A B C1 A' B' C').
      {
      apply (suma2__conga A B C D E F); [|exact HSuma1].
      exists C1; split; [exact HCongA1|].
      split; [exact HNOS1|split; [exact HCop1|CongA]].
      }
    assert (HNColC1' : ~ collinear A B C1)
      by (apply (ncol_conga_ncol A' B' C'); CongA).
    assert (HSams4 : sumAnglesLessThanStraightAngle C B C1 G H I)
      by (apply (conga2_sams__sams D E F G H I); CongA).
    destruct HSams4 as [_ [_ [J [HCongA3 [HNOS2 [HNTS2 HCop2]]]]]].
    destruct (conga_distinct _ _ _ _ _ _ HCongA3) as [_ [_ [HJB _]]].
    assert (HNOS3 : ~ sameSide B C1 A J).
      {
      intro HOS; apply HNOS2, one_side_transitivity with A; [|exact HOS].
      apply invert_one_side, in_angle_one_side; [Col|Col|].
      apply l11_24, os_ts__inangle; [apply cop_nos__ts; Col; Cop|].
      apply cop_nts__os; [Cop|Col|Col|intro; apply HNTS1; Side].
      }
    exists J; split; [|split; [|split]].
    * apply (suma2__conga D E F G H I); [|exact HSuma2].
      apply (conga3_suma__suma C B C1 C1 B J C B J); [|CongA..].
      exists J; split; [CongA|split; [exact HNOS2|split; [Cop|CongA]]].
    * destruct (col_dec B C J) as [HColJ|HNColJ]; [apply col124__nos; Col|].
      apply l9_9, l9_2, (l9_8_2 _ _ C1); [apply l9_2, cop_nos__ts; Col; Cop|].
      apply cop_nts__os; [Cop|Col|Col|].
      intro; apply HNTS2, invert_two_sides; assumption.
    * intro HTS; apply (sams_nos__nts A B C1 J); [|exact HNOS3|].
      -- apply (conga2_sams__sams A' B' C' G H I); [CongA|CongA|exact HSams3].
      -- apply l9_8_2 with C; [exact HTS|].
         apply cop_nts__os; [Cop|Col|Col|exact HNTS1].
    * apply coplanar_pseudo_trans with C B C1; Cop.
Qed.

Lemma sams_assoc_2 : forall A B C D E F G H I A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  sumAnglesLessThanStraightAngle A B C D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' G H I.
Proof.
intros A B C D E F G H I A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2 HSams3.
apply sams_sym, (sams_assoc_1 G H I D E F A B C D' E' F'); SumA.
Qed.

Lemma sams_assoc : forall A B C D E F G H I A' B' C' D' E' F',
  sumAnglesLessThanStraightAngle A B C D E F ->
  sumAnglesLessThanStraightAngle D E F G H I ->
  sumAngles A B C D E F A' B' C' -> sumAngles D E F G H I D' E' F' ->
  (sumAnglesLessThanStraightAngle A' B' C' G H I <->
   sumAnglesLessThanStraightAngle A B C D' E' F').
Proof.
intros A B C D E F G H I A' B' C' D' E' F'
       HSams1 HSams2 HSuma1 HSuma2.
split; [apply (sams_assoc_1 _ _ _ D E F)|apply (sams_assoc_2 _ _ _ D E F)];
assumption.
Qed.

Lemma conga_sams_nos__nts : forall A B C D E F J,
  sumAnglesLessThanStraightAngle A B C D E F -> congruentAngles C B J D E F ->
  ~ sameSide B C A J -> ~ oppositeSides A B C J.
Proof.
intros A B C D E F J HSams HCongA.
destruct (sams_distincts _ _ _ _ _ _ HSams) as [HAB [HBC _]].
destruct (conga_distinct _ _ _ _ _ _ HCongA) as [_ [_ [HJB _]]].
apply sams_nos__nts, (conga2_sams__sams A B C D E F); CongA.
Qed.


(** If B <= B', E <= E' and B + E = B' + E', then B = B' and E = E' *)

Lemma sams_lea2_suma2__conga123 : forall A B C D E F G H I A' B' C' D' E' F',
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G H I ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' HLeA1 HLeA2 HSams HSuma HSuma'.
destruct (lea_distincts _ _ _ _ _ _ HLeA1) as [HAB [HCB [HA'B' HC'B']]].
destruct (lea_distincts _ _ _ _ _ _ HLeA2) as [HDE [HFE _]].
assert (HSams1 : sumAnglesLessThanStraightAngle A B C D E F)
  by (apply (sams_lea2__sams _ _ _ _ _ _ A' B' C' D' E' F'); assumption).
assert (HSams2 : sumAnglesLessThanStraightAngle A' B' C' D E F)
  by (apply (sams_lea2__sams _ _ _ _ _ _ A' B' C' D' E' F'); Lea).
apply (sams2_suma2__conga123 _ _ _ _ _ _ D E F G H I);
[exact HSams1|exact HSams2|exact HSuma|].
destruct (ex_suma A' B' C' D E F) as [G' [H' [I' HSuma'']]]; auto.
apply (conga3_suma__suma A' B' C' D E F G' H' I'); [exact HSuma''|CongA|CongA|].
apply lea_asym.
- apply (sams_lea456_suma2__lea A' B' C' D E F _ _ _ D' E' F'); assumption.
- apply (sams_lea123_suma2__lea A B C D E F _ _ _ A' B' C'); assumption.
Qed.

Lemma sams_lea2_suma2__conga456 : forall A B C D E F G H I A' B' C' D' E' F',
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G H I ->
  congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' HLeA1 HLeA2 HSams HSuma HSuma'.
apply (sams_lea2_suma2__conga123 _ _ _ A B C G H I _ _ _ A' B' C'); SumA.
Qed.

(** If B + E = E, then B = 0 *)

Lemma sams_suma__out213 : forall A B C D E F,
  sumAngles A B C D E F D E F -> sumAnglesLessThanStraightAngle A B C D E F ->
  onRay B A C.
Proof.
intros A B C D E F HSuma HSams.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC [HDE [HEF _]]]].
apply (l11_21_a D E D); [apply out_trivial; auto|].
apply sams_lea2_suma2__conga123 with D E F D E F D E F; Lea.
exists F; split; [CongA|split; [apply col123__nos; Col|split; [Cop|CongA]]].
Qed.

Lemma sams_suma__out546 : forall A B C D E F,
  sumAngles A B C D E F A B C -> sumAnglesLessThanStraightAngle A B C D E F ->
  onRay E D F.
Proof.
intros A B C D E F HSuma HSams.
apply sams_suma__out213 with A B C; [apply suma_sym|apply sams_sym]; assumption.
Qed.

(** If B < B' and E <= E', then B + E < B' + E' *)

Lemma sams_lea_lta123_suma2__lta :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G' H' I' ->
  lessThanAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       [HLeA1 HNCongA] HLeA2 HSams HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma')
as [HA'B' [HB'C' [HD'E' [HE'F' [HG'H' HH'I']]]]].
split; [apply (sams_lea2_suma2__lea A B C D E F _ _ _ A' B' C' D' E' F');
        assumption|].
intro HCongA; apply HNCongA.
apply (sams_lea2_suma2__conga123 _ _ _ D E F G H I _ _ _ D' E' F');
[assumption..|].
apply (conga3_suma__suma A' B' C' D' E' F' G' H' I'); CongA.
Qed.

Lemma sams_lea_lta456_suma2__lta :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A B C A' B' C' -> lessThanAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G' H' I' ->
  lessThanAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA HLtA HSams HSuma HSuma'.
apply (sams_lea_lta123_suma2__lta D E F A B C _ _ _ D' E' F' A' B' C'); SumA.
Qed.

Lemma sams_lta2_suma2__lta :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles A B C A' B' C' -> lessThanAngles D E F D' E' F' ->
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G' H' I' ->
  lessThanAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLtA1 HLtA2 HSams HSuma HSuma'.
apply (sams_lea_lta123_suma2__lta A B C D E F _ _ _ A' B' C' D' E' F');
[|apply lta__lea|..]; assumption.
Qed.

(** If E >= E' and B + E <= B' + E', then B <= B' *)

Lemma sams_lea2_suma2__lea123 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles D' E' F' D E F -> lessEqualAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessEqualAngles A B C A' B' C'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA1 HLeA2 HSams HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma') as [HA'B' [HB'C' _]].
destruct (lta_dec A' B' C' A B C) as [HLtA|HNLtA]; [|apply nlta__lea; auto].
exfalso; apply (lta__nlea G' H' I' G H I); [|exact HLeA2].
apply (sams_lea_lta123_suma2__lta A' B' C' D' E' F' _ _ _ A B C D E F);
assumption.
Qed.

Lemma sams_lea2_suma2__lea456 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A' B' C' A B C -> lessEqualAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessEqualAngles D E F D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA1 HLeA2 HSams HSuma HSuma'.
apply (sams_lea2_suma2__lea123 _ _ _ A B C G H I _ _ _ A' B' C' G' H' I');
SumA.
Qed.

(** If E > E' and B + E <= B' + E', then B < B' *)

Lemma sams_lea_lta456_suma2__lta123 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles D' E' F' D E F -> lessEqualAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles A B C A' B' C'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLtA HLeA HSams HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma') as [HA'B' [HB'C' _]].
destruct (lea_dec A' B' C' A B C) as [HLeA'|HNLeA]; [|apply nlea__lta; auto].
exfalso; apply (lta__nlea G' H' I' G H I); [|exact HLeA].
apply (sams_lea_lta456_suma2__lta A' B' C' D' E' F' _ _ _ A B C D E F);
assumption.
Qed.

Lemma sams_lea_lta123_suma2__lta456 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles A' B' C' A B C -> lessEqualAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles D E F D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLtA HLeA HSams HSuma HSuma'.
apply (sams_lea_lta456_suma2__lta123 _ _ _ A B C G H I _ _ _ A' B' C' G' H' I');
SumA.
Qed.

(** If E >= E' and B + E < B' + E', then B < B' *)

Lemma sams_lea_lta789_suma2__lta123 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles D' E' F' D E F -> lessThanAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles A B C A' B' C'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA HLtA HSams HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma') as [HA'B' [HB'C' _]].
destruct (lea_dec A' B' C' A B C) as [HLeA'|HNLeA]; [|apply nlea__lta; auto].
exfalso; apply (lea__nlta G' H' I' G H I); [|exact HLtA].
apply (sams_lea2_suma2__lea A' B' C' D' E' F' _ _ _ A B C D E F); assumption.
Qed.

Lemma sams_lea_lta789_suma2__lta456 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A' B' C' A B C -> lessThanAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles D E F D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLeA HLtA HSams HSuma HSuma'.
apply (sams_lea_lta789_suma2__lta123 _ _ _ A B C G H I _ _ _ A' B' C' G' H' I');
SumA.
Qed.

Lemma sams_lta2_suma2__lta123 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles D' E' F' D E F -> lessThanAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles A B C A' B' C'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLtA1 HLtA2 HSams HSuma HSuma'.
apply (sams_lea_lta789_suma2__lta123 _ _ _ D E F G H I _ _ _ D' E' F' G' H' I');
[apply lta__lea|..]; assumption.
Qed.

Lemma sams_lta2_suma2__lta456 :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles A' B' C' A B C -> lessThanAngles G H I G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F -> sumAngles A B C D E F G H I ->
  sumAngles A' B' C' D' E' F' G' H' I' -> lessThanAngles D E F D' E' F'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I'
       HLtA1 HLtA2 HSams HSuma HSuma'.
apply (sams_lea_lta789_suma2__lta456 A B C _ _ _ G H I A' B' C' _ _ _ G' H' I');
[apply lta__lea|..]; assumption.
Qed.

(** The sum of two angles of a triangle is less than a straight angle
    (three lemmas) *)

Lemma sams123231 : forall A B C,
  A <> B -> A <> C -> B <> C -> sumAnglesLessThanStraightAngle A B C B C A.
Proof.
intros A B C HAB HAC HBC.
destruct (symmetric_point_construction A B) as [A' [HBet HCong]].
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
apply (sams_chara _ _ _ _ _ _ A'); [auto|auto|exact HBet|].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A C B) as [HBet'|HNBet].
  + assert_diffs; apply conga__lea, conga_line; Between.
    apply (between_exchange3 A); Between.
  + apply l11_31_1; [apply l6_6, not_bet_out; Col|..]; auto.
- assert_diffs; apply lta__lea, l11_41_aux; Col; Between.
Qed.

Lemma col_suma__col : forall A B C D E F,
  collinear D E F -> sumAngles A B C B C A D E F -> collinear A B C.
Proof.
intros A B C D E F HCol HSuma.
destruct (col_dec A B C) as [|HNCol]; [trivial|exfalso].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [_ [HCA [HDE HEF]]]]].
destruct (bet_dec D E F) as [HBet|HNBet].
- destruct (symmetric_point_construction A B) as [P [HBet' HCong]].
  assert (HPB : P <> B) by (intro; treat_equalities; auto).
  assert (HLtA : lessThanAngles D E F A B P).
    {
    assert (HTS : oppositeSides B C A P) by (apply bet__ts; Col).
    apply (sams_lea_lta456_suma2__lta A B C B C A _ _ _ A B C C B P);
    [Lea| |SumA..].
    apply l11_41_aux; Col.
    }
  destruct HLtA as [HLeA HNCongA]; apply HNCongA; CongA.
- apply HNCol, col_permutation_3, out_col, (out_lea__out _ _ _ D E F);
  [apply not_bet_out; Col|].
  apply (sams_suma__lea456789 A B C); [exact HSuma|apply sams123231; auto].
Qed.

Lemma ncol_suma__ncol : forall A B C D E F,
  ~ collinear A B C -> sumAngles A B C B C A D E F -> ~ collinear D E F.
Proof.
intros A B C D E F HNCol HSuma HCol.
apply HNCol, col_suma__col with D E F; assumption.
Qed.


(** Sum of two right angles is a straight angle:
  90+90=180.
 *)

Lemma per2_suma__bet : forall A B C D E F G H I,
  rightAngle A B C -> rightAngle D E F -> sumAngles A B C D E F G H I ->
  betweenNonStrict G H I.
Proof.
intros A B C D E F G H I HPer1 HPer2 [A1 [HCongA1 [HNOS [HCop HCongA2]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HCB [HA1B [HDE HFE]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [HAB _]].
assert (HPer3 : rightAngle A1 B C) by (apply (l11_17 D E F); CongA).
apply (bet_conga__bet A B A1); [|exact HCongA2].
apply (col_two_sides_bet _ C).
- apply col_permutation_2, cop_per2__col with C; Cop.
- apply cop_nos__ts; Cop; apply per_not_col; auto.
Qed.

Lemma bet_per2__suma : forall A B C D E F G H I,
  A <> B -> B <> C -> D <> E -> E <> F -> G <> H -> H <> I ->
  rightAngle A B C -> rightAngle D E F -> betweenNonStrict G H I ->
  sumAngles A B C D E F G H I.
Proof.
intros A B C D E F G H I HAB HBC HDE HEF HGH HHI HPer1 HPer2 HBet.
destruct (ex_suma A B C D E F) as [G' [H' [I' HSuma]]]; auto.
apply conga3_suma__suma with A B C D E F G' H' I'; [exact HSuma|CongA|CongA|].
assert (HBet' : betweenNonStrict G' H' I')
  by (apply (per2_suma__bet A B C D E F); assumption).
assert_diffs; apply conga_line; auto.
Qed.

Lemma per2__sams : forall A B C D E F,
  A <> B -> B <> C -> D <> E -> E <> F -> rightAngle A B C ->
  rightAngle D E F -> sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F HAB HBC HDE HEF HPer1 HPer2.
destruct (ex_suma A B C D E F) as [G [H [I HSuma]]]; auto.
apply bet_suma__sams with G H I; [|apply (per2_suma__bet A B C D E F)];
assumption.
Qed.

(** If 90+x=180 then x=90. *)

Lemma bet_per_suma__per456 : forall A B C D E F G H I,
  rightAngle A B C -> betweenNonStrict G H I -> sumAngles A B C D E F G H I ->
  rightAngle D E F.
Proof.
intros A B C D E F G H I HPer HBet HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
destruct (symmetric_point_construction A B) as [A1 [HBet1 HCong]].
assert (HA1B : A1 <> B) by (intro; treat_equalities; auto).
assert (HNCol : ~ collinear A B C) by (apply per_not_col; auto).
apply (l11_17 A B C); [exact HPer|].
apply (sams2_suma2__conga456 A B C _ _ _ _ _ _ G H I); [| | |exact HSuma].
- apply (sams_chara _ _ _ _ _ _ A1); [auto|auto|exact HBet1|].
  apply conga__lea, conga_left_comm, l11_18_1; Between; Perp.
- destruct HSuma as [F1 [HCongA1 [HNOS [HCop HCongA2]]]].
  split; [exact HAB|split; [right; intro; apply HNCol; Col|]].
  exists F1; split; [exact HCongA1|split; [exact HNOS|split; [|exact HCop]]].
  intros [_ [HNCol1 _]]; apply HNCol1, col_permutation_2, bet_col.
  apply (bet_conga__bet G H I); CongA.
- destruct (ex_suma A B C A B C) as [G' [H' [I' HSuma']]]; auto.
  apply (conga3_suma__suma A B C A B C G' H' I'); [exact HSuma'|CongA|CongA|].
  assert (HBet' : betweenNonStrict G' H' I')
    by (apply (per2_suma__bet A B C A B C); assumption).
  assert_diffs; apply conga_line; auto.
Qed.

(** If x+90=180 then x=90. *)

Lemma bet_per_suma__per123 : forall A B C D E F G H I,
  rightAngle D E F -> betweenNonStrict G H I -> sumAngles A B C D E F G H I ->
  rightAngle A B C.
Proof.
intros A B C D E F G H I HPer HBet HSuma.
apply (bet_per_suma__per456 D E F _ _ _ G H I); SumA.
Qed.

(** If x+x=180 then x=90. *)

Lemma bet_suma__per : forall A B C D E F,
  betweenNonStrict D E F -> sumAngles A B C A B C D E F -> rightAngle A B C.
Proof.
intros A B C D E F HBet [A' [HCongA1 [_ [_ HCongA2]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HCB [HA'B [HAB _]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [_ [_ [HDE HFE]]]].
apply l8_2, (l11_18_2 _ _ _ A'); CongA.
apply (bet_conga__bet D E F); CongA.
Qed.

(** If x<90 then x+x<180 (two lemmas). *)

Lemma acute__sams : forall A B C,
  acute A B C -> sumAnglesLessThanStraightAngle A B C A B C.
Proof.
intros A B C HAcute.
destruct (acute_distincts _ _ _ HAcute) as [HAB HCB].
destruct (symmetric_point_construction A B) as [A' [HBet HCong]].
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
apply (sams_chara _ _ _ _ _ _ A'); [auto|auto|exact HBet|].
apply acute_obtuse__lta; [exact HAcute|].
apply obtuse_sym, (acute_bet__obtuse A); Between.
Qed.

Lemma acute_suma__nbet : forall A B C D E F,
  acute A B C -> sumAngles A B C A B C D E F -> ~ betweenNonStrict D E F.
Proof.
intros A B C D E F HAcute HSuma HBet.
destruct (acute_distincts _ _ _ HAcute) as [HAB HCB].
apply (nlta A B C), acute_per__lta; [exact HAcute|auto|auto|].
apply (bet_suma__per _ _ _ D E F); assumption.
Qed.

(** If x<90 and y<90 then x+y<180 (two lemmas). *)

Lemma acute2__sams : forall A B C D E F,
  acute A B C -> acute D E F -> sumAnglesLessThanStraightAngle A B C D E F.
Proof.
assert (Haux : forall A B C D E F, acute A B C -> lessEqualAngles D E F A B C ->
               sumAnglesLessThanStraightAngle A B C D E F).
  {
  intros A B C D E F HAcute HLeA.
  apply sams_lea2__sams with A B C A B C;
  [apply acute__sams, HAcute| |exact HLeA].
  destruct (acute_distincts _ _ _ HAcute) as [HAB HCB]; apply lea_refl; auto.
  }
intros A B C D E F HAcute1 HAcute2.
destruct (acute_distincts _ _ _ HAcute1) as [HAB HCB].
destruct (acute_distincts _ _ _ HAcute2) as [HDE HFE].
destruct (lea_total A B C D E F) as [HLeA|HLeA]; auto.
apply sams_sym, Haux; assumption.
Qed.

Lemma acute2_suma__nbet : forall A B C D E F G H I,
  acute A B C -> acute D E F -> sumAngles A B C D E F G H I ->
  ~ betweenNonStrict G H I.
Proof.
assert (Haux : forall A B C D E F G H I, acute A B C ->
               lessEqualAngles D E F A B C -> sumAngles A B C D E F G H I ->
               ~ betweenNonStrict G H I).
  {
  intros A B C D E F G H I HAcute HLeA HSuma HBet.
  destruct (acute_distincts _ _ _ HAcute) as [HAB HCB].
  destruct (ex_suma A B C A B C) as [A' [B' [C' HSuma']]]; auto.
  apply (acute_suma__nbet A B C A' B' C'); [exact HAcute|exact HSuma'|].
  apply (bet_lea__bet G H I); [exact HBet|].
  apply sams_lea2_suma2__lea with A B C D E F A B C A B C;
  [apply lea_refl; auto|exact HLeA|apply acute__sams, HAcute|exact HSuma|
   exact HSuma'].
  }
intros A B C D E F G H I HAcute1 HAcute2 HSuma.
destruct (acute_distincts _ _ _ HAcute1) as [HAB HCB].
destruct (acute_distincts _ _ _ HAcute2) as [HDE HFE].
destruct (lea_total A B C D E F) as [HLeA|HLeA]; auto.
- apply (Haux D E F A B C); [assumption|assumption|apply suma_sym, HSuma].
- apply (Haux A B C D E F); assumption.
Qed.

(** If x<90 then x+90<180 (two lemmas) *)

Lemma acute_per__sams : forall A B C D E F,
  A <> B -> B <> C -> rightAngle A B C -> acute D E F ->
  sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F HAB HBC HPer HAcute.
destruct (acute_distincts _ _ _ HAcute) as [HDE HFE].
apply sams_lea2__sams with A B C A B C;
[apply per2__sams; auto|apply lea_refl; auto|apply acute_per__lta; auto].
Qed.

Lemma acute_per_suma__nbet : forall A B C D E F G H I,
  rightAngle A B C -> acute D E F -> sumAngles A B C D E F G H I ->
  ~ betweenNonStrict G H I.
Proof.
intros A B C D E F G H I HPer HAcute HSuma HBet.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (nlta G H I).
apply sams_lea_lta456_suma2__lta with A B C D E F A B C A B C;
[Lea|apply acute_per__lta; auto|apply per2__sams; auto|exact HSuma|
 apply bet_per2__suma; auto].
Qed.

(** If x>90 then x+x>180. *)

Lemma obtuse__nsams : forall A B C,
  obtuse A B C -> ~ sumAnglesLessThanStraightAngle A B C A B C.
Proof.
intros A B C HObtuse HSams.
destruct (obtuse_distincts _ _ _ HObtuse) as [HAB HCB].
destruct (symmetric_point_construction A B) as [A' [HBet HCong]].
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
apply (nlta A B C), (lea123456_lta__lta _ _ _ A' B C).
- apply lea_right_comm, (sams_chara A); [auto|auto|exact HBet|exact HSams].
- apply acute_obtuse__lta; [|exact HObtuse].
  apply (bet_obtuse__acute A); Between.
Qed.

(** If x+x<180 then x<90. *)

Lemma nbet_sams_suma__acute : forall A B C D E F,
  ~ betweenNonStrict D E F -> sumAnglesLessThanStraightAngle A B C A B C ->
  sumAngles A B C A B C D E F -> acute A B C.
Proof.
intros A B C D E F HNBet HSams HSuma.
destruct (sams_distincts _ _ _ _ _ _ HSams) as [HAB [HBC _]].
destruct (angle_partition A B C) as [HAcute|[HPer|HObtuse]];
[exact HAcute|exfalso..].
- apply HNBet, (per2_suma__bet A B C A B C); assumption.
- apply (obtuse__nsams A B C); assumption.
Qed.

(** If x+x>180 then x>90. *)

Lemma nsams__obtuse : forall A B C,
  A <> B -> B <> C -> ~ sumAnglesLessThanStraightAngle A B C A B C ->
  obtuse A B C.
Proof.
intros A B C HAB HBC HNSams.
destruct (angle_partition A B C) as [HAcute|[HPer|HObtuse]];
[exfalso..|exact HObtuse].
- apply HNSams, acute__sams, HAcute.
- apply HNSams, per2__sams; auto.
Qed.

(** If doubling two acute angles makes the same result, then these angles are
    congruent *)

Lemma sams2_suma2__conga : forall A B C D E F A' B' C',
  sumAnglesLessThanStraightAngle A B C A B C -> sumAngles A B C A B C D E F ->
  sumAnglesLessThanStraightAngle A' B' C' A' B' C' ->
  sumAngles A' B' C' A' B' C' D E F -> congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F A' B' C' HSams HSuma HSams' HSuma'.
destruct (sams_distincts _ _ _ _ _ _ HSams) as [HAB [HBC _]].
destruct (sams_distincts _ _ _ _ _ _ HSams') as [HA'B' [HB'C' _]].
destruct (lea_total A B C A' B' C') as [HLeA|HLeA]; auto.
- apply (sams_lea2_suma2__conga123 _ _ _ A B C D E F _ _ _ A' B' C');
  assumption.
- apply conga_sym, (sams_lea2_suma2__conga123 _ _ _ A' B' C' D E F _ _ _ A B C);
  assumption.
Qed.

Lemma acute2_suma2__conga : forall A B C D E F A' B' C',
  acute A B C -> sumAngles A B C A B C D E F -> acute A' B' C' ->
  sumAngles A' B' C' A' B' C' D E F -> congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F A' B' C' HAcute HSuma HAcute' HSuma'.
apply (sams2_suma2__conga A B C D E F); try apply acute__sams; assumption.
Qed.

(** Sum of two straight angles is a null angle *)

Lemma bet2_suma__out : forall A B C D E F G H I,
  betweenNonStrict A B C -> betweenNonStrict D E F ->
  sumAngles A B C D E F G H I -> onRay H G I.
Proof.
intros A B C D E F G H I HBet1 HBet2 HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [HAB [HBC [HDE [HEF [HGH HHI]]]]].
apply (eq_conga_out A B), (suma2__conga A B C D E F); [|exact HSuma].
exists A; split; [apply conga_line; Between; auto|].
split; [apply col123__nos; Col|split; [Cop|CongA]].
Qed.

(** Sum of two degenerate angles is degenerate *)

Lemma col2_suma__col : forall A B C D E F G H I,
  collinear A B C -> collinear D E F -> sumAngles A B C D E F G H I ->
  collinear G H I.
Proof.
intros A B C D E F G H I HCol1 HCol2 HSuma.
destruct (bet_dec A B C) as [HBet1|HNBet1].
- destruct (bet_dec D E F) as [HBet2|HNBet2].
  + apply col_permutation_4, out_col, (bet2_suma__out A B C D E F); assumption.
  + apply (col_conga_col A B C); [exact HCol1|].
    apply out546_suma__conga with D E F; [exact HSuma|].
    apply not_bet_out; assumption.
- apply (col_conga_col D E F); [exact HCol2|].
  apply (out213_suma__conga A B C); [exact HSuma|apply not_bet_out; assumption].
Qed.

(** The sum of two supplementary angles is a flat angle (two lemmas) *)

Lemma suma_suppa__bet : forall A B C D E F G H I,
  supplementary A B C D E F -> sumAngles A B C D E F G H I ->
  betweenNonStrict G H I.
Proof.
intros A B C D E F G H I [HAB [A' [HBet HCongA1]]]
       [A'' [HCongA2 [HNOS [HCop HCongA3]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HDE [HFE [HCB HA'B]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [_ [HA''B _]]].
apply (bet_conga__bet A B A''); [|exact HCongA3].
apply between_symmetry, l6_2 with A'; Between.
destruct (conga_cop__or_out_ts C B A' A'') as [HOut|HTS];
[apply coplanar_perm_3, col_cop__cop with A; Col; Cop|
 apply conga_trans with D E F; CongA|exact HOut|].
exfalso; apply HNOS; exists A'; split; [|Side].
destruct HTS as [HNCol1 [HNCol2 _]].
repeat split; [intro; apply HNCol1; ColR|Col|exists B; split; Col].
Qed.

Lemma bet_suppa__suma : forall A B C D E F G H I,
  G <> H -> H <> I -> supplementary A B C D E F -> betweenNonStrict G H I ->
  sumAngles A B C D E F G H I.
Proof.
intros A B C D E F G H I HGH HHI HSuppA HBet.
destruct (ex_suma A B C D E F) as [G' [H' [I' HSuma]]]; [assert_diffs; auto..|].
apply (conga3_suma__suma A B C D E F G' H' I');
[exact HSuma|assert_diffs; CongA|assert_diffs; CongA|].
assert (HBet' : betweenNonStrict G' H' I')
  by (apply (suma_suppa__bet A B C D E F); assumption).
assert_diffs; apply conga_line; auto.
Qed.

(** If the sum of two angles is a flat angle, then they are supplementary *)

Lemma bet_suma__suppa : forall A B C D E F G H I,
  sumAngles A B C D E F G H I -> betweenNonStrict G H I ->
  supplementary A B C D E F.
Proof.
intros A B C D E F G H I [A' [HCongA1 [_ [_ HCongA2]]]] HBet.
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [HCB [HA'B [HDE HFE]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [HAB [_ [HGH HIH]]]].
split; [exact HAB|exists A'; split; [|CongA]].
apply (bet_conga__bet G H I); CongA.
Qed.

(** The sum of two angles is equal to the sum of their two supplementary
    angles *)

Lemma bet2_suma__suma : forall A B C D E F G H I A' D',
  A' <> B -> D' <> E -> betweenNonStrict A B A' -> betweenNonStrict D E D' ->
  sumAngles A B C D E F G H I -> sumAngles A' B C D' E F G H I.
Proof.
intros A B C D E F G H I A' D' HA'B HD'E HBet1 HBet2
       [J [HJ1 [HJ2 [HJ3 HJ4]]]].
destruct (segment_construction C B B C) as [C' [HBet3 HCong]].
destruct (conga_distinct _ _ _ _ _ _ HJ1) as [_ [HCB [HJB [HDE HFE]]]].
destruct (conga_distinct _ _ _ _ _ _ HJ4) as [_ [HAB [_ [HGH HIH]]]].
assert (HC'B : C' <> B) by (intro; treat_equalities; auto).
apply (conga3_suma__suma A B C' D' E F G H I); [|apply l11_14; Between|CongA..].
exists J; split; [apply l11_13 with C D; Between|].
split; [intro; apply HJ2, col_one_side with C'; Col|split; [|exact HJ4]].
apply coplanar_perm_3, col_cop__cop with C; Col; Cop.
Qed.

Lemma suma_suppa2__suma : forall A B C D E F G H I A' B' C' D' E' F',
  supplementary A B C A' B' C' -> supplementary D E F D' E' F' ->
  sumAngles A B C D E F G H I -> sumAngles A' B' C' D' E' F' G H I.
Proof.
intros A B C D E F G H I A' B' C' D' E' F'
       [HAB [A0 [HBet1 HCongA1]]] [HDE [D0 [HBet2 HCongA2]]] HSuma.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma)
as [_ [HBC [_ [HEF [HGH HHI]]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA1) as [_ [_ [_ [_ HA0B]]]].
destruct (conga_distinct _ _ _ _ _ _ HCongA2) as [_ [_ [_ [_ HD0E]]]].
apply (conga3_suma__suma A0 B C D0 E F G H I); [|CongA..].
apply bet2_suma__suma with A D; auto.
Qed.

(** If doubling two obtuse angles makes the same result, then these angles are
    congruent *)

Lemma suma2_obtuse2__conga : forall A B C D E F A' B' C',
  obtuse A B C -> sumAngles A B C A B C D E F -> obtuse A' B' C' ->
  sumAngles A' B' C' A' B' C' D E F -> congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F A' B' C' HObtuse HSuma HObtuse' HSuma'.
destruct (obtuse_distincts _ _ _ HObtuse) as [HAB HCB].
destruct (obtuse_distincts _ _ _ HObtuse') as [HA'B' HC'B'].
destruct (segment_construction A B A B) as [A0 [HBet1 HCong1]].
destruct (segment_construction A' B' A' B') as [A0' [HBet2 HCong2]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
assert (HA0'B' : A0' <> B') by (intro; treat_equalities; auto).
apply l11_13 with A0 A0'; [|Between..].
apply acute2_suma2__conga with D E F.
- apply (bet_obtuse__acute A); auto.
- apply bet2_suma__suma with A A; auto.
- apply (bet_obtuse__acute A'); auto.
- apply bet2_suma__suma with A' A'; auto.
Qed.

(** If doubling two angles makes the same result, then they are either
    congruent or supplementary *)

Lemma bet_suma2__or_conga : forall A B C D E F A' B' C' A0,
  A0 <> B -> betweenNonStrict A B A0 -> sumAngles A B C A B C D E F ->
  sumAngles A' B' C' A' B' C' D E F ->
  congruentAngles A B C A' B' C' \/ congruentAngles A0 B C A' B' C'.
Proof.
intros A B C D E F A' B' C' A0 HA0B HBet HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
assert (Haux : forall X Y Z, acute X Y Z -> sumAngles X Y Z X Y Z D E F ->
               congruentAngles A B C X Y Z \/ congruentAngles A0 B C X Y Z).
  {
  intros X Y Z HAcute' HSuma''.
  destruct (angle_partition A B C) as [HAcute|[HPer|HObtuse]].
  - left; apply acute2_suma2__conga with D E F; assumption.
  - exfalso; apply (acute_suma__nbet X Y Z D E F); [assumption|assumption|].
    apply (per2_suma__bet A B C A B C); assumption.
  - right; apply acute2_suma2__conga with D E F;
    [|apply bet2_suma__suma with A A; auto|assumption|assumption].
    apply (bet_obtuse__acute A); auto.
  }
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma') as [HA'B' [HB'C' _]].
destruct (angle_partition A' B' C') as [HAcute|[HPer|HObtuse]];
[apply Haux; assumption| |].
- left; apply l11_16; auto.
  apply bet_suma__per with D E F; [|exact HSuma].
  apply (per2_suma__bet A' B' C' A' B' C'); assumption.
- destruct (segment_construction A' B' A' B') as [A0' [HBet' HCong']].
  assert (HA0'B' : A0' <> B') by (intro; treat_equalities; auto).
  destruct (Haux A0' B' C') as [HCongA|HCongA].
  + apply (bet_obtuse__acute A'); auto.
  + apply bet2_suma__suma with A' A'; auto.
  + right; apply l11_13 with A A0'; Between.
  + left; apply l11_13 with A0 A0'; Between.
Qed.

Lemma suma2__or_conga_suppa : forall A B C A' B' C' D E F ,
  sumAngles A B C A B C D E F -> sumAngles A' B' C' A' B' C' D E F ->
  congruentAngles A B C A' B' C' \/ supplementary A B C A' B' C'.
Proof.
intros A B C A' B' C' D E F HSuma HSuma'.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma) as [HAB [HBC _]].
destruct (segment_construction A B A B) as [A0 [HBet HCong]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
destruct (bet_suma2__or_conga A B C D E F A' B' C' A0) as [HCongA|HCongA];
[assumption..|left; exact HCongA|].
right; split; [exact HAB|exists A0; split; CongA].
Qed.


(** Basic properties about the sum of the angles of a triangle *)

Lemma ex_trisuma : forall A B C,
  A <> B -> B <> C -> A <> C ->
  exists D E F, sumAnglesTriangleCongruent A B C D E F.
Proof.
intros A B C HAB HBC HAC.
destruct (ex_suma A B C B C A) as [G [H [I HSuma1]]]; auto.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1)
as [_ [_ [_ [_ [HGH HHI]]]]].
destruct (ex_suma G H I C A B) as [D [E [F HSuma2]]]; auto.
exists D, E, F, G, H, I; split; assumption.
Qed.

Lemma trisuma_perm_231 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent B C A D E F.
Proof.
intros A B C D E F [A1 [B1 [C1 [HSuma1 HSuma2]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1) as [HAB [HBC [_ [HCA _]]]].
destruct (ex_suma B C A C A B) as [B2 [C2 [A2 HSuma3]]]; auto.
exists B2, C2, A2; split; [exact HSuma3|].
apply suma_sym, (suma_assoc A B C B C A C A B D E F A1 B1 C1 B2 C2 A2);
try apply sams123231; auto.
Qed.

Lemma trisuma_perm_312 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent C A B D E F.
Proof.
intros A B C D E F HTri; do 2 apply trisuma_perm_231; exact HTri.
Qed.

Lemma trisuma_perm_321 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent C B A D E F.
Proof.
intros A B C D E F [A1 [B1 [C1 [HSuma1 HSuma2]]]].
apply suma_sym in HSuma2.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1) as [HAB [HBC [_ [HCA _]]]].
destruct (ex_suma C A B A B C) as [C2 [A2 [B2 HSuma3]]]; auto.
exists C2, A2, B2; split; [SumA|].
apply suma_middle_comm.
apply (suma_assoc C A B A B C B C A D E F C2 A2 B2 A1 B1 C1);
try apply sams123231; auto.
Qed.

Lemma trisuma_perm_213 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent B A C D E F.
Proof.
intros A B C D E F HTri; apply trisuma_perm_321, trisuma_perm_312, HTri.
Qed.

Lemma trisuma_perm_132 : forall A B C D E F,
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent A C B D E F.
Proof.
intros A B C D E F HTri; apply trisuma_perm_321, trisuma_perm_231, HTri.
Qed.

Lemma conga_trisuma__trisuma : forall A B C D E F D' E' F',
  sumAnglesTriangleCongruent A B C D E F -> congruentAngles D E F D' E' F' ->
  sumAnglesTriangleCongruent A B C D' E' F'.
Proof.
intros A B C D E F D' E' F' [G [H [I [HSuma1 HSuma2]]]] HCongA.
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2)
as [HGH [HHI [HCA [HAB _]]]].
exists G, H, I; split; [exact HSuma1|].
apply (conga3_suma__suma G H I C A B D E F); CongA.
Qed.

Lemma trisuma2__conga : forall A B C D E F D' E' F',
  sumAnglesTriangleCongruent A B C D E F ->
  sumAnglesTriangleCongruent A B C D' E' F' -> congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F D' E' F'
       [G [H [I [HSuma1 HSuma2]]]] [G' [H' [I' [HSuma1' HSuma2']]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2')
as [HG'H' [HH'I' [HCA [HAB [HD'E' HE'F']]]]].
apply (suma2__conga G H I C A B); [exact HSuma2|].
apply (conga3_suma__suma G' H' I' C A B D' E' F');
[exact HSuma2'| |CongA|CongA].
apply (suma2__conga A B C B C A); assumption.
Qed.

Lemma conga3_trisuma__trisuma : forall A B C D E F A' B' C',
  sumAnglesTriangleCongruent A B C D E F -> similarTriangles A B C A' B' C' ->
  sumAnglesTriangleCongruent A' B' C' D E F.
Proof.
intros A B C D E F A' B' C' [G [H [I [HSuma1 HSuma2]]]]
  [HCongA1 [HCongA2 HCongA3]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1) as [_ [_ [_ [_ [HGH HHI]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2) as [_ [_ [_ [_ [HDE HEF]]]]].
exists G, H, I; split.
- apply (conga3_suma__suma A B C B C A G H I); CongA.
- apply (conga3_suma__suma G H I C A B D E F); CongA.
Qed.

(** The sum of the angles of a degenerate triangle is a straight angle *)

Lemma col_trisuma__bet : forall A B C P Q R,
  collinear A B C -> sumAnglesTriangleCongruent A B C P Q R ->
  betweenNonStrict P Q R.
Proof.
intros A B C P Q R HCol [D [E [F [HSuma1 HSuma2]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma1)
as [HAB [HBC [_ [HCA [HDE HEF]]]]].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HSuma2)
as [_ [_ [_ [_ [HPQ HQR]]]]].
destruct HCol as [HBet|[HBet|HBet]].
- apply (bet_conga__bet A B C); [exact HBet|].
  apply (conga_trans _ _ _ D E F).
  + apply (out546_suma__conga _ _ _ B C A); try apply bet_out; Between.
  + apply (out546_suma__conga _ _ _ C A B); try apply l6_6, bet_out; auto.
- apply (bet_conga__bet B C A); [exact HBet|].
  apply (conga_trans _ _ _ D E F).
  + apply (out213_suma__conga A B C); try apply l6_6, bet_out; auto.
  + apply (out546_suma__conga _ _ _ C A B); try apply bet_out; Between.
- apply (bet_conga__bet C A B); [exact HBet|].
  apply (out213_suma__conga D E F); [exact HSuma2|].
  apply (l11_21_a B C A); [apply l6_6, bet_out; auto|].
  apply (out213_suma__conga A B C); try apply bet_out; Between.
Qed.

(** Decidability properties *)

Lemma suma_dec : forall A B C D E F G H I,
  sumAngles A B C D E F G H I \/ ~ sumAngles A B C D E F G H I.
Proof.
intros A B C D E F G H I.
destruct (eq_dec_points A B) as [|HAB];
[subst; right; intro; assert_diffs; auto|].
destruct (eq_dec_points C B) as [|HCB];
[subst; right; intro; assert_diffs; auto|].
destruct (eq_dec_points D E) as [|HDE];
[subst; right; intro; assert_diffs; auto|].
destruct (eq_dec_points F E) as [|HFE];
[subst; right; intro; assert_diffs; auto|].
destruct (ex_suma A B C D E F) as [G' [H' [I' HSuma]]]; auto.
destruct (conga_dec G H I G' H' I') as [HCongA|HNCongA].
- left; apply (conga3_suma__suma A B C D E F G' H' I'); CongA.
- right; intro HSuma'; apply HNCongA, (suma2__conga A B C D E F); assumption.
Qed.

Lemma sams_dec : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F \/
  ~ sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F.
destruct (eq_dec_points A B) as [|HAB];
[subst; right; intro; assert_diffs; auto|].
destruct (symmetric_point_construction A B) as [A' [HBet HCong]].
assert (HA'B : A' <> B) by (intro; treat_equalities; auto).
destruct (lea_dec D E F C B A') as [HLeA|HNLeA].
- left; apply (sams_chara _ _ _ _ _ _ A'); assumption.
- right; intro HSams; apply HNLeA, (sams_chara A); assumption.
Qed.

Lemma trisuma_dec : forall A B C P Q R,
  sumAnglesTriangleCongruent A B C P Q R \/
  ~ sumAnglesTriangleCongruent A B C P Q R.
Proof.
intros A B C P Q R.
destruct (eq_dec_points A B) as [|HAB];
[subst; right; intros [D [E [F []]]]; assert_diffs; auto|].
destruct (eq_dec_points B C) as [|HBC];
[subst; right; intros [D [E [F []]]]; assert_diffs; auto|].
destruct (eq_dec_points A C) as [|HAC];
[subst; right; intros [D [E [F []]]]; assert_diffs; auto|].
destruct (ex_trisuma A B C) as [D [E [F HTri]]]; auto.
destruct (conga_dec D E F P Q R) as [HCongA|HNCongA].
- left; apply conga_trisuma__trisuma with D E F; assumption.
- right; intro HTri'; apply HNCongA, (trisuma2__conga A B C); assumption.
Qed.


(** * Sums of angles without overflow

    The lemmas below restate the basic properties of the sum of angles for
    sums which do not exceed a straight angle ([sumAnglesProper]). *)

Lemma sumAnglesProper_distincts : forall A B C D E F G H I,
  sumAnglesProper A B C D E F G H I ->
  A <> B /\ B <> C /\ D <> E /\ E <> F /\ G <> H /\ H <> I.
Proof.
intros A B C D E F G H I [_ HSuma].
apply (suma_distincts A B C D E F G H I HSuma).
Qed.

Lemma sams__ex_sumAnglesProper : forall A B C D E F,
  sumAnglesLessThanStraightAngle A B C D E F ->
  exists G H I, sumAnglesProper A B C D E F G H I.
Proof.
intros A B C D E F HIsi.
destruct (sams_distincts A B C D E F HIsi) as [HAB [HBC [HDE HEF]]].
destruct (ex_suma A B C D E F) as [G [H [I HSuma]]]; [assumption..|].
exists G, H, I; split; assumption.
Qed.

Lemma sumAnglesProper_comm : forall A B C D E F G H I,
  sumAnglesProper A B C D E F G H I -> sumAnglesProper D E F A B C G H I.
Proof.
intros A B C D E F G H I [HIsi HSuma].
split; [apply sams_sym|apply suma_sym]; assumption.
Qed.

Lemma conga3_sumAnglesProper__sumAnglesProper :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  sumAnglesProper A B C D E F G H I ->
  congruentAngles A B C A' B' C' -> congruentAngles D E F D' E' F' ->
  congruentAngles G H I G' H' I' ->
  sumAnglesProper A' B' C' D' E' F' G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I' [HIsi HSuma]
  HCongA1 HCongA2 HCongA3.
split; [apply (conga2_sams__sams A B C D E F)
       |apply (conga3_suma__suma A B C D E F G H I)]; assumption.
Qed.

(** The sum of two angles is unique up to congruence. *)

Lemma sumAnglesProper2__conga : forall A B C D E F G H I G' H' I',
  sumAnglesProper A B C D E F G H I -> sumAnglesProper A B C D E F G' H' I' ->
  congruentAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I G' H' I' [_ HSuma] [_ HSuma'].
apply (suma2__conga A B C D E F); assumption.
Qed.

(** Each angle is smaller than the sum. *)

Lemma sumAnglesProper__lea123789 : forall A B C D E F G H I,
  sumAnglesProper A B C D E F G H I -> lessEqualAngles A B C G H I.
Proof.
intros A B C D E F G H I [HIsi HSuma].
apply (sams_suma__lea123789 A B C D E F); assumption.
Qed.

Lemma sumAnglesProper__lea456789 : forall A B C D E F G H I,
  sumAnglesProper A B C D E F G H I -> lessEqualAngles D E F G H I.
Proof.
intros A B C D E F G H I [HIsi HSuma].
apply (sams_suma__lea456789 A B C D E F); assumption.
Qed.

(** Cancellation. *)

Lemma sumAnglesProper2__conga123 : forall A B C A' B' C' D E F G H I,
  sumAnglesProper A B C D E F G H I -> sumAnglesProper A' B' C' D E F G H I ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' D E F G H I [HIsi HSuma] [HIsi' HSuma'].
apply (sams2_suma2__conga123 A B C A' B' C' D E F G H I); assumption.
Qed.

Lemma sumAnglesProper2__conga456 : forall A B C D E F D' E' F' G H I,
  sumAnglesProper A B C D E F G H I -> sumAnglesProper A B C D' E' F' G H I ->
  congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F D' E' F' G H I [HIsi HSuma] [HIsi' HSuma'].
apply (sams2_suma2__conga456 A B C D E F D' E' F' G H I); assumption.
Qed.

(** Monotonicity: if the larger sum does not overflow, then neither does the
    smaller one, and the sums are ordered as their terms. *)

Lemma lea2_sumAnglesProper__sams :
  forall A B C D E F A' B' C' D' E' F' G' H' I',
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAnglesProper A' B' C' D' E' F' G' H' I' ->
  sumAnglesLessThanStraightAngle A B C D E F.
Proof.
intros A B C D E F A' B' C' D' E' F' G' H' I' HLea1 HLea2 [HIsi _].
apply (sams_lea2__sams A B C D E F A' B' C' D' E' F'); assumption.
Qed.

Lemma lea2_sumAnglesProper2__lea :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAngles A B C D E F G H I -> sumAnglesProper A' B' C' D' E' F' G' H' I' ->
  lessEqualAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I' HLea1 HLea2 HSuma
  [HIsi HSuma'].
apply (sams_lea2_suma2__lea A B C D E F G H I A' B' C' D' E' F');
  assumption.
Qed.

Lemma lea_lta123_sumAnglesProper2__lta :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessThanAngles A B C A' B' C' -> lessEqualAngles D E F D' E' F' ->
  sumAngles A B C D E F G H I -> sumAnglesProper A' B' C' D' E' F' G' H' I' ->
  lessThanAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I' HLta HLea HSuma
  [HIsi HSuma'].
apply (sams_lea_lta123_suma2__lta A B C D E F G H I A' B' C' D' E' F');
  assumption.
Qed.

Lemma lea_lta456_sumAnglesProper2__lta :
  forall A B C D E F G H I A' B' C' D' E' F' G' H' I',
  lessEqualAngles A B C A' B' C' -> lessThanAngles D E F D' E' F' ->
  sumAngles A B C D E F G H I -> sumAnglesProper A' B' C' D' E' F' G' H' I' ->
  lessThanAngles G H I G' H' I'.
Proof.
intros A B C D E F G H I A' B' C' D' E' F' G' H' I' HLea HLta HSuma
  [HIsi HSuma'].
apply (sams_lea_lta456_suma2__lta A B C D E F G H I A' B' C' D' E' F');
  assumption.
Qed.

(** Associativity: (ABC + DEF) + GHI = ABC + (DEF + GHI), the left-hand side
    being defined if and only if the right-hand side is. *)

Lemma sumAnglesProper_assoc :
  forall A B C D E F G H I K L M A' B' C' D' E' F',
  sumAnglesProper A B C D E F A' B' C' ->
  sumAnglesProper D E F G H I D' E' F' ->
  (sumAnglesProper A' B' C' G H I K L M <->
   sumAnglesProper A B C D' E' F' K L M).
Proof.
intros A B C D E F G H I K L M A' B' C' D' E' F' [HIsi1 HSuma1]
  [HIsi2 HSuma2].
split; intros [HIsi HSuma]; split;
  first [apply (sams_assoc A B C D E F G H I A' B' C' D' E' F')
        |apply (suma_assoc A B C D E F G H I K L M A' B' C' D' E' F')];
  assumption.
Qed.

(** Two angles whose doubles are congruent (without overflow) are congruent. *)

Lemma sumAnglesProper2__conga_double : forall A B C D E F A' B' C',
  sumAnglesProper A B C A B C D E F ->
  sumAnglesProper A' B' C' A' B' C' D E F ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F A' B' C' [HIsi HSuma] [HIsi' HSuma'].
apply (sams2_suma2__conga A B C D E F A' B' C'); assumption.
Qed.

End Suma_2.

#[global]
Hint Resolve per2__sams acute2__sams acute_per__sams sams123231 bet_suppa__suma
             trisuma_perm_231 trisuma_perm_312 trisuma_perm_321 trisuma_perm_213
             trisuma_perm_132 : suma.

#[global]
Hint Unfold sumAnglesProper : suma.