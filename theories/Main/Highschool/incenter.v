Require Export GeoCoq.Main.Highschool.bisector.
Require Export GeoCoq.Main.Tarski_dev.Ch13_1_projections.

Section InCenter.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition incenterNdg I A B C :=
  ~ collinear A B C /\ congruentAngles B A I I A C /\
  congruentAngles A B I I B C /\ congruentAngles A C I I C B.

(** Proof of the existence of the incenter of a triangle: the bisectors from
    A and B meet at X, which is at equal distances of the three sides, hence
    on the bisector from C. *)

Lemma incenter_exists_inangle : forall A B C,
  ~ collinear A B C ->
  exists I, incenterNdg I A B C /\
            insideAngle I A B C /\ insideAngle I B A C /\ insideAngle I A C B.
Proof.
intros A B C HNCol.
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
destruct (bisector_existence A B C) as [IB [HInB HCongaB]]; [auto..|].
destruct (bisector_existence B A C) as [IA [HInA HCongaA]]; [auto..|].
assert (Hdup := HInB); destruct Hdup as [_ [_ [HIBB [XB [HBetB [HXB|HOutB]]]]]];
[subst; exfalso; apply HNCol; Col|].
assert (Hdup := HInA); destruct Hdup as [_ [_ [HIAA [XA [HBetA [HXA|HOutA]]]]]];
[subst; exfalso; apply HNCol; Col|].
destruct (inner_pasch A B C XB XA HBetB HBetA) as [X [HBet1 HBet2]].
assert (HXAB : XA <> B)
  by (intro; subst; assert (collinear B A C) by col_with_conga; Col).
assert (HXBA : XB <> A) by (intro; subst; apply HNCol; col_with_conga).
assert (HXA : X <> A) by (intro; subst; apply HNCol; col_with_conga).
assert (HXB : X <> B)
  by (intro; subst; assert (collinear B A C) by col_with_conga; Col).
assert (HNCol1 : ~ collinear A B X) by (intro; apply HNCol; col_with_conga).
assert (HNCol2 : ~ collinear A C X)
  by (intro; assert (collinear C A B) by col_with_conga; Col).
assert (HNCol3 : ~ collinear B C X)
  by (intro; assert (collinear C B A) by col_with_conga; Col).
destruct (l8_18_existence A B X) as [HC [HCol1 HPerp1]]; [assumption|].
destruct (l8_18_existence A C X) as [HB [HCol2 HPerp2]]; [assumption|].
destruct (l8_18_existence B C X) as [HA [HCol3 HPerp3]]; [assumption|].
assert (HOut1 : onRay A X IA)
  by (apply l6_7 with XA; [apply bet_out; Between|assumption]).
assert (HOut2 : onRay B X IB)
  by (apply l6_7 with XB; [apply bet_out; Between|assumption]).
assert (HConga1 : congruentAngles B A X X A C)
  by (apply (l11_10 B A IA IA A C); Out).
assert (HConga2 : congruentAngles A B X X B C)
  by (apply (l11_10 A B IB IB B C); Out).
assert (HCop : Coplanar C A B X) by (exists XB; left; split; Col).
assert (HCong1 : congruent X HB X HC)
  by (apply (bisector_perp_equality C A B X HB HC); Col; Perp; CongA).
assert (HCong2 : congruent X HC X HA)
  by (apply (bisector_perp_equality A B C X HC HA); Col; Cop).
assert (HIn1 : insideAngle X A B C).
  {
  repeat split; auto.
  exists XB; split; [assumption|right; apply l6_6, bet_out; Between].
  }
assert (HIn2 : insideAngle X B A C).
  {
  repeat split; auto.
  exists XA; split; [assumption|right; apply l6_6, bet_out; Between].
  }
assert (HIn3 : insideAngle X A C B).
  {
  apply os2__inangle.
  - apply one_side_symmetry, in_angle_one_side; Col.
    apply l11_24, HIn2.
  - apply one_side_symmetry, in_angle_one_side; Col.
    apply l11_24, HIn1.
  }
assert (HConga3 : congruentAngles A C X X C B)
  by (apply (perp_equality_bisector A C B X HB HA); Col; Perp; CongR).
exists X; split; [split; [|split; [|split]]|split; [|split]]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma incenter_exists : forall A B C,
  ~ collinear A B C -> exists I, incenterNdg I A B C.
Proof.
intros A B C HNCol.
destruct (incenter_exists_inangle A B C HNCol) as [I [HI _]].
exists I; assumption.
Qed.

Lemma incenter_permut132 : forall A B C I,
  incenterNdg I A B C -> incenterNdg I A C B.
Proof.
intros A B C I [HNCol [HConga1 [HConga2 HConga3]]].
split; [Col|split; [CongA|split; CongA]].
Qed.

Lemma incenter_permut213 : forall A B C I,
  incenterNdg I A B C -> incenterNdg I B A C.
Proof.
intros A B C I [HNCol [HConga1 [HConga2 HConga3]]].
split; [Col|split; [assumption|split; CongA]].
Qed.

(* Unused in GeoCoq. *)
Lemma incenter_permut231 : forall A B C I,
  incenterNdg I A B C -> incenterNdg I B C A.
Proof.
intros A B C I HI.
apply (incenter_permut132 B A C I), incenter_permut213, HI.
Qed.

Lemma incenter_permut312 : forall A B C I,
  incenterNdg I A B C -> incenterNdg I C A B.
Proof.
intros A B C I HI.
apply (incenter_permut213 A C B I), incenter_permut132, HI.
Qed.

(* Unused in GeoCoq. *)
Lemma incenter_permut321 : forall A B C I,
  incenterNdg I A B C -> incenterNdg I C B A.
Proof.
intros A B C I HI.
apply (incenter_permut312 B A C I), incenter_permut213, HI.
Qed.

(* Unused in GeoCoq. *)
Lemma incenter_dec : forall A B C I,
  incenterNdg I A B C \/ ~ incenterNdg I A B C.
Proof.
intros A B C I.
destruct (col_dec A B C) as [HCol|HNCol];
[right; intros [HNCol _]; contradiction|].
destruct (conga_dec B A I I A C) as [HC1|HNC1];
[|right; intros [_ [HC1 _]]; contradiction].
destruct (conga_dec A B I I B C) as [HC2|HNC2];
[|right; intros [_ [_ [HC2 _]]]; contradiction].
destruct (conga_dec A C I I C B) as [HC3|HNC3];
[left; split; [|split; [|split]]; assumption
|right; intros [_ [_ [_ HC3]]]; contradiction].
Qed.

End InCenter.