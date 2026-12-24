Require Export GeoCoq.Main.Annexes.line_reflexivity.
Require Export GeoCoq.Main.Tarski_dev.Ch11_angles.

(** Results about angles that are not needed for chapter 11 of SST. *)

Section Angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma ex_conga_ts : forall A B C A' B' P,
    ~ collinear A B C -> ~ collinear A' B' P ->
    exists C' : Tpoint, congruentAngles A B C A' B' C' /\
                        oppositeSides A' B' C' P.
Proof.
intros A B C A' B' P HNCol HNCol'.
destruct (symmetric_point_construction P A') as [P' HMid].
assert (~ collinear A' B' P') by (intro HCol; apply HNCol'; ColR).
destruct (angle_construction_1 A B C A' B' P') as [C' [HConga HOne]]; auto.
exists C'; split; auto; apply (l9_8_2 A' B' P'); Side.
split; Col; split; [|exists A'; split]; Between; Col.
Qed.

Lemma in_angle_two_sides : forall A B C P,
  ~ collinear B A P -> ~ collinear B C P ->
  insideAngle P A B C ->
  oppositeSides P B A C.
Proof.
intros A B C P HNC1 HNC2 [HAB [HCB [HPB [X [HBet [HX|HOut]]]]]].
- subst X; repeat split.
  + intro HCol; apply HNC1; Col.
  + intro HCol; apply HNC2; Col.
  + exists B; split; [apply col_trivial_3|exact HBet].
- repeat split.
  + intro HCol; apply HNC1; Col.
  + intro HCol; apply HNC2; Col.
  + exists X; split; [apply out_col in HOut; Col|exact HBet].
Qed.

Lemma segment_construction_0 : forall A B A',
  exists B', congruent A' B' A B.
Proof.
intros A B A'.
destruct (eq_dec_points A B) as [HEq|HAB].
- subst B; exists A'; apply cong_trivial_identity.
- destruct (another_point A') as [X HAX].
  destruct (segment_construction_3 A' X A B HAX HAB) as [B' [_ HCong]].
  exists B'; exact HCong.
Qed.

Lemma inangle_one_side : forall A B C P Q ,
  ~ collinear A B C -> ~ collinear A B P -> ~ collinear A B Q ->
  insideAngle P A B C -> insideAngle Q A B C ->
  sameSide A B P Q.
Proof.
intros A B C P Q HNC HNCP HNCQ HInP HInQ.
apply one_side_transitivity with C;
[|apply one_side_symmetry]; apply in_angle_one_side; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma inangle_one_side2 : forall A B C P Q ,
  ~ collinear A B C -> ~ collinear A B P -> ~ collinear A B Q ->
  ~ collinear C B P -> ~ collinear C B Q ->
  insideAngle P A B C -> insideAngle Q A B C ->
  sameSide A B P Q /\ sameSide C B P Q.
Proof.
intros A B C P Q HNC HNCP HNCQ HNCBP HNCBQ HInP HInQ.
split.
- apply (inangle_one_side A B C P Q); easy.
- apply (inangle_one_side C B A P Q); Col; apply l11_24; easy.
Qed.

Lemma angle_construction_4 : forall A B C A' B' P,
  A <> B -> C <> B -> A' <> B' ->
  exists C', congruentAngles A B C A' B' C' /\ Coplanar A' B' C' P.
Proof.
intros A B C A' B' P HAB HCB HA'B'.
destruct (col_dec A' B' P) as [HCol'|HNCol'].
- destruct (angle_construction_3 A B C A' B' HAB HCB HA'B') as [C' HCongA].
  exists C'; split; [exact HCongA|Cop].
- destruct (col_dec A B C) as [HCol|HNCol].
  + destruct (angle_construction_3 A B C A' B' HAB HCB HA'B') as [C' HCongA].
    assert (HCol' : collinear A' B' C')
      by (apply (col_conga_col A B C); [exact HCol|exact HCongA]).
    exists C'; split; [exact HCongA|].
    exists C'; left; split; [exact HCol'|Col].
  + destruct (angle_construction_1 A B C A' B' P HNCol HNCol')
      as [C' [HCongA HOS]].
    exists C'; split; [exact HCongA|Cop].
Qed.

(* Unused in GeoCoq. *)
Lemma lea_line : forall A B C P,
  betweenNonStrict A B P -> lessEqualAngles A B P A B C ->
  betweenNonStrict A B C.
Proof.
intros A B C P HBet HLeA.
destruct HLeA as [PP [HIn HCongA]].
destruct HIn as [HAB [HCB [HPPB [X [HBetAXC [HX|HOut]]]]]]; [subst X; easy|].
apply (bet_in_angle_bet A B C PP); [apply (bet_conga__bet A B P A B PP); easy|].
repeat split; [..|exists X; split; [|right]]; easy.
Qed.

Lemma eq_conga_out : forall A B D E F,
  congruentAngles A B A D E F -> onRay E D F.
Proof.
intros A B D E F HCongA.
apply (l11_21_a A B A); [|exact HCongA].
apply out_trivial, (conga_diff1 _ _ _ _ _ _ HCongA).
Qed.

(* Unused in GeoCoq. *)
Lemma conga_ex_cong3 : forall A B C A' B' C',
  congruentAngles A B C A' B' C' ->
  exists AA, exists CC, onRay B A AA -> onRay B C CC ->
                        congruentTriangles AA B CC A' B' C'.
Proof.
intros A B C A' B' C' HCongA.
assert (HD : B <> A /\ B <> C /\ B' <> A' /\ B' <> C').
{ unfold congruentAngles in HCongA; destruct HCongA as [H1 [H2 [H3 [H4 _]]]];
  repeat split; auto. }
destruct HD as [HBA [HBC [HB'A' HB'C']]].
destruct (segment_construction_3 B A B' A' HBA HB'A') as [AA [HOutA HCongA1]].
destruct (segment_construction_3 B C B' C' HBC HB'C') as [CC [HOutC HCongC1]].
exists AA, CC.
intros _ _.
split; [apply cong_commutativity; exact HCongA1|].
split; [|easy].
apply (cong2_conga_cong AA B CC A' B' C').
- apply (l11_10 A B C A' B' C' AA CC A' C');
  [exact HCongA|apply l6_6; exact HOutA|apply l6_6; exact HOutC|
  apply out_trivial; auto|apply out_trivial; auto].
- apply cong_commutativity; exact HCongA1.
- exact HCongC1.
Qed.

Lemma lea_out4__lea : forall A B C D E F A' C' D' F',
  lessEqualAngles A B C D E F -> onRay B A A' ->
  onRay B C C' -> onRay E D D' -> onRay E F F' ->
  lessEqualAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HLea HA HC HD HF.
apply (l11_30 A B C D E F); [assumption|apply out2__conga..];
apply l6_6; assumption.
Qed.

Lemma lea456789_lta__lta : forall A B C D E F G H I,
  lessThanAngles A B C D E F -> lessEqualAngles D E F G H I ->
  lessThanAngles A B C G H I.
Proof.
intros A B C D E F G H I [HLeA' HNConga] HLeA.
split; [apply (lea_trans _ _ _ D E F); assumption|].
intro HConga; apply HNConga, lea_asym; [assumption|].
apply (l11_30 D E F G H I); auto; [|apply conga_sym; assumption].
apply lea_distincts in HLeA; spliter.
apply conga_refl; assumption.
Qed.

Lemma col_lta__out : forall A B C X Y Z,
  collinear A B C -> lessThanAngles A B C X Y Z -> onRay B A C.
Proof.
intros A B C X Y Z HCol [HLea HNCong].
assert (HD := HLea); apply lea_distincts in HD;
  destruct HD as [HAB [HCB [HXY HZY]]].
apply not_bet_out; [exact HCol|].
intro HBet; apply HNCong.
apply lea_asym; [exact HLea|].
apply l11_31_2; [exact HXY|exact HZY|exact HAB|exact HCB|exact HBet].
Qed.

Lemma in_angle_trans2 : forall A B C D E,
  insideAngle C A B D -> insideAngle D A B E -> insideAngle D C B E.
Proof.
intros A B C D E HC HD.
destruct (segment_construction E B E B) as [E' [HE1 HE2]].
destruct (inangle_distincts A B E D HD) as [HAB [HEB HDB]].
assert (HE'B : E' <> B) by (intro; treat_equalities; auto).
apply l11_24, in_angle_reverse with E'; Between.
apply l11_24, in_angle_trans with A; apply l11_24; trivial.
apply in_angle_reverse with E; auto.
apply l11_24; trivial.
Qed.

(* Unused in GeoCoq. *)
Lemma not_conga : forall A B C A' B' C' D E F,
  congruentAngles A B C A' B' C' ->
  ~ congruentAngles A B C D E F ->
  ~ congruentAngles A' B' C' D E F.
Proof.
intros A B C A' B' C' D E F HCongA HNC.
intro HCong; apply HNC.
apply conga_trans with A' B' C'; [exact HCongA|exact HCong].
Qed.

Lemma not_conga_sym : forall A B C D E F,
  ~ congruentAngles A B C D E F ->
  ~ congruentAngles D E F A B C.
Proof.
intros A B C D E F HNC.
intro HCong; apply HNC, conga_sym; exact HCong.
Qed.

Lemma acute_col__out : forall A B C,
  collinear A B C -> acute A B C -> onRay B A C.
Proof.
intros A B C HCol [X [Y [Z [_ HLta]]]].
apply col_lta__out with X Y Z; [exact HCol|exact HLta].
Qed.

Lemma bet__obtuse : forall A B C,
  betweenNonStrict A B C -> A <> B -> B <> C -> obtuse A B C.
Proof.
intros A B C HBet HAB HBC.
destruct (perp_exists B A B) as [D HPerp]; auto.
assert (HDB : D <> B) by (assert_diffs; easy).
exists A, B, D; split; [Perp|split; [apply l11_31_2; auto|]].
intro HConga.
assert (HNCol : ~ collinear A B D) by (apply per_not_col; [easy..|Perp]).
apply HNCol, bet_col, (bet_conga__bet A B C); [easy|apply conga_sym, HConga].
Qed.

Lemma lea_obtuse_obtuse : forall A B C D E F,
  obtuse D E F -> lessEqualAngles D E F A B C -> obtuse A B C.
Proof.
intros A B C D E F [A' [B' [C' [HPer HGtA]]]] HLeA.
exists A', B', C'; split; [exact HPer|].
apply (lea456789_lta__lta _ _ _ D E F); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_lta_and_conga : forall A B C D E F,
  ~ (lessThanAngles A B C D E F /\ congruentAngles A B C D E F).
Proof.
intros A B C D E F [HLta HCong].
destruct HLta as [_ HNC].
exact (HNC HCong).
Qed.

(* Unused in GeoCoq. *)
Lemma conga_sym_equiv : forall A B C A' B' C',
  congruentAngles A B C A' B' C' <-> congruentAngles A' B' C' A B C.
Proof.
intros A B C A' B' C'.
split; apply conga_sym.
Qed.

Lemma conga_dec : forall A B C D E F,
  congruentAngles A B C D E F \/ ~ congruentAngles A B C D E F.
Proof.
intros A B C D E F.
destruct (eq_dec_points A B) as [|HAB]; destruct (eq_dec_points C B) as [|HCB];
destruct (eq_dec_points D E) as [|HDE]; destruct (eq_dec_points F E) as [|HFE];
try (right; intros [? [? [? [? _]]]]; auto; fail).
destruct (segment_construction_3 B A E D) as [A0 [HOutA HCongA]]; auto.
destruct (segment_construction_3 B C E F) as [C0 [HOutC HCongC]]; auto.
assert (HA0B : A0 <> B) by (assert_diffs; easy).
assert (HC0B : C0 <> B) by (assert_diffs; easy).
destruct (cong_dec A0 C0 D F) as [HCong|HNCong].
- left; apply l11_3_bis; exists A0, C0, D, F.
  repeat split; try apply l6_6; Out; Cong.
- right; intro HConga; apply HNCong.
  apply l11_4_1 in HConga; destruct HConga as [_ [_ [_ [_ HForall]]]].
  apply HForall; repeat split; try apply l6_6; Out; Cong.
Qed.

Lemma nlta : forall A B C,
  ~ lessThanAngles A B C A B C.
Proof.
intros A B C HL.
apply (not_and_lta A B C A B C); split; [exact HL|exact HL].
Qed.

Lemma lta__nlea : forall A B C D E F,
  lessThanAngles A B C D E F -> ~ lessEqualAngles D E F A B C.
Proof.
intros A B C D E F [HLeA HNConga] HLeA'.
apply HNConga, lea_asym; assumption.
Qed.

(** This is SSA congruence with an obtuse angle *)

(* Unused in GeoCoq. *)
Lemma cong2_conga_obtuse__cong_conga2 : forall A B C A' B' C',
  obtuse A B C -> congruentAngles A B C A' B' C' ->
  congruent A C A' C' -> congruent B C B' C' ->
  congruent B A B' A' /\ congruentAngles B A C B' A' C' /\
  congruentAngles B C A B' C' A'.
Proof.
intros A B C A' B' C' HObt HConga HCong1 HCong2.
apply (l11_52 A B C A' B' C'); auto.
destruct (col_dec A B C) as [HCol|HNCol];
[apply bet__le2313, col_obtuse__bet; assumption|].
assert_diffs; apply l11_46; auto.
Qed.

(** This is SSA congruence with a right angle *)

Lemma cong2_per2__cong_conga2 : forall A B C A' B' C',
  A <> B -> B <> C ->
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A C A' C' -> congruent B C B' C' ->
  congruent B A B' A' /\ congruentAngles B A C B' A' C' /\
  congruentAngles B C A B' C' A'.
Proof.
intros A B C A' B' C' HAB HBC HPer HPer' HCong1 HCong2.
assert (HB'C' : B' <> C') by (assert_diffs; easy).
destruct (l11_46 A B C) as [_ [HLe HNCong]]; auto using per_not_col.
apply (l11_52 A B C A' B' C'); auto.
apply l11_16; auto.
intro; subst B'.
apply HNCong, cong_transitivity with A' C'; Cong.
Qed.

Lemma cong2_per2__cong : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A C A' C' -> congruent B C B' C' ->
  congruent B A B' A'.
Proof.
intros A B C A' B' C' HPer HPer' HCong1 HCong2.
destruct (eq_dec_points B C) as [|HBC]; [treat_equalities; Cong|].
destruct (eq_dec_points A B) as [|HAB].
- destruct (eq_dec_points A' B'); subst; [Cong|].
  destruct (cong2_per2__cong_conga2 A' B' C' B B C); Cong; Perp;
  assert_diffs; easy.
- apply cong2_per2__cong_conga2 with C C'; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma cong2_per2__cong_3 : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A C A' C' -> congruent B C B' C' ->
  congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HPer HPer' HCong1 HCong2.
assert (HCong : congruent B A B' A')
  by (apply (cong2_per2__cong A B C A' B' C'); auto).
repeat split; Cong.
Qed.

Lemma cong_lt_per2__lt : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A B A' B' -> lessThan B C B' C' ->
  lessThan A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HCong HLt.
destruct (eq_dec_points A B) as [|HAB]; [treat_equalities; auto|].
destruct (eq_dec_points B C) as [|HBC].
- subst C.
  apply (cong2_lt__lt B' A' C' A'); Cong.
  assert_diffs; apply l11_46; Perp.
- destruct HLt as [[C0 [HBet HCong']] HNCong].
  assert (HB'C0 : B' <> C0) by (intro; treat_equalities; Cong).
  assert (HPer0 : rightAngle A' B' C0)
    by (assert_diffs; apply per_col with C'; Col).
  apply (cong2_lt__lt A' C0 A' C'); [|apply l10_12 with B' B|]; Cong.
  apply lt_comm.
  destruct (l11_53 C' C0 B' A'); Between; [assert_diffs; easy..|].
  intro; subst; auto.
Qed.

Lemma cong_le_per2__le : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  congruent A B A' B' -> lessEqual B C B' C' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HCong HLe.
destruct (cong_dec B C B' C') as [HCong'|HNCong];
[apply cong__le, l10_12 with B B'; assumption|].
apply lt__le, cong_lt_per2__lt with B B'; [..|split]; assumption.
Qed.

Lemma lt2_per2__lt : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  lessThan A B A' B' -> lessThan B C B' C' ->
  lessThan A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HLt1 HLt2.
destruct (eq_dec_points B C) as [|HBC].
- subst C.
  apply lt_transitivity with A' B'; auto.
  assert_diffs; apply lt_comm, l11_46; Perp.
- apply lt_comm in HLt1.
  assert (HC0 := HLt2); destruct HC0 as [[C0 [HBet HCong]] HNCong].
  assert (HPer0 : rightAngle A' B' C0)
    by (assert_diffs; apply per_col with C'; Col).
  apply lt_transitivity with A' C0;
  [apply lt_comm, cong_lt_per2__lt with B B'; Cong; Perp|].
  apply cong_lt_per2__lt with B' B'; Cong.
  apply (cong2_lt__lt B C B' C'); Cong.
Qed.

Lemma le_lt_per2__lt : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  lessEqual A B A' B' -> lessThan B C B' C' ->
  lessThan A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HLe HLt.
destruct (cong_dec A B A' B') as [HCong|HNCong];
[apply cong_lt_per2__lt with B B'; assumption|].
apply lt2_per2__lt with B B'; [..|split|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma le2_per2__le : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  lessEqual A B A' B' -> lessEqual B C B' C' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HPer HPer' HLe1 HLe2.
destruct (cong_dec B C B' C') as [HCong|HNCong];
[apply le_comm, cong_le_per2__le with B B'; Perp; Le; Cong|].
apply lt__le, le_lt_per2__lt with B B'; [..|split]; assumption.
Qed.

Lemma cong_lt_per2__lt_1 : forall A B C A' B' C',
  rightAngle A B C -> rightAngle A' B' C' ->
  lessThan A B A' B' -> congruent A C A' C' ->
  lessThan B' C' B C.
Proof.
intros A B C A' B' C' HPer HPer' HLt HCong.
apply nle__lt; intro HLe.
destruct (le_lt_per2__lt C B A C' B' A'); Perp; Le; Cong.
Qed.

Lemma col2_orth_at__orth_at : forall A B C P Q U V X,
  U <> V -> collinear P Q U -> collinear P Q V -> Orth_at X A B C P Q ->
  Orth_at X A B C U V.
Proof.
intros A B C P Q U V X HUV HU HV [HNCol [HPQ [HX1 [HX2 HX3]]]].
repeat split; trivial; [apply (col3 P Q); auto|].
intros D W HD HW.
apply HX3; [|apply (colx U V)]; assumption.
Qed.

Lemma col_orth_at__orth_at : forall A B C U V W X,
  U <> W -> collinear U V W -> Orth_at X A B C U V -> Orth_at X A B C U W.
Proof.
intros A B C U V W X HUW HCol HX.
apply col2_orth_at__orth_at with U V; Col.
Qed.

Lemma orth_at_symmetry : forall A B C U V X,
  Orth_at X A B C U V -> Orth_at X A B C V U.
Proof.
intros A B C U V X [HNCol [HUV [HX1 [HX2 HX3]]]].
repeat split; Col.
Qed.

Lemma orth_at_chara : forall A B C P X,
  Orth_at X A B C X P <->
  ~ collinear A B C /\ X <> P /\ Coplanar A B C X /\
  (forall D, Coplanar A B C D -> rightAngle D X P).
Proof.
intros A B C P X; split.
- intros [HNCol [HXP [HX1 [HX2 HX3]]]]; repeat split; Col.
- intros [HNCol [HXP [HX HPer]]]; repeat split; Col.
  intros; apply per_col with P; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma cop3_orth__orth : forall A B C D E F U V,
  ~ collinear D E F ->
  Coplanar A B C D -> Coplanar A B C E -> Coplanar A B C F -> Orth A B C U V ->
  Orth D E F U V.
Proof.
intros A B C D E F U V HNCol HD HE HF [X HX].
exists X; apply (cop3_orth_at__orth_at A B C); assumption.
Qed.

Lemma col2_orth__orth : forall A B C P Q U V,
  U <> V -> collinear P Q U -> collinear P Q V -> Orth A B C P Q ->
  Orth A B C U V.
Proof.
intros A B C P Q U V HUV HU HV [X HX].
exists X; apply col2_orth_at__orth_at with P Q; assumption.
Qed.

Lemma col_orth__orth : forall A B C U V W,
  U <> W -> collinear U V W -> Orth A B C U V -> Orth A B C U W.
Proof.
intros A B C U V W HUW HCol HOrth.
apply col2_orth__orth with U V; Col.
Qed.

Lemma orth_symmetry : forall A B C U V,
  Orth A B C U V -> Orth A B C V U.
Proof.
intros A B C U V [X HX].
exists X; apply orth_at_symmetry, HX.
Qed.

Lemma orth_at__ncop1 : forall A B C U V X,
  U <> X -> Orth_at X A B C U V -> ~ Coplanar A B C U.
Proof.
intros A B C U V X HUX HOrth HCop.
apply HUX, eq_sym, (col_cop_orth_at__eq A B C U V); Col.
Qed.

Lemma orth_at__ncop2 : forall A B C U V X,
  V <> X -> Orth_at X A B C U V -> ~ Coplanar A B C V.
Proof.
intros A B C U V X HUX HOrth.
apply orth_at__ncop1 with U X; [assumption|apply orth_at_symmetry, HOrth].
Qed.

Lemma orth_at__ncop : forall A B C P X,
  Orth_at X A B C X P -> ~ Coplanar A B C P.
Proof.
intros A B C P X HOrth.
destruct (orth_at_distincts A B C X P X HOrth) as [_ [_ [_ HXP]]].
apply orth_at__ncop2 with X X; auto.
Qed.

Lemma l8_21_3 : forall A B C D X,
  Coplanar A B C D -> ~ Coplanar A B C X ->
  exists P T, Orth A B C D P /\ Coplanar A B C T /\ betweenNonStrict X T P.
Proof.
intros A B C D X HD HX.
destruct (l11_62_existence_bis A B C X HX) as [E HE].
destruct (eq_dec_points D E).
- subst E.
  destruct (segment_construction X D D X) as [Y [HBet HCong]].
  exists Y, D; repeat split; trivial.
  assert (HDX : D <> X) by (intro; subst; apply (HX HD)).
  assert (HDY : D <> Y) by (intro; treat_equalities; easy).
  apply col_orth__orth with X; Col.
  exists D; assumption.
- destruct (l11_63_aux A B C D E X) as [P' [HOS HP']]; auto.
  destruct HE as [HNCol [HEX [HE [_ HOrth]]]].
  assert (HOrth' : Orth_at D A B C D P')
    by (apply col_cop_orth__orth_at; Col).
  assert (HDP' : D <> P') by (apply orth_distincts in HP'; spliter; auto).
  assert (HNCop : ~ Coplanar A B C P')
    by (apply orth_at__ncop2 with D D; auto; apply col_cop_orth__orth_at; Col).
  destruct HOrth' as [_ [_ [_ [_ HOrth']]]].
  destruct (segment_construction P' D D P') as [P [HBet HCong]].
  assert (HT : oppositeSides D E X P).
    {
    apply l9_8_2 with P'; [|Side].
    repeat split; [intro; apply HNCop, col_cop2__cop with D E; ColR..|].
    exists D; split; Col.
    }
  destruct HT as [_ [_ [T [HT1 HT2]]]].
  exists P, T; repeat split; [|apply col_cop2__cop with D E; Col|assumption].
  assert_diffs; apply col_orth__orth with P'; Col.
Qed.

Lemma mid2_orth_at2__cong : forall A B C X Y P Q P' Q',
  Orth_at X A B C X P -> Orth_at Y A B C Y Q -> midpoint X P P' ->
  midpoint Y Q Q' ->
  congruent P Q P' Q'.
Proof.
intros A B C X Y P Q P' Q' HX1 HY1 HX2 HY2.
assert (HX3 := HX1); destruct HX3 as [HNCol [HXP [HCop1 [_ HX3]]]].
assert (HY3 := HY1); destruct HY3 as [_ [HYQ [HCop2 [_ HY3]]]].
destruct (midpoint_existence X Y) as [Z HZ].
destruct (symmetric_point_construction P Z) as [R HR].
destruct (symmetric_point_construction P' Z) as [R' HR'].
assert (HCopZ : Coplanar A B C Z) by (apply bet_cop2__cop with X Y; Between).
assert (HCongZ : congruent Z P Z P') by (apply per_double_cong with X; Col).
apply five_segment with R R' Z Z; Between.
- apply cong_transitivity with P Z; [|apply cong_transitivity with P' Z]; Cong.
- apply cong_symmetry, l7_13 with Y;
  [apply symmetry_preserves_midpoint with P X P' Z|]; assumption.
- apply per_double_cong with Y; Col.
- intro; treat_equalities; auto.
Qed.

Lemma orth_at2_tsp__ts : forall A B C X Y P Q,
  P <> Q ->
  Orth_at P A B C P X -> Orth_at Q A B C Q Y -> TSP A B C X Y ->
  oppositeSides P Q X Y.
Proof.
intros A B C X Y P Q HPQ HP HQ [HX [HY [T [HT HBet]]]].
destruct (proj1 (orth_at_chara A B C X P) HP)
as [HNCol [HPX [HCopP HPerP]]].
destruct (proj1 (orth_at_chara A B C Y Q) HQ) as [_ [HQY [HCopQ HPerQ]]].
split; [intro; apply HX, col_cop2__cop with P Q; Col|].
split; [intro; apply HY, col_cop2__cop with P Q; Col|].
exists T; split; [|assumption].
destruct (symmetric_point_construction X P) as [X' HX'].
destruct (symmetric_point_construction Y Q) as [Y' HY'].
assert (HCongX : congruent T X T X') by (apply per_double_cong with P; auto).
assert (HCongY : congruent T Y T Y') by (apply per_double_cong with Q; auto).
apply col_permutation_4, bet_col, l7_22 with X Y X' Y'; trivial.
apply (l4_6 X T Y); repeat split; Cong.
apply mid2_orth_at2__cong with A B C P Q; auto.
Qed.

Lemma orth_dec : forall A B C U V,
  Orth A B C U V \/ ~ Orth A B C U V.
Proof.
intros A B C U V.
destruct (eq_dec_points U V) as [|HUV];
[unfold Orth, Orth_at; right; intros [X HX]; spliter; auto|].
assert (Haux : forall U V, U <> V -> ~ Coplanar A B C U ->
                 Orth A B C U V \/ ~ Orth A B C U V).
  {
  clear U V HUV; intros U V HUV HU.
  destruct (l11_62_existence_bis A B C U HU) as [X HX].
  destruct (col_dec U V X) as [HCol|HNCol].
  - left; apply col_orth__orth with X; Col.
    apply orth_symmetry; exists X; apply HX.
  - right; intros [Y HY].
    assert (HXY : X = Y).
      {
      apply l11_62_unicity_bis with A B C U; [assumption|].
      apply orth_at_symmetry, col_orth_at__orth_at with V;
      [destruct HY; spliter..|]; trivial.
      intro; subst Y; absurd (Coplanar A B C U); [|assumption].
      assert_diffs; apply orth_at__ncop2 with X X; auto.
      }
    subst; destruct HY; spliter; Col.
  }
destruct (col_dec A B C) as [HCol|HNCol];
[unfold Orth, Orth_at; right; intros [X HX]; spliter; auto|].
destruct (cop_dec A B C U) as [HU|HU]; [|auto].
destruct (cop_dec A B C V) as [HV|HV].
- right; intro HOrth.
  apply HUV, (orth_at2__eq A B C U V); apply col_cop_orth__orth_at; Col.
- destruct (Haux V U) as [HOrth|HNOrth]; auto.
  + left; apply orth_symmetry, HOrth.
  + right; intro HOrth; apply HNOrth, orth_symmetry, HOrth.
Qed.

(* Unused in GeoCoq. *)
Lemma orth_at_dec : forall A B C U V X,
  Orth_at X A B C U V \/ ~ Orth_at X A B C U V.
Proof.
  intros A B C U V X.
  destruct (orth_dec A B C U V) as [|HNOrth];
  [|right; intro HX; apply HNOrth; exists X; apply HX].
  destruct (cop_dec A B C X); [|unfold Orth_at; right; intro; spliter; auto].
  destruct (col_dec U V X) as [HCol|];
  [|unfold Orth_at; right; intro; spliter; auto].
  left; apply col_cop_orth__orth_at; assumption.
Qed.

Lemma tsp_dec : forall A B C X Y,
  TSP A B C X Y \/ ~ TSP A B C X Y.
Proof.
intros A B C X Y.
destruct (cop_dec A B C X) as [|HX];
[right; intros [Ha]; apply Ha; assumption|].
destruct (cop_dec A B C Y) as [|HY];
[right; intros [_ [Ha]]; apply Ha; assumption|].
destruct (l11_62_existence_bis A B C X HX) as [P HP].
destruct (l11_62_existence_bis A B C Y HY) as [Q HQ].
destruct (proj1 (orth_at_chara A B C X P) HP)
as [HNCol [HPX [HCopP HPerP]]].
destruct (proj1 (orth_at_chara A B C Y Q) HQ) as [_ [HQY [HCopQ HPerQ]]].
destruct (eq_dec_points P Q) as [|HPQ].
- subst Q; clear HQ; destruct (bet_dec X P Y) as [|HNBet];
  [left; repeat split; trivial; exists P; split; trivial|].
  right; intro HQ; apply HNBet.
  destruct HQ as [_ [_ [Q [HQ HBet]]]].
  replace P with Q; [assumption|].
  apply l8_8, (col_per2__per X Y); try (apply l8_2); Col.
  intro; treat_equalities; auto.
- destruct (two_sides_dec P Q X Y) as [HT|HNTS].
  + left; apply cop2_ts__tsp with P Q; assumption.
  + right; intro; apply HNTS, (orth_at2_tsp__ts A B C); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma osp_dec : forall A B C X Y,
  OSP A B C X Y \/ ~ OSP A B C X Y.
Proof.
intros A B C X Y.
destruct (cop_dec A B C X) as [|HX];
[right; intros [X' [[Ha _] _]]; apply Ha; assumption|].
destruct (tsp_exists A B C X HX) as [X' HX'].
destruct (tsp_dec A B C Y X') as [|HNTS].
- left; exists X'; split; assumption.
- right; intro; apply HNTS; apply l9_41_2 with X; assumption.
Qed.

Lemma acute_conga__acute : forall A B C D E F,
  acute A B C -> congruentAngles A B C D E F -> acute D E F.
Proof.
intros A B C D E F HAcute HConga.
apply (acute_lea_acute _ _ _ A B C); auto.
apply conga__lea, conga_sym; assumption.
Qed.

Lemma acute_out2__acute : forall A B C A' C',
  onRay B A' A -> onRay B C' C -> acute A B C ->
  acute A' B C'.
Proof.
intros A B C A' C' HA HC HB.
apply (acute_conga__acute A B C); [assumption|apply out2__conga; assumption].
Qed.

Lemma conga_obtuse__obtuse : forall A B C D E F,
  obtuse A B C -> congruentAngles A B C D E F -> obtuse D E F.
Proof.
intros A B C D E F HObt HConga.
apply (lea_obtuse_obtuse _ _ _ A B C); auto; apply conga__lea; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma obtuse_out2__obtuse : forall A B C A' C',
  onRay B A' A -> onRay B C' C -> obtuse A B C ->
  obtuse A' B C'.
Proof.
intros A B C A' C' HA HC HB.
apply (conga_obtuse__obtuse A B C); [assumption|apply out2__conga; assumption].
Qed.

Lemma bet_lea__bet : forall A B C D E F,
  betweenNonStrict A B C -> lessEqualAngles A B C D E F ->
  betweenNonStrict D E F.
Proof.
intros A B C D E F HBet HLea.
apply (bet_conga__bet A B C); auto.
apply lea_asym; auto.
apply lea_distincts in HLea; spliter.
apply l11_31_2; auto.
Qed.

Lemma out_lea__out : forall A B C D E F,
  onRay E D F -> lessEqualAngles A B C D E F -> onRay B A C.
Proof.
intros A B C D E F HOut HLea.
apply (l11_21_a D E F); auto.
apply lea_asym; auto.
apply lea_distincts in HLea; spliter.
apply l11_31_1; auto.
Qed.

Lemma bet2_lta__lta : forall A B C D E F A' D',
  lessThanAngles A B C D E F -> betweenNonStrict A B A' -> A' <> B ->
  betweenNonStrict D E D' -> D' <> E ->
  lessThanAngles D' E F A' B C.
Proof.
intros A B C D E F A' D' HLtA HBet HA'B HBet' HD'E.
destruct (lta_distincts A B C D E F HLtA) as [HAB [HCB [HDE [HFE _]]]].
destruct HLtA as [HLeA HNConga].
split; [apply (l11_36 A _ _ D); auto|].
intro HConga; apply HNConga.
apply (l11_13 A' _ _ D'); try (apply conga_sym); Between.
Qed.

Lemma lea_in_angle : forall A B C P,
  lessEqualAngles A B P A B C -> sameSide A B C P ->
  insideAngle P A B C.
Proof.
intros A B C P HLeA HOS.
destruct HLeA as [T [HIn HConga]].
apply (conga_preserves_in_angle A B C T);
[apply conga_refl; assert_diffs; easy|apply conga_sym; easy|easy|Side].
Qed.

Lemma acute_bet__obtuse : forall A B C A',
  betweenNonStrict A B A' -> A' <> B -> acute A B C -> obtuse A' B C.
Proof.
intros A B C A' HBet HA'B [X [Y [Z [HPer HLtA]]]].
destruct (lta_distincts A B C X Y Z HLtA) as [_ [_ [HXY _]]].
destruct (segment_construction X Y X Y) as [X' [HBet' HCong]].
assert (HX'Y : X' <> Y) by (intro; treat_equalities; auto).
exists X', Y, Z; split.
- apply (l8_3 X); [assumption|assumption|Col].
- apply (bet2_lta__lta A B C X Y Z); assumption.
Qed.

Lemma bet_obtuse__acute : forall A B C A',
  betweenNonStrict A B A' -> A' <> B -> obtuse A B C -> acute A' B C.
Proof.
intros A B C A' HBet HA'B HObt.
destruct (obtuse_distincts A B C HObt) as [HAB [HCB HAC]].
destruct (col_dec A B C) as [HCol|HNCol1].
- destruct (bet_dec A B C) as [HBet'|HNBet];
  [apply out__acute, (l6_2 _ _ A); Between|].
  exfalso; apply (nlta A B C), acute_obtuse__lta; auto.
  apply out__acute, not_bet_out; auto.
- destruct (l10_15 A B B C) as [D [HPerp HOS]]; Col.
  assert (HDB : D <> B) by (assert_diffs; easy).
  assert (HNCol2 : ~ collinear C B D).
    {
    intro; apply (nlta A B C), obtuse_per__lta; auto.
    apply (per_col _ _ D); Perp; Col.
    }
  assert (HOS' : sameSide B A' C D) by (apply (col_one_side _ A); Side; Col).
  assert (HNCol3 : ~ collinear A B D) by (apply per_not_col; Perp).
  exists A', B, D; split; [apply (l8_3 A); Perp; Col|split].
  + exists C; split; [|apply conga_refl; auto].
    apply os2__inangle; Side.
    exists A; split.
    * repeat split; auto.
      apply (one_side_not_col123 _ _ _ C); Side.
      exists B; split; [Col|Between].
    * apply invert_two_sides, in_angle_two_sides; Col.
      apply l11_24, lea_in_angle; auto.
      apply lta__lea, obtuse_per__lta; Perp.
  + intro HConga.
    assert (HOut : onRay B C D) by (apply (conga_os__out A'); Side).
    apply HNCol2; Col.
Qed.

Lemma inangle_dec : forall A B C P,
  insideAngle P A B C \/ ~ insideAngle P A B C.
Proof.
intros A B C P.
destruct (eq_dec_points A B) as [HAB|HAB];
[right; intro HI; apply inangle_distincts in HI; spliter; auto|].
destruct (eq_dec_points C B) as [HCB|HCB];
[right; intro HI; apply inangle_distincts in HI; spliter; auto|].
destruct (eq_dec_points P B) as [HPB|HPB];
[right; intro HI; apply inangle_distincts in HI; spliter; auto|].
destruct (bet_dec A B C) as [HBet|HNBet];
[left; apply in_angle_line; assumption|].
destruct (col_dec B A P) as [HColA|HNColA].
- destruct (out_dec B A P) as [HOut|HNOut];
  [left; apply out321__inangle; assumption|].
  right; intro HI; apply HNOut, (col_in_angle_out A B C P); assumption.
- destruct (col_dec B C P) as [HColC|HNColC].
  + destruct (out_dec B C P) as [HOut|HNOut];
    [left; apply out341__inangle; assumption|].
    right; intro HI; apply HNOut, (col_in_angle_out C B A P);
    [assumption|intro; apply HNBet; Between|apply l11_24, HI].
  + destruct (two_sides_dec B P A C) as [HTS|HNTS];
    [|right; intro HI; apply HNTS, invert_two_sides;
      apply in_angle_two_sides; assumption].
    destruct (one_side_dec B A C P) as [HOS|HNOS];
    [left; apply os_ts__inangle; assumption|].
    right; intro HI; apply HNOS.
    destruct (col_dec A B C) as [HColB|HNColB].
    * exfalso; apply HNColA, out_col, (in_angle_out A B C P);
      [apply not_bet_out|]; assumption.
    * apply invert_one_side, one_side_symmetry, in_angle_one_side; assumption.
Qed.

Lemma lea_dec : forall A B C D E F,
  lessEqualAngles A B C D E F \/ ~ lessEqualAngles A B C D E F.
Proof.
intros A B C D E F.
destruct (eq_dec_points A B) as [|HAB]; destruct (eq_dec_points B C) as [|HBC];
destruct (eq_dec_points D E) as [|HDE]; destruct (eq_dec_points E F) as [|HEF];
try (right; intro HLea; apply lea_distincts in HLea; spliter; auto; fail).
destruct (col_dec A B C) as [HCol|HNColB].
- destruct (out_dec B A C) as [HOut|HNOut]; [left; apply l11_31_1; auto|].
  destruct (bet_dec D E F) as [HBet|HENBet]; [left; apply l11_31_2; auto|].
  right; intro HLea; apply HENBet, (bet_lea__bet A B C); auto.
  apply not_out_bet; auto.
- destruct (col_dec D E F) as [HCol|HNColE].
  + destruct (bet_dec D E F) as [HBet|HNBet]; [left; apply l11_31_2; auto|].
    right; intro HLea; apply HNColB, col_permutation_4, out_col.
    apply (out_lea__out _ _ _ D E F); auto.
    apply not_bet_out; auto.
  + destruct (angle_construction_1 A B C D E F) as [P [HConga HOS]]; Col.
    destruct (inangle_dec D E F P) as [HIn|HNIn]; [left; exists P; auto|].
    right; intro HLea; apply HNIn.
    apply lea_in_angle; try (apply conga_sym); Side.
    apply (l11_30 A B C D E F); auto; apply conga_refl; auto.
Qed.

Lemma lta_dec : forall A B C D E F,
  lessThanAngles A B C D E F \/ ~ lessThanAngles A B C D E F.
Proof.
intros A B C D E F.
destruct (conga_dec A B C D E F) as [HConga|HNConga];
[right; intros [_ HNConga]; auto|].
destruct (lea_dec A B C D E F) as [HLea|HNLea];
[left; split; auto|right; intros [HLea _]; auto].
Qed.

Lemma or_lta2_conga : forall A B C D E F,
  A <> B -> C <> B -> D <> E -> F <> E ->
  lessThanAngles A B C D E F \/ lessThanAngles D E F A B C \/
  congruentAngles A B C D E F.
Proof.
intros A B C D E F HAB HCB HDE HFE.
destruct (conga_dec A B C D E F) as [|HNConga]; [right; right; assumption|].
destruct (lea_total A B C D E F) as [HLea|HLea]; auto;
[left; split; assumption|right; left; split; [assumption|]].
intro; apply HNConga, conga_sym; assumption.
Qed.

Lemma angle_partition : forall A B C,
  acute A B C \/ rightAngle A B C \/ obtuse A B C.
Proof.
intros A B C.
destruct (eq_dec_points A B) as [HAB|HAB]; [subst; right; left; Perp|].
destruct (eq_dec_points B C) as [HBC|HBC]; [subst; right; left; Perp|].
destruct lower_dim_ex as [A' [B' [D' HNCol]]].
assert (HNCol' : ~ collinear A' B' D') by (unfold collinear; auto).
destruct (l10_15 A' B' B' D') as [C' [HC'Right _]]; Col.
assert (HA'B' : A' <> B') by (assert_diffs; easy).
assert (HC'B' : C' <> B') by (assert_diffs; easy).
destruct (or_lta2_conga A B C A' B' C') as [|[|]]; auto.
- left; exists A', B', C'; repeat (split; Perp).
- right; right; exists A', B', C'; repeat (split; Perp).
- right; left; apply (l11_17 A' B' C'); try (apply conga_sym); Perp.
Qed.

Lemma acute_chara : forall A B C A',
  betweenNonStrict A B A' -> B <> A' ->
  (acute A B C <-> lessThanAngles A B C A' B C).
Proof.
intros A B C A' HBet HBA'.
split.
- intro HAcute.
  destruct (acute_distincts A B C HAcute) as [HAB HCB].
  apply acute_obtuse__lta; auto.
  apply (acute_bet__obtuse A); auto.
- intro HLtA.
  destruct (lta_distincts A B C A' B C HLtA) as [HAB [HCB _]].
  assert (HNLtA : ~ lessThanAngles A B C A B C)
    by (intros [_ HNConga]; apply HNConga, conga_refl; auto).
  destruct (angle_partition A B C) as [|[HPer|HObt]]; auto;
  exfalso; apply HNLtA.
  + apply (conga_preserves_lta A B C A' B C); try (apply conga_refl); auto.
    apply conga_sym, conga_comm, l11_18_1; Perp.
  + apply (lta_trans _ _ _ A' B C); auto.
    apply acute_obtuse__lta; auto.
    apply (bet_obtuse__acute A); auto.
Qed.

Lemma obtuse_chara : forall A B C A',
  betweenNonStrict A B A' -> B <> A' ->
  (obtuse A B C <-> lessThanAngles A' B C A B C).
Proof.
intros A B C A' HBet HBA'.
split.
- intro HObt.
  destruct (obtuse_distincts A B C HObt) as [HAB [HCB _]].
  apply acute_obtuse__lta; auto.
  apply (bet_obtuse__acute A); auto.
- intro HLtA.
  destruct (lta_distincts A' B C A B C HLtA) as [_ [_ [HAB [HCB _]]]].
  assert (HNLtA : ~ lessThanAngles A B C A B C)
    by (intros [_ HNConga]; apply HNConga, conga_refl; auto).
  destruct (angle_partition A B C) as [HAcute|[HPer|HObt]]; auto;
  exfalso; apply HNLtA.
  + apply (lta_trans _ _ _ A' B C); auto.
    apply acute_obtuse__lta; auto.
    apply (acute_bet__obtuse A); auto.
  + apply (conga_preserves_lta A' B C A B C); try (apply conga_refl); auto.
    apply conga_sym, conga_comm, l11_18_1; Between; Perp.
Qed.

Lemma conga__acute : forall A B C,
  congruentAngles A B C A C B -> acute A B C.
Proof.
intros A B C HCongA.
destruct (conga_distinct A B C A C B HCongA) as [_ [HAB [HCB [HAC HBC]]]].
destruct (col_dec A B C) as [HCol|HNCol].
- apply out__acute, not_bet_out; trivial.
  intro HBet; apply HCB, eq_sym, between_equality with A;
  apply between_symmetry; trivial.
  apply (bet_conga__bet A B C); assumption.
- destruct (segment_construction C B C B) as [C' [HBet HCong]].
  assert (HBC' : B <> C') by (intro; treat_equalities; easy).
  apply acute_sym, acute_chara with C'; auto.
  destruct (l11_41 B C A C') as [HLt1 HLt2]; Col.
  apply (conga_preserves_lta B C A A B C'); trivial;
  [apply conga_comm, conga_sym; assumption|apply conga_pseudo_refl; auto].
Qed.

Lemma cong__acute : forall A B C,
  B <> C -> congruent A B A C -> acute A B C.
Proof.
intros A B C HBC HCong.
destruct (eq_dec_points A B) as [HAB|HAB]; [treat_equalities; easy|].
assert (HAC : A <> C) by (assert_diffs; easy).
apply conga__acute.
destruct (l11_51 A B C A C B) as [_ [HConga _]]; Cong.
Qed.

Lemma nlta__lea : forall A B C D E F,
  ~ lessThanAngles A B C D E F ->
  A <> B -> B <> C -> D <> E -> E <> F ->
  lessEqualAngles D E F A B C.
Proof.
intros A B C D E F HNLtA HAB HBC HDE HEF.
destruct (conga_dec D E F A B C) as [|HNConga];
[apply conga__lea; assumption|].
destruct (lea_total D E F A B C) as [|HLea]; auto.
exfalso; apply HNLtA; split; auto.
apply not_conga_sym; assumption.
Qed.

Lemma nlea__lta : forall A B C D E F,
  ~ lessEqualAngles A B C D E F  -> A <> B -> B <> C -> D <> E -> E <> F ->
  lessThanAngles D E F A B C.
Proof.
intros A B C D E F HNLea HAB HBC HDE HEF.
split.
- destruct (lea_total D E F A B C); auto; exfalso; auto.
- intro HConga; apply HNLea, conga__lea, conga_sym; assumption.
Qed.

(** The following lemmas express the triangle inequality
    only with predicates from Tarski :
    AC <= AB + BC, and AC = AB + BC <-> betweenNonStrict A B C
 *)

Lemma triangle_strict_inequality : forall A B C D,
  betweenNonStrict A B D -> congruent B C B D -> ~ betweenNonStrict A B C ->
  lessThan A C A D.
Proof.
intros A B C D HBet HCong HNBet.
destruct (col_dec A B C) as [HCol|HNCol].
- apply not_bet_out in HNBet; Col.
  destruct HNBet as [HAB [HCB [HBAC|HBCA]]].
  + split.
    * apply (le_transitivity _ _ B C);
      [apply le_comm; exists A; split; Between; Cong|].
      apply (l5_6 D B D A); Cong; exists B; split; Between; Cong.
    * intro HCong'; absurd (A = B); [easy|].
      apply between_symmetry in HBAC.
      apply (l7_17 C D); split; Cong;
      [apply (outer_transitivity_between _ _ B)
      |apply (outer_transitivity_between2 _ A)]; auto.
  + assert (HBet' : betweenNonStrict A C D)
      by (apply (between_exchange4 _ _ B); Between).
    split; [exists C; split; Cong|intro HCong'].
    assert (HCD : C = D) by (apply (between_cong A); auto).
    subst D; absurd (B = C); [easy|].
    apply (between_equality _ _ A); Between.
- assert (HAC : A <> C) by (intro; subst; Col).
  assert (HAD : A <> D) by (intro; treat_equalities; Col).
  assert (HBC : B <> C) by (intro; subst; Col).
  assert (HBD : B <> D) by (assert_diffs; easy).
  assert (HCD : C <> D) by (intro; subst; Col).
  assert (HNCol' : ~ collinear A C D) by (intro; apply HNCol; ColR).
  apply between_symmetry in HBet.
  apply l11_44_2; Col.
  assert (HConga : congruentAngles C D A D C B).
    {
    apply (l11_10 C D B D C B); Out.
    apply conga_comm, l11_44_1; Cong.
    intro; apply HNCol; ColR.
    }
  split.
  + apply lea_comm.
    exists B; repeat (split; auto).
    exists B; split; auto.
    right; Out.
  + intro HConga'.
    assert (HOut : onRay C A B).
      {
      apply (conga_os__out D); [|apply out_one_side; [Col|Out]].
      apply (conga_trans _ _ _ C D A); auto; apply conga_sym, conga_comm; auto.
      }
    apply HNCol; Col.
Qed.

Lemma triangle_inequality : forall A B C D,
  betweenNonStrict A B D -> congruent B C B D -> lessEqual A C A D.
Proof.
intros A B C D HBet HCong.
destruct (bet_dec A B C) as [HBet'|HNBet].
- destruct (eq_dec_points A B); [subst; Le|].
  assert (HCD : C = D) by (apply (construction_uniqueness A B B D); Cong).
  subst; Le.
- destruct (triangle_strict_inequality A B C D); auto.
Qed.

(* Unused in GeoCoq. *)
Lemma triangle_strict_inequality_2 : forall A B C A' B' C',
   betweenNonStrict A' B' C' -> congruent A B A' B' ->
   congruent B C B' C' -> ~ betweenNonStrict A B C ->
   lessThan A C A' C'.
Proof.
intros A B C A' B' C' HBet HCongA HCongB HNBet.
destruct (segment_construction A B B C) as [D [HBetD HCongD]].
apply (cong2_lt__lt A C A D); Cong;
[apply (triangle_strict_inequality _ B); Cong|].
apply (l2_11 _ B _ _ B'); Cong.
apply cong_transitivity with B C; trivial.
Qed.

Lemma triangle_inequality_2 : forall A B C A' B' C',
  betweenNonStrict A' B' C' -> congruent A B A' B' -> congruent B C B' C' ->
  lessEqual A C A' C'.
Proof.
intros A B C A' B' C' HBet HCongA HCongB.
destruct (segment_construction A B B C) as [D [HBetD HCongD]].
apply (l5_6 A C A D); Cong; [apply (triangle_inequality _ B); Cong|].
apply (l2_11 _ B _ _ B'); Cong.
apply cong_transitivity with B C; trivial.
Qed.

(** The following lemmas express the reverse triangle inequality
    only with predicates from Tarski :
    BC >= |AC - AB|, and BC = |AC - AB| <-> (A = B \/ A = C \/ onRay A B C)
 *)

Lemma triangle_strict_reverse_inequality : forall A B C D,
  onRay A B D -> congruent A C A D -> ~ onRay A B C -> lessThan B D B C.
Proof.
intros A B C D HOut HCong HNOut.
destruct HOut as [HBA [HDA [HBet|HBet]]].
- destruct (segment_construction A B B C) as [E [HBetE HCongE]].
  assert (HLt : lessThan A C A E).
    {
    apply triangle_strict_inequality with B; Cong.
    intro HBet'; apply HNOut; repeat split; auto.
    intro; treat_equalities; easy.
    }
  assert (HLt' : lessThan A D A E) by (apply (cong2_lt__lt A C A E); Cong).
  apply (cong2_lt__lt B D B E); Cong.
  destruct HLt' as [HLe HNCong]; split.
  + apply bet2_le2__le2356 with A A; Le.
  + intro; apply HNCong, l2_11 with B B; Cong.
- destruct (segment_construction B C C A) as [E [HBetE HCongE]].
  assert (HLt : lessThan B A B E).
    {
    apply triangle_strict_inequality with C; Cong.
    intro HBet'; apply HNOut; repeat split; Between.
    intro; treat_equalities; easy.
    }
  destruct HLt as [HLe HNCong]; split.
  + apply bet2_le2__le1245 with E A; Between.
    apply cong__le, cong_transitivity with C A; Cong.
  + intro; apply HNCong, l2_11 with D C; Between.
    apply cong_transitivity with C A; Cong.
Qed.

Lemma triangle_reverse_inequality : forall A B C D,
  onRay A B D -> congruent A C A D -> lessEqual B D B C.
Proof.
intros A B C D HABD HCong.
destruct (out_dec A B C) as [HOut|HNOut];
[|apply lt__le, (triangle_strict_reverse_inequality A); auto].
assert (HCD : C = D)
  by (assert_diffs; apply (l6_11_uniqueness A A C B); Cong; apply l6_6; auto).
subst; Le.
Qed.

(** This is half of Euclid Book I, Proposition 21:
  if D is inside the triangle ABC then BAC < BDC.
 *)

Lemma os3__lta : forall A B C D,
  sameSide A B C D -> sameSide B C A D -> sameSide A C B D ->
  lessThanAngles B A C B D C.
Proof.
intros A B C D HOSC HOSA HOSB.
assert (HE : insideAngle D A B C) by (apply os2__inangle; Side).
destruct HE as [_ [_ [_ [E [HEBet HUn]]]]].
assert (HNCol : ~ collinear A B C)
  by (apply (one_side_not_col123 _ _ _ D); auto).
assert (HNColA : ~ collinear B C A)
  by (apply (one_side_not_col123 _ _ _ D); auto).
assert (HNColB : ~ collinear A C B)
  by (apply (one_side_not_col123 _ _ _ D); auto).
assert (HNColD : ~ collinear A B D)
  by (apply (one_side_not_col124 _ _ C); auto).
assert (HNColD' : ~ collinear B C D)
  by (apply (one_side_not_col124 _ _ A); auto).
assert (HNColD'' : ~ collinear A C D)
  by (apply (one_side_not_col124 _ _ B); auto).
destruct HUn as [|HBOut]; [exfalso; subst; Col|].
assert (HAE : A <> E) by (intro; subst; Col5).
assert (HCE : C <> E) by (intro; subst; Col5).
assert (HAB : A <> B) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
assert (HBE : B <> E) by (assert_diffs; easy).
apply (lta_trans _ _ _ B E C).
- destruct (l11_41 E A B C) as [HLt1 HLt2]; auto;
  [intro; apply HNCol; ColR|].
  apply (conga_preserves_lta E A B B E C); try (apply conga_refl); auto.
  apply conga_left_comm, out2__conga; [Out|apply l6_6, bet_out; auto].
- assert (HOut : onRay E D B)
    by (apply (col_one_side_out _ A); Col; apply invert_one_side;
        apply (col_one_side _ C); Col; Side).
  assert (HDE : D <> E) by (assert_diffs; easy).
  assert (HBD : B <> D) by (intro; subst; Col).
  assert (HCD : C <> D) by (intro; subst; Col).
  destruct (l11_41 D E C B) as [HLt1 HLt2]; auto;
  [intro; apply HNCol; ColR|apply out2__bet; auto|].
  apply (conga_preserves_lta D E C C D B); try (apply conga_pseudo_refl); auto.
  apply out2__conga; [apply l6_6; assumption|Out].
Qed.

(** This is Theorem 18.17 from Martin *)

Lemma bet_le__lt : forall A B C D,
  betweenNonStrict A D B -> A <> D -> D <> B -> lessEqual A C B C ->
  lessThan D C B C.
Proof.
intros A B C D HBet HAD HBD HLe.
assert (HAB : B <> A) by (intro; treat_equalities; auto).
apply lt_comm.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec C D B) as [HBet'|HNBet]; [apply bet__lt1213; assumption|].
  assert (HOut : onRay D C B) by (apply not_bet_out; [ColR|exact HNBet]).
  assert (HCD : C <> D) by (assert_diffs; easy).
  assert (HBet' : betweenNonStrict C D A)
    by (apply (l6_2 B); try (apply l6_6); Between).
  apply (le3456_lt__lt _ _ C A); [apply bet__lt1213; auto|Le].
- assert (HAC : A <> C) by (intro; subst; Col).
  assert (HBC : B <> C) by (intro; subst; Col).
  apply l11_44_2; [intro; apply HNCol; ColR|].
  apply (lea123456_lta__lta _ _ _ C A B).
  + apply lea_out4__lea with C A C B; try apply out_trivial; auto;
    [|apply l6_6, bet_out; Between].
    apply l11_44_2bis; Col; Le.
  + assert (HNCol' : ~ collinear D A C) by (intro; apply HNCol; ColR).
    assert (HCD : C <> D) by (intro; subst; Col).
    destruct (l11_41 D A C B) as [HLt1 HLt2]; auto.
    apply (conga_preserves_lta D A C C D B); try (apply conga_refl); auto.
    apply (l11_10 D A C C A D); try (apply out_trivial);
    try (apply conga_pseudo_refl); auto.
    apply l6_6, bet_out; auto.
Qed.

Lemma cong2__ncol : forall P A B C,
  A <> B -> B <> C -> A <> C ->
  congruent A P B P -> congruent A P C P -> ~ collinear A B C.
Proof.
assert (Haux : forall P A B C, A <> B -> B <> C ->
                 congruent A P C P -> congruent B P C P ->
                 ~ betweenNonStrict A B C)
  by (intros P A B C HAB HBC HCong1 HCong2 HBet;
      apply (bet_le__lt A C P B); Le).
intros P A B C HAB HBC HAC HCong1 HCong2.
assert (HCong3 : congruent B P C P) by (apply cong_transitivity with A P; Cong).
intros [HBet|[HBet|HBet]]; revert HBet; apply (Haux P); Cong.
Qed.

Lemma cong4_cop2__eq : forall A B C P Q,
  A <> B -> B <> C -> A <> C ->
  congruent A P B P -> congruent A P C P -> Coplanar A B C P ->
  congruent A Q B Q -> congruent A Q C Q -> Coplanar A B C Q ->
  P = Q.
Proof.
intros A B C P Q HAB HBC HAC HCongP1 HCongP2 HCopP HCongQ1 HCongQ2 HCopQ.
assert (HNCol : ~ collinear A B C) by (apply (cong2__ncol P); auto).
destruct (eq_dec_points P Q) as [|HPQ]; [assumption|exfalso; apply HNCol].
assert (Haux : forall R, collinear P Q R ->
                         congruent A R B R /\ congruent A R C R)
  by (intros R HR; split; apply cong_commutativity, (l4_17 P Q); Cong).
destruct (midpoint_existence A B) as [D HD].
assert (HAD : A <> D) by (assert_diffs; easy).
assert (HCol1 : collinear P Q D).
  {
  assert (HCopD : Coplanar A B C D) by Cop.
  apply cong3_cop2__col with A B; Cong;
  apply coplanar_pseudo_trans with A B C; Cop.
  }
destruct (diff_col_ex3 P Q D HCol1) as [R1 [HPR1 [HQR1 [HDR1 HColR1]]]].
destruct (segment_construction R1 D R1 D) as [R2 [HBet HCong]].
assert (HR1R2 : R1 <> R2) by (intro; treat_equalities; easy).
assert (HColR2 : collinear P Q R2) by ColR.
destruct (Haux R1) as [HR1B HR1C]; trivial.
destruct (Haux R2) as [HR2B HR2C]; trivial.
assert (HCongR : congruent A R1 A R2).
  {
  assert (HPer : rightAngle A D R1) by (apply l8_2; exists B; split; Cong).
  apply l10_12 with D D; Cong.
  apply per_col with R1; ColR.
  }
apply cong3_cop2__col with R1 R2; auto;
[apply col_cop2__cop with P Q; auto..| |].
- apply cong_transitivity with A R1; [|apply cong_transitivity with A R2]; Cong.
- apply cong_transitivity with A R1; [|apply cong_transitivity with A R2]; Cong.
Qed.

Lemma t18_18_aux : forall A B C D E F,
  congruent A B D E -> congruent A C D F -> lessThanAngles F D E C A B ->
  ~ collinear A B C -> ~ collinear D E F -> lessThan E F B C.
Proof.
intros A B C D E F HCongAB HCongAC HLtA HNCol1 HNCol2.
destruct (lta_distincts F D E C A B HLtA) as [HFD [HED [HCA [HBA _]]]].
destruct (angle_construction_1 C A B F D E) as [G0 [HConga0 HOS0]]; Col.
assert (HNCol0 : ~ collinear F D G0)
  by (apply (one_side_not_col123 _ _ _ E); auto).
assert (HDG0 : D <> G0) by (assert_diffs; easy).
destruct (segment_construction_3 D G0 A B) as [G [HOut HCong]]; auto.
assert (HDG : D <> G) by (assert_diffs; easy).
assert (HConga : congruentAngles C A B F D G)
  by (apply (l11_10 C A B F D G0); Out).
assert (HOS : sameSide F D G E).
  {
  apply (one_side_transitivity _ _ _ G0); auto.
  apply invert_one_side, out_one_side; Col.
  apply l6_6; auto.
  }
assert (HNCol3 : ~ collinear F D G)
  by (apply (one_side_not_col123 _ _ _ E); auto).
clear dependent G0.
destruct (l11_49 C A B F D G) as [HCongBC _]; Cong.
apply (cong2_lt__lt F E F G); Cong.
apply (conga_preserves_lta _ _ _ _ _ _ F D E F D G) in HLtA;
try (apply conga_refl); auto.
assert (HCongG : congruent D G D E)
  by (apply (cong_transitivity _ _ A B); auto).
clear dependent A; clear dependent B.
assert (HNCol5 : ~ collinear D E G).
  {
  intro; destruct HLtA as [HLeA HNConga]; apply HNConga.
  apply (l11_10 F D G F D G); try (apply out_trivial);
  try (apply conga_refl); auto.
  apply (col_one_side_out _ F); Col; Side.
  }
assert (HIn : insideAngle E F D G) by (apply lea_in_angle; destruct HLtA; auto).
destruct HIn as [_ [_ [_ [H [HBetH [HHD|HOutH]]]]]];
[exfalso; subst; apply HNCol3; Col|].
destruct (eq_dec_points H E) as [|HHE].
- subst H; apply bet__lt1213; [intro; subst; Col|exact HBetH].
- assert (HLtH : lessThan H E H G).
    {
    apply (triangle_strict_reverse_inequality D); [exact HOutH|Cong|].
    intro HOutG; apply HNCol5.
    assert (HHD : H <> D) by (assert_diffs; easy).
    apply out_col in HOutH; apply out_col in HOutG; ColR.
    }
  destruct (segment_construction F H H E) as [E' [HBetE' HCongE']].
  apply le1234_lt__lt with F E'; [apply (triangle_inequality F H E E'); Cong|].
  apply (bet2_lt_le__lt H H F G F E'); Cong.
  apply (cong2_lt__lt H E H G); Cong.
Qed.

(** This is Euclid Book I, Proposition 24. *)

Lemma t18_18 : forall A B C D E F,
  congruent A B D E -> congruent A C D F ->
  lessThanAngles F D E C A B ->
  lessThan E F B C.
Proof.
intros A B C D E F HCongAB HCongAC HLtA.
destruct (lta_distincts F D E C A B HLtA) as [HFD [HED [HCA [HBA HCB]]]].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec B A C) as [HBet|HNBet].
  + destruct (segment_construction E D A C) as [C' [HBet' HCong']].
    apply (cong2_lt__lt E F E C'); Cong; [|apply (l2_11 _ D _ _ A); Cong].
    apply (triangle_strict_inequality _ D); auto;
    [apply (cong_transitivity _ _ A C); Cong|].
    intro; destruct HLtA as [_ HNConga]; apply HNConga.
    apply conga_line; Between.
  + exfalso; apply (nlta C A B), (lea123456_lta__lta _ _ _ F D E); auto.
    apply l11_31_1; auto.
    apply not_bet_out; Col; Between.
- destruct (col_dec D E F) as [HCol'|HNCol'].
  + destruct (bet_dec F D E) as [HBet|HNBet].
    * exfalso; apply (nlta F D E), (lea456789_lta__lta _ _ _ C A B); auto.
      apply l11_31_2; auto.
    * apply not_bet_out in HNBet; Col.
      destruct (segment_construction_3 A B A C) as [F' [HOut HCong]]; auto.
      apply (cong2_lt__lt B F' B C); Cong.
      -- apply (triangle_strict_reverse_inequality A); Cong.
         intro; destruct HLtA as [_ HNConga]; apply HNConga.
         apply l11_21_b; auto.
         apply l6_6; auto.
      -- apply (out_cong_cong A _ _ D); auto; [apply l6_6; auto|].
         apply (cong_transitivity _ _ A C); auto.
  + apply (t18_18_aux A _ _ D); Col.
Qed.

Lemma t18_19 : forall A B C D E F,
  A <> B -> A <> C ->
  congruent A B D E -> congruent A C D F -> lessThan E F B C ->
  lessThanAngles F D E C A B.
Proof.
intros A B C D E F HAB HAC HCongAB HCongAC HLt.
assert (HDE : D <> E) by (assert_diffs; easy).
assert (HDF : D <> F) by (assert_diffs; easy).
apply nlea__lta; auto.
intro HLeA.
destruct (conga_dec C A B F D E) as [HConga|HNConga].
- exfalso; destruct HLt as [HLe HNCong]; apply HNCong.
  destruct (l11_49 C A B F D E); Cong.
- apply (not_and_lt E F B C); split; auto.
  apply (t18_18 D _ _ A); Cong.
  split; auto.
Qed.

Lemma acute_trivial : forall A B,
  A <> B -> acute A B A.
Proof.
intros A B HAB.
destruct (not_col_exists A B HAB) as [P HNCol].
assert (HC : exists C, rightAngle C B A /\ congruent C B A B /\
                       sameSide A B C P)
  by (apply (ex_per_cong A B B P A B HAB HAB); Col; exists A).
destruct HC as [C [HPer [HCong HOS]]].
assert (HCB : C <> B) by (assert_diffs; easy).
exists A, B, C; split; [apply l8_2; auto|split].
- exists A; split; [apply inangle1123; auto|apply conga_refl; auto].
- intro HConga.
  assert (HOut : onRay B A C) by (apply (l11_21_a A B A A B C); Out).
  apply (per_not_col C B A); auto.
  apply out_col in HOut; Col.
Qed.

Lemma acute_not_per : forall A B C,
  acute A B C -> ~ rightAngle A B C.
Proof.
intros A B C [A' [B' [C' [HPer' [HLeA HNConga]]]]] HPer.
apply HNConga.
destruct (lea_distincts A B C A' B' C' HLeA) as [HAB [HCB [HA'B' HC'B']]].
apply (l11_16 A B C A' B' C'); auto.
Qed.

Lemma angle_bisector : forall A B C,
  A <> B -> C <> B ->
  exists P, insideAngle P A B C /\ congruentAngles P B A P B C.
Proof.
intros A B C HAB HCB.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C) as [HBet|HOut].
  + destruct (not_col_exists A B) as [Q HNCol]; trivial.
    destruct (l10_15 A B B Q) as [P [HPerp HOS]]; Col.
    assert (HPB : P <> B) by (assert_diffs; easy).
    exists P; split; [apply in_angle_line; easy|].
    apply l11_18_1; Perp.
  + apply not_bet_out in HOut; trivial.
    exists C; split.
    * repeat split; auto.
      exists C; split; Between.
      right; Out.
    * apply l11_21_b; Out.
- destruct (l6_11_existence B B A C) as [C0 [HOut HCong]]; auto.
  destruct (midpoint_existence A C0) as [P HP].
  exists P.
  assert (HNCol1 : ~ collinear A B C0)
    by (intro; apply HNCol; apply out_col in HOut; ColR).
  assert (HPB : P <> B) by (intro; subst P; apply HNCol1; Col).
  assert (HC0B : C0 <> B) by (assert_diffs; easy).
  split.
  + apply (l11_25 P A B C0); Out.
    repeat split; auto.
    exists P; split; Between.
    right; Out.
  + destruct (l11_51 B P A B P C0); Cong;
    [intro; treat_equalities; Col|].
    apply (l11_10 P B A P B C0); Out.
Qed.

Lemma reflectl__conga : forall A B P P',
  A <> B -> B <> P ->
  reflectionStrict P P' A B ->
  congruentAngles A B P A B P'.
Proof.
intros A B P P' HAB HBP HRefl.
destruct HRefl as [[A' [HMid HCol]] [HPerp|Heq]];
[|subst; apply conga_refl; auto].
destruct (eq_dec_points A' B) as [|HA'B].
- subst A'.
  assert (HBP' : B <> P') by (assert_diffs; easy).
  apply l11_16; auto; apply perp_per_1;
  [apply perp_col1 with P'|apply perp_col1 with P]; Col; Perp.
- assert (HA'P : A' <> P) by (assert_diffs; easy).
  assert (HA'P' : A' <> P') by (assert_diffs; easy).
  destruct HMid as [HBet HCong].
  destruct (l11_49 B A' P B A' P') as [HCong1 [HConga1 HConga2]]; Cong.
  + apply l11_16; auto;
    apply perp_per_1, perp_left_comm, perp_col with A; Col;
    [apply perp_col1 with P'|apply perp_col1 with P]; Col; Perp.
  + destruct (bet_dec A' B A) as [HBBet|HBOut];
    [apply l11_13 with A' A'; assumption|].
    apply not_bet_out in HBOut; Col.
    apply l6_6 in HBOut.
    apply l11_10 with A' P A' P'; trivial; apply out_trivial;
    assert_diffs; auto.
Qed.

Lemma conga_cop_out_reflectl__out : forall A B C P T T',
  ~ onRay B A C -> Coplanar A B C P -> congruentAngles P B A P B C ->
  onRay B A T -> reflectionStrict T T' B P ->
  onRay B C T'.
Proof.
intros A B C P T T' HNOut HCop HConga HOut HRefl.
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [HPB [HAB [_ HCB]]]].
assert (HTB : T <> B) by (assert_diffs; easy).
assert (HConga1 : congruentAngles P B T P B T')
  by (apply reflectl__conga; auto; apply is_image_spec_rev, HRefl).
apply is_image_is_image_spec in HRefl; auto.
assert (HT'B : T' <> B) by (exact (conga_diff56 _ _ _ _ _ _ HConga1)).
apply (conga_os__out P).
- apply conga_trans with P B A; [apply conga_sym; assumption|].
  apply l11_10 with P T P T'; try (apply out_trivial); auto.
- exists A; split; apply l9_2;
  [destruct (conga_cop__or_out_ts P B A C); Cop; contradiction|].
  apply out_two_sides_two_sides with T B; Col.
  apply invert_two_sides, l10_14; auto.
  intro; subst T'.
  apply HNOut.
  assert (HColT : collinear T B P) by (apply l10_8, HRefl).
  assert (HColA : collinear P B A) by ColR.
  assert (HColC : collinear P B C) by (apply (col_conga_col P B A); assumption).
  apply not_bet_out; [ColR|].
  intro HBet.
  apply (per_not_col P B A); auto.
  apply l11_18_2 with C; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma col_conga_cop_reflectl__col : forall A B C P T T',
  ~ onRay B A C -> Coplanar A B C P -> congruentAngles P B A P B C ->
  collinear B A T -> reflectionStrict T T' B P ->
  collinear B C T'.
Proof.
intros A B C P T T' HNOut HCop HConga HCol HRefl.
destruct (eq_dec_points B T) as [|HBT].
- subst; assert (HTT' : T = T'); [|subst; Col].
  apply (l10_6_uniqueness_spec T P T); trivial; apply col__refl; Col.
- destruct (out_dec B A T) as [HOut|HNOut'];
  [apply out_col, conga_cop_out_reflectl__out with A P T; assumption|].
  destruct (segment_construction A B A B) as [A' [HA'1 HA'2]].
  destruct (segment_construction C B C B) as [C' [HC'1 HC'2]].
  assert (HOutC' : onRay B C' T'); [|ColR].
  destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [HPB [HAB [_ HCB]]]].
  assert (HA'B : A' <> B) by (intro; treat_equalities; easy).
  assert (HC'B : C' <> B) by (intro; treat_equalities; easy).
  apply conga_cop_out_reflectl__out with A' P T; trivial.
  + intro; apply HNOut.
    apply l6_2 with A'; auto.
    apply between_symmetry, l6_2 with C'; try (apply l6_6); Between.
  + destruct (col_dec A B C); [exists C'; left; split; ColR|].
    apply coplanar_pseudo_trans with A B C; Cop.
  + apply conga_comm, l11_13 with A C; auto; apply conga_comm; assumption.
  + apply l6_2 with A; try (apply between_symmetry); auto.
    apply not_out_bet; Col.
Qed.

Lemma conga2_cop2__col : forall A B C P P',
  ~ onRay B A C ->
  congruentAngles P B A P B C -> congruentAngles P' B A P' B C ->
  Coplanar A B P P' -> Coplanar B C P P' ->
  collinear B P P'.
Proof.
intros A B C P P' HNOut HP HP' HCopA HCopC.
destruct (conga_distinct _ _ _ _ _ _ HP) as [_ [HPB [HAB [_ HCB]]]].
destruct (conga_distinct _ _ _ _ _ _ HP') as [_ [HP'B _]].
destruct (l6_11_existence B B A C) as [C' [HC'1 HC'2]]; auto.
destruct (l11_49 P B A P B C') as [HCong1 _]; Cong;
[apply l11_10 with P A P C; try apply out_trivial; auto|].
destruct (l11_49 P' B A P' B C') as [HCong2 _]; Cong;
[apply l11_10 with P' A P' C; try apply out_trivial; auto|].
apply cong3_cop2__col with A C'; Cong;
[Cop|apply coplanar_perm_12, col_cop__cop with C; Col; Cop|].
intro; subst; auto.
Qed.

Lemma conga2_cop2__col_1 : forall A B C P P',
  ~ collinear A B C ->
  congruentAngles P B A P B C -> congruentAngles P' B A P' B C ->
  Coplanar A B C P -> Coplanar A B C P' ->
  collinear B P P'.
Proof.
intros A B C P P' HNCol HP HP' HCop HCop'.
apply conga2_cop2__col with A C; trivial; [intro H; apply HNCol; Col|..];
apply coplanar_pseudo_trans with A B C; Cop.
Qed.

Lemma col_conga__conga : forall A B C P P',
  congruentAngles P B A P B C -> collinear B P P' -> B <> P' ->
  congruentAngles P' B A P' B C.
Proof.
intros A B C P P' HConga HCol HBP'.
destruct (bet_dec P B P') as [HBet|HNBet]; [apply l11_13 with P P; auto|].
apply not_bet_out in HNBet; Col.
apply l6_6 in HNBet.
apply conga_distinct in HConga; spliter.
apply l11_10 with P A P C; try (apply out_trivial); auto.
Qed.

Lemma cop_inangle__ex_col_inangle : forall A B C P Q,
  ~ onRay B A C -> insideAngle P A B C -> Coplanar A B C Q ->
  exists R, insideAngle R A B C /\ P <> R /\ collinear P Q R.
Proof.
intros A B C P Q HNOut HIn HCop.
destruct (inangle_distincts A B C P HIn) as [HAB [HCB HPB]].
assert (HAC : A <> C) by (intro; subst; apply HNOut, out_trivial; auto).
destruct (eq_dec_points P Q) as [|HPQ].
- subst Q.
  destruct (eq_dec_points A P);
  [subst P; exists C; split; Col; apply inangle3123; auto|].
  exists A; split; Col; apply inangle1123; auto.
- destruct (col_dec B P Q) as [HCol|HNCol1].
  + destruct (segment_construction B P B P) as [R [HR1 HR2]].
    assert (HPR : P <> R) by (assert_diffs; easy).
    assert (HRB : R <> B) by (assert_diffs; easy).
    exists R; split; [|split; ColR].
    apply l11_25 with P A C; try (apply out_trivial); auto.
    apply l6_6, bet_out; auto.
  + assert (HQB : Q <> B) by (intro; subst; Col).
    destruct (col_dec A B C) as [HCol|HNCol2];
    [exists Q; split; Col; apply in_angle_line; auto; apply not_out_bet; auto|].
    assert (Haux : forall X Y, insideAngle P X B Y -> ~ collinear X B Y ->
                     ~ collinear B X P -> Coplanar X B Y Q ->
                     exists R, insideAngle R X B Y /\ P <> R /\
                               collinear P Q R).
      {
      intros X Y HInP HNCol HNColP HCopQ.
      assert (HXB : X <> B) by (assert_diffs; easy).
      assert (HYB : Y <> B) by (assert_diffs; easy).
      destruct (cop_not_par_same_side B P Q P P X) as [Q0 [HCol1 HOS]]; Col;
      [apply coplanar_pseudo_trans with X B Y; Cop|].
      destruct (os_distincts B P X Q0 HOS) as [_ [_ [HBQ0 [_ HPQ0]]]].
      destruct (one_side_dec B X P Q0) as [HOS'|HNOS].
      - exists Q0; split; Col.
        apply in_angle_trans with P; [apply os2__inangle; assumption|trivial].
      - assert (HR : exists R, betweenNonStrict P R Q0 /\ collinear P Q R /\
                               collinear B X R).
          {
          destruct (col_dec B X Q0); [exists Q0; split; Between; Col|].
          destruct (cop_nos__ts B X P Q0) as [_ [_ [R [HCol' HBet]]]];
          Col; Cop.
          exists R; split; trivial; split; ColR.
          }
        destruct HR as [R [HR1 [HR2 HR3]]].
        assert (HPR : P <> R) by (intro; subst; apply HNColP, HR3).
        exists R; split; auto.
        apply out321__inangle; auto.
        apply col_one_side_out with P; trivial.
        apply one_side_transitivity with Q0; trivial.
        apply one_side_not_col124 in HOS.
        apply invert_one_side, out_one_side; Col.
        apply l6_6, bet_out; auto.
      }
    destruct (col_dec B C P) as [HCol|HNCol3].
    * apply Haux; auto; intro; apply HNCol2; ColR.
    * destruct (Haux C A) as [R [HR1 HR2]]; Cop; [apply l11_24, HIn|Col|].
      exists R; split; [apply l11_24|]; assumption.
Qed.

Lemma col_inangle2__out : forall A B C P Q,
  ~ betweenNonStrict A B C -> insideAngle P A B C -> insideAngle Q A B C ->
  collinear B P Q ->
  onRay B P Q.
Proof.
intros A B C P Q HNBet HP HQ HCol.
destruct (inangle_distincts A B C P HP) as [HAB [HCB HPB]].
destruct (inangle_distincts A B C Q HQ) as [_ [_ HQB]].
destruct (col_dec A B C) as [HCol'|HNCol].
- assert (HOut : onRay B A C) by (apply not_bet_out; assumption).
  apply l6_7 with A; [apply l6_6|]; apply in_angle_out with C; auto.
- destruct (col_dec B A P) as [HCol1|HNCol1];
  [apply l6_7 with A; [apply l6_6|]; apply col_in_angle_out with C; ColR|].
  apply col_one_side_out with A; trivial.
  apply one_side_transitivity with C; [|apply one_side_symmetry];
  apply invert_one_side, in_angle_one_side; Col.
  intro; apply HNCol1; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma inangle2__inangle_or : forall A B C P Q,
  insideAngle P A B C -> insideAngle Q A B C -> ~ collinear A B C ->
  ~ collinear B A P -> ~ collinear B C P -> ~ collinear B A Q ->
  ~ collinear B C Q -> ~ collinear B P Q ->
  insideAngle Q P B C \/ insideAngle Q P B A.
Proof.
intros A B C P Q HP HQ HNCol HNCol1 HNCol2 HNCol3 HNCol4 HNCol5.
assert (HP' := l11_24 P A B C HP).
assert (HQ' := l11_24 Q A B C HQ).
destruct (cop__one_or_two_sides B P A Q) as [HTS|HOS]; Col;
[apply coplanar_perm_2, (coplanar_trans_1 C); Cop; Col| |].
- left; apply os2__inangle; apply invert_one_side;
  [exists A; split; Side; apply in_angle_two_sides; Col|].
  apply (one_side_transitivity _ _ _ A); [|apply one_side_symmetry];
  apply in_angle_one_side; Col.
- right; apply os2__inangle; [exact HOS|].
  apply invert_one_side, (one_side_transitivity _ _ _ C);
  [|apply one_side_symmetry]; apply in_angle_one_side; Col.
Qed.

Lemma inangle2__lea : forall A B C P Q,
  insideAngle P A B C -> insideAngle Q A B C ->
  lessEqualAngles P B Q A B C.
Proof.
intros A B C P Q HP HQ.
assert (HP' := l11_24 P A B C HP).
assert (HQ' := l11_24 Q A B C HQ).
destruct (inangle_distincts A B C P HP) as [HAB [HCB HPB]].
destruct (inangle_distincts A B C Q HQ) as [_ [_ HQB]].
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (bet_dec A B C); [apply l11_31_2; auto|].
  apply l11_31_1; auto.
  assert (HOut : onRay B A C) by (apply not_bet_out; assumption).
  apply l6_7 with A; [apply l6_6|]; apply in_angle_out with C; auto.
- assert (HNBet : ~ betweenNonStrict A B C) by (intro; apply HNCol; Col).
  assert (HOutA : forall X, insideAngle X A B C -> collinear B A X ->
                            onRay B A X)
    by (intros X HX HColX; apply col_in_angle_out with C; auto).
  assert (HOutC : forall X, insideAngle X A B C -> collinear B C X ->
                            onRay B C X)
    by (intros X HX HColX; apply col_in_angle_out with A;
        [easy|intro; apply HNBet; Between|apply l11_24, HX]).
  destruct (col_dec B P Q) as [HCol1|HNCol1];
  [apply l11_31_1; auto; apply col_inangle2__out with A C; auto|].
  destruct (col_dec B A P) as [HCol2|HNCol2];
  [exists Q; split; [|apply out2__conga]; auto; Out|].
  destruct (col_dec B C P) as [HCol3|HNCol3];
  [apply lea_right_comm; exists Q; split; [|apply out2__conga]; auto; Out|].
  destruct (col_dec B A Q) as [HCol4|HNCol4];
  [apply lea_left_comm; exists P; split; [|apply out2__conga]; auto; Out|].
  destruct (col_dec B C Q) as [HCol5|HNCol5];
  [apply lea_comm; exists P; split; [|apply out2__conga]; auto; Out|].
  destruct (inangle2__inangle_or A B C P Q) as [HIn|HIn];
  [assumption|assumption|Col..| |].
  + apply (lea_trans _ _ _ P B C); [apply inangle__lea, HIn|].
    apply lea_comm, inangle__lea, HP'.
  + apply (lea_trans _ _ _ A B P); [apply lea_right_comm, inangle__lea, HIn|].
    apply inangle__lea, HP.
Qed.

Lemma conga_inangle_per__acute : forall A B C P,
  rightAngle A B C -> insideAngle P A B C -> congruentAngles P B A P B C ->
  acute A B P.
Proof.
intros A B C P HPer HP1 HP2.
destruct (inangle_distincts A B C P HP1) as [HAB [HCB HPB]].
assert (HNCol : ~ collinear A B C) by (apply per_not_col; auto).
exists A, B, C; split; trivial.
split; [apply inangle__lea, HP1|intro HAbs].
assert (HPer' : rightAngle A B P)
  by (apply l11_17 with A B C, conga_sym; trivial).
apply HNCol, col_permutation_1, cop_per2__col with P; Cop.
apply l11_17 with A B P; trivial.
apply conga_comm, HP2.
Qed.

Lemma conga_inangle2_per__acute : forall A B C P Q,
  rightAngle A B C ->
  insideAngle P A B C -> congruentAngles P B A P B C -> insideAngle Q A B C ->
  acute P B Q.
Proof.
intros A B C P Q HPer HP1 HP2 HQ.
assert (HP' := l11_24 P A B C HP1).
assert (HQ' := l11_24 Q A B C HQ).
destruct (inangle_distincts A B C P HP1) as [HAB [HCB HPB]].
destruct (inangle_distincts A B C Q HQ) as [_ [_ HQB]].
assert (HNCol : ~ collinear A B C) by (apply per_not_col; auto).
assert (HAcute : acute A B P)
  by (apply conga_inangle_per__acute with C; assumption).
assert (HNCol1 : ~ collinear P B A).
  {
  intro HCol.
  assert (HCol' : collinear P B C) by (apply (col_conga_col P B A); assumption).
  apply HNCol; ColR.
  }
assert (HNCol2 : ~ collinear P B C)
  by (apply (ncol_conga_ncol P B A); assumption).
assert (HNBet : ~ betweenNonStrict A B C) by (intro; apply HNCol; Col).
destruct (col_dec B A Q) as [HCol1|HNCol3].
- assert (HOut : onRay B A Q) by (apply col_in_angle_out with C; Col).
  apply (acute_conga__acute A B P); trivial.
  apply conga_left_comm, out2__conga; [apply out_trivial|apply l6_6]; auto.
- destruct (col_dec B C Q) as [HCol2|HNCol4].
  + assert (HOut : onRay B C Q)
      by (apply col_in_angle_out with A; Between; Col).
    apply (acute_conga__acute A B P); trivial.
    apply conga_left_comm, l11_10 with P A P C; try (apply out_trivial); auto.
    apply l6_6; assumption.
  + destruct (col_dec B P Q) as [HCol3|HNCol5];
    [apply out__acute, col_inangle2__out with A C; assumption|].
    destruct (inangle2__inangle_or A B C P Q) as [HIn|HIn];
    [assumption|assumption|Col..| |].
    * apply (acute_lea_acute _ _ _ P B C);
      [apply (acute_conga__acute A B P), conga_left_comm; assumption|].
      exists Q; split; [exact HIn|apply conga_refl; auto].
    * apply (acute_lea_acute _ _ _ A B P); [exact HAcute|].
      apply lea_comm; exists Q; split; [exact HIn|].
      apply conga_pseudo_refl; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma lta_os__ts : forall A O B P,
  ~ collinear A O P -> lessThanAngles A O P A O B -> sameSide O A B P ->
  oppositeSides O P A B.
Proof.
intros A O B P HNC [HLeA HNCong] HOS.
assert (HAO : A <> O) by (intro; subst; apply HNC; Col).
assert (HNC' : ~ collinear O B P).
  {
  intro HCol; apply HNCong, out2__conga;
  [apply out_trivial; auto|apply (col_one_side_out O A); assumption].
  }
apply invert_two_sides, in_angle_two_sides; [Col|Col|].
apply lea_in_angle; [assumption|apply invert_one_side, HOS].
Qed.

Lemma bet__suppa : forall A B C A',
  A <> B -> B <> C -> B <> A' -> betweenNonStrict A B A' ->
  supplementary A B C C B A'.
Proof.
intros A B C A' HAB HBC HBA' HBet.
split; auto.
exists A'; split; trivial.
apply conga_refl; auto.
Qed.

Lemma ex_suppa : forall A B C,
  A <> B -> B <> C -> exists D E F, supplementary A B C D E F.
Proof.
intros A B C HAB HBC.
destruct (segment_construction A B A B) as [A' [HBet HCong]].
exists C, B, A'.
apply bet__suppa; auto.
intro; treat_equalities; auto.
Qed.

Lemma suppa_right_comm : forall A B C D E F,
  supplementary A B C D E F -> supplementary A B C F E D.
Proof.
intros A B C D E F [HAB [A' [HBet HConga]]].
split; auto.
exists A'; split; auto.
apply conga_left_comm, HConga.
Qed.

Lemma suppa_left_comm : forall A B C D E F,
  supplementary A B C D E F -> supplementary C B A D E F.
Proof.
intros A B C D E F [HAB [A' [HBet HConga]]].
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [HDE [HFE [HCB HA'B]]]].
split; auto.
destruct (segment_construction C B C B) as [C' [HBet' HCong]].
exists C'; split; auto.
apply conga_trans with C B A'; trivial.
assert (HC'B : C' <> B) by (intro; treat_equalities; easy).
apply conga_left_comm, l11_14; Between.
Qed.

Lemma suppa_comm : forall A B C D E F,
  supplementary A B C D E F -> supplementary C B A F E D.
Proof.
intros A B C D E F HSuppA.
apply suppa_left_comm, suppa_right_comm, HSuppA.
Qed.

Lemma suppa_sym : forall A B C D E F,
  supplementary A B C D E F -> supplementary D E F A B C.
Proof.
intros A B C D E F [HAB [A' [HBet HConga]]].
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [HDE [HFE [HCB HA'B]]]].
split; auto.
destruct (segment_construction D E D E) as [D' [HBet' HCong]].
exists D'; split; auto.
assert (HD'E : D' <> E) by (intro; treat_equalities; easy).
apply conga_right_comm, l11_13 with A' D; Between.
apply conga_sym, conga_right_comm, HConga.
Qed.

Lemma conga2_suppa__suppa : forall A B C D E F A' B' C' D' E' F',
  congruentAngles A B C A' B' C' -> congruentAngles D E F D' E' F' ->
  supplementary A B C D E F ->
  supplementary A' B' C' D' E' F'.
Proof.
intros A B C D E F A' B' C' D' E' F' HConga1 HConga2
[HAB [A0 [HBet HConga]]].
assert (HSuppA : supplementary A B C D' E' F').
  {
  split; auto.
  exists A0; split; trivial.
  apply conga_trans with D E F; [apply conga_sym|]; assumption.
  }
apply suppa_sym.
apply suppa_sym in HSuppA.
destruct HSuppA as [HD'E' [D0 [HBet' HConga']]].
split; auto.
exists D0; split; trivial.
apply conga_trans with A B C; [apply conga_sym|]; assumption.
Qed.

Lemma suppa2__conga456 : forall A B C D E F D' E' F',
  supplementary A B C D E F -> supplementary A B C D' E' F' ->
  congruentAngles D E F D' E' F'.
Proof.
intros A B C D E F D' E' F' [HAB [A' [HBet HConga]]] [_ [A'' [HBet' HConga']]].
apply conga_trans with C B A'; trivial.
apply conga_trans with C B A''; [|apply conga_sym, HConga'].
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [_ [_ [HCB HA'B]]]].
destruct (conga_distinct _ _ _ _ _ _ HConga') as [_ [_ [_ [_ HA''B]]]].
apply out2__conga; [apply out_trivial; auto|apply l6_2 with A; Between].
Qed.

Lemma suppa2__conga123 : forall A B C D E F A' B' C',
  supplementary A B C D E F -> supplementary A' B' C' D E F ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C D E F A' B' C' HSuppA1 HSuppA2.
apply (suppa2__conga456 D E F); apply suppa_sym; assumption.
Qed.

Lemma bet_out__suppa : forall A B C D E F,
  A <> B -> B <> C ->
  betweenNonStrict A B C -> onRay E D F -> supplementary A B C D E F.
Proof.
intros A B C D E F HAB HBC HBet HOut.
split; auto.
exists C; split; auto.
apply l11_21_b; trivial.
apply out_trivial; auto.
Qed.

Lemma bet_suppa__out : forall A B C D E F,
  betweenNonStrict A B C -> supplementary A B C D E F -> onRay E D F.
Proof.
intros A B C D E F HBet HSuppA.
destruct (suppa_distincts A B C D E F HSuppA) as [HAB [HBC [HDE HEF]]].
apply (l11_21_a C B C); [apply out_trivial; auto|].
apply (suppa2__conga456 A B C); trivial.
split; auto.
exists C; split; trivial.
apply conga_refl; auto.
Qed.

Lemma out_suppa__bet : forall A B C D E F,
  onRay B A C -> supplementary A B C D E F -> betweenNonStrict D E F.
Proof.
intros A B C D E F HOut HSuppA.
destruct (segment_construction A B A B) as [B' [HBet HCong]].
apply (bet_conga__bet A B B'); trivial.
apply (suppa2__conga456 A B C); trivial.
assert_diffs; apply suppa_sym, bet_out__suppa; auto.
Qed.

Lemma per_suppa__per : forall A B C D E F,
  rightAngle A B C -> supplementary A B C D E F -> rightAngle D E F.
Proof.
intros A B C D E F HPer [HAB [A' [HBet HConga]]].
apply (l11_17 C B A'); [|apply conga_sym, HConga].
apply conga_distinct in HConga; spliter.
apply per_col with A; Perp; Col.
Qed.

Lemma per2__suppa : forall A B C D E F,
  A <> B -> B <> C -> D <> E -> E <> F ->
  rightAngle A B C -> rightAngle D E F -> supplementary A B C D E F.
Proof.
intros A B C D E F HAB HBC HDE HEF HPer1 HPer2.
destruct (ex_suppa A B C) as [D' [E' [F' HSuppA]]]; auto.
apply (conga2_suppa__suppa A B C D' E' F'); try apply conga_refl; auto.
destruct (suppa_distincts A B C D' E' F' HSuppA) as [_ [_ [HD'E' HE'F']]].
apply l11_16; auto.
apply (per_suppa__per A B C); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma suppa__per : forall A B C,
  supplementary A B C A B C -> rightAngle A B C.
Proof.
intros A B C [HAB [A' [HBet HConga]]].
apply l8_2, l11_18_2 with A'; trivial.
apply conga_left_comm, HConga.
Qed.

Lemma acute_suppa__obtuse : forall A B C D E F,
  acute A B C -> supplementary A B C D E F -> obtuse D E F.
Proof.
intros A B C D E F HAcute [HAB [A' [HBet HConga]]].
apply (conga_obtuse__obtuse C B A'); [|apply conga_sym, HConga].
apply conga_distinct in HConga; spliter.
apply obtuse_sym, (acute_bet__obtuse A); auto.
Qed.

Lemma obtuse_suppa__acute : forall A B C D E F,
  obtuse A B C -> supplementary A B C D E F -> acute D E F.
Proof.
intros A B C D E F HObt [HAB [A' [HBet HConga]]].
apply (acute_conga__acute C B A'); [|apply conga_sym, HConga].
apply conga_distinct in HConga; spliter.
apply acute_sym, (bet_obtuse__acute A); auto.
Qed.

(* Unused in GeoCoq. *)
Lemma lea_suppa2__lea : forall A B C D E F A' B' C' D' E' F',
  supplementary A B C A' B' C' -> supplementary D E F D' E' F' ->
  lessEqualAngles A B C D E F ->
  lessEqualAngles D' E' F' A' B' C'.
Proof.
intros A B C D E F A' B' C' D' E' F'
[HAB [A0 [HBet HConga]]] [HDE [D0 [HBet' HConga']]] HLeA.
apply (l11_30 F E D0 C B A0); [|apply conga_sym; assumption..].
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [_ [_ [HCB HA0B]]]].
destruct (conga_distinct _ _ _ _ _ _ HConga') as [_ [_ [_ [HFE HD0E]]]].
apply lea_comm, l11_36 with D A; Between.
Qed.

(* Unused in GeoCoq. *)
Lemma lta_suppa2__lta : forall A B C D E F A' B' C' D' E' F',
  supplementary A B C A' B' C' -> supplementary D E F D' E' F' ->
  lessThanAngles A B C D E F ->
  lessThanAngles D' E' F' A' B' C'.
Proof.
intros A B C D E F A' B' C' D' E' F'
[HAB [A0 [HBet HConga]]] [HDE [D0 [HBet' HConga']]] HLtA.
apply (conga_preserves_lta F E D0 C B A0); [apply conga_sym; assumption..|].
destruct (conga_distinct _ _ _ _ _ _ HConga) as [_ [_ [_ [HCB HA0B]]]].
destruct (conga_distinct _ _ _ _ _ _ HConga') as [_ [_ [_ [HFE HD0E]]]].
apply lta_comm, bet2_lta__lta with A D; Between.
Qed.

(* Unused in GeoCoq. *)
Lemma suppa_dec : forall A B C D E F,
  supplementary A B C D E F \/ ~ supplementary A B C D E F.
Proof.
intros A B C D E F.
destruct (eq_dec_points A B) as [|HAB]; [right; intros [HAB _]; auto|].
destruct (eq_dec_points B C) as [|HBC];
[right; intro HSuppA; apply suppa_distincts in HSuppA; spliter; auto|].
destruct (ex_suppa A B C) as [D' [E' [F' HSuppA]]]; auto.
destruct (conga_dec D' E' F' D E F) as [HConga|HNConga].
- left; apply (conga2_suppa__suppa A B C D' E' F'); try apply conga_refl; auto.
- right; intro; apply HNConga, (suppa2__conga456 A B C); assumption.
Qed.

Lemma acute_one_side_aux : forall P A O B,
  sameSide O A P B -> acute A O P -> perpendicular O A B O ->
  sameSide O B A P.
Proof.
intros P A O B HOS HAcute HPerp.
assert (HPer : rightAngle A O B) by (apply perp_per_1; auto).
assert (HNC : ~ collinear A O B) by (apply perp_not_col in HPerp; Col).
assert (HPO : P <> O) by (apply one_side_not_col123 in HOS; intro; subst; Col).
assert (HAO : A <> O) by (intro; subst; Col).
assert (HBO : B <> O) by (intro; subst; Col).
assert (HNCP : ~ collinear P O B).
  {
  intro HCol; apply (acute_not_per A O P); auto.
  apply per_col with B; Col.
  }
destruct (cop__one_or_two_sides O B A P) as [HTS|]; Col; [|Side];
[apply coplanar_perm_8, os__coplanar; Side|].
exfalso; apply (lea__nlta A O B A O P); [|apply acute_per__lta; auto].
apply inangle__lea, os_ts__inangle; auto.
Qed.

Lemma acute_one_side_aux0 : forall P A O B,
  collinear A O P -> acute A O P -> perpendicular O A B O -> sameSide O B A P.
Proof.
intros P A O B HCol HAcute HPerp.
assert (HLt : lessThanAngles A O P A O B)
  by (assert_diffs; apply (acute_per__lta A O P A O B HAcute); auto; Perp).
assert (HOut : onRay O A P).
  {
  assert_diffs.
  destruct HCol as [HBet|[HBet|HBet]].
  - exfalso;
    assert (HLeA : lessEqualAngles A O B A O P) by (apply l11_31_2; auto).
    apply lea__nlta in HLeA; contradiction.
  - repeat split; auto; right; Between.
  - repeat split; auto; left; Between.
  }
apply (out_one_side O B A P); [|exact HOut].
left; apply perp_not_col in HPerp; Col.
Qed.

Lemma acute_cop_perp__one_side : forall P A O B,
  acute A O P -> perpendicular O A B O -> Coplanar A B O P ->
  sameSide O B A P.
Proof.
intros P A O B HAcute HPerp HCop.
destruct (col_dec A O P) as [HCol|HNC].
- apply (acute_one_side_aux0 P A O B); assumption.
- assert (HNCAB : ~ collinear O A B) by (apply perp_not_col, HPerp).
  assert (HDisj : oppositeSides O A P B \/ sameSide O A P B)
    by (apply (cop__one_or_two_sides O A P B); Col; Cop).
  destruct HDisj as [HTS|HOS].
  + destruct (symmetric_point_construction B O) as [Bs HM].
    assert (HTSBs : oppositeSides O A Bs B).
      {
      repeat split; Col.
      intro HColBs; apply HNCAB; ColR.
      exists O; split; [Col|Between].
      }
    assert (HOSBs : sameSide O A P Bs)
      by (apply (l9_8_1 O A P Bs B); assumption).
    assert (HPerpBs : perpendicular O A Bs O).
      {
      apply perp_sym, perp_comm, (perp_col O B A O Bs); Perp.
      intro; treat_equalities; apply HNCAB; Col.
      Col.
      }
    assert (HOS : sameSide O Bs A P)
      by (apply (acute_one_side_aux P A O Bs); assumption).
    apply (col_one_side O Bs B A P); [Col| |assumption].
    intro; treat_equalities; apply HNCAB; Col.
  + apply (acute_one_side_aux P A O B); assumption.
Qed.

Lemma acute__not_obtuse : forall A B C,
  acute A B C -> ~ obtuse A B C.
Proof. intros A B C HA HO; apply (nlta A B C), acute_obtuse__lta; easy. Qed.

Lemma per2_cong2__conga2 : forall A B C a b c,
  A <> B -> A <> C -> rightAngle B A C -> rightAngle b a c ->
  congruent A B a b -> congruent A C a c ->
  congruentAngles A B C a b c /\ congruentAngles A C B a c b.
Proof.
intros A B C a b c HAB HAC HPer1 HPer2 HC1 HC2.
destruct (l11_49 B A C b a c) as [_ HCA]; Cong.
- apply l11_16; auto; intro; treat_equalities; auto.
- destruct HCA as [HCA1 HCA2]; [apply per_distinct with A; auto|split; CongA].
Qed.

End Angles.