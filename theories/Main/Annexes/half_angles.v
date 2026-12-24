Require Export GeoCoq.Main.Annexes.suma.

Section HalfAngle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition HalfA P A O B :=
  ~ betweenNonStrict A O B /\ insideAngle P A O B /\
  congruentAngles A O P B O P.

Lemma halfa_distincts : forall P A O B,
  HalfA P A O B -> O <> A /\ O <> B /\ O <> P.
Proof.
intros P A O B [_ [HIn _]].
assert_diffs; repeat split; auto.
Qed.

Lemma halfa__suma : forall P A O B,
  HalfA P A O B -> sumAngles A O P A O P A O B.
Proof.
intros P A O B [HNBet [HIn HCongA]].
assert_diffs; apply (conga3_suma__suma A O P B O P A O B); [SumA|CongA..].
Qed.

Lemma halfa_exists : forall A O B,
  ~ betweenNonStrict A O B -> exists P, HalfA P A O B.
Proof.
intros A O B HNBet.
assert (HAO : A <> O) by (intro; subst; apply HNBet; Between).
assert (HBO : B <> O) by (intro; subst; apply HNBet; Between).
destruct (angle_bisector A O B HAO HBO) as [P [HIn HCongA]].
exists P; split; [assumption|split; [assumption|apply conga_comm, HCongA]].
Qed.

Lemma halfa_sym : forall A O B P, HalfA P A O B -> HalfA P B O A.
Proof.
intros A O B P [HNBet [HIn HCongA]].
split; [intro; apply HNBet; Between|split; [apply l11_24, HIn|CongA]].
Qed.

Lemma halfa__nbet : forall A O B P, HalfA P A O B -> ~ betweenNonStrict A O P.
Proof.
intros A O B P [HNBet [HIn HCongA]] HBet.
apply (not_bet_and_out A O P); split; [assumption|].
apply in_angle_out with B; [|assumption].
assert_diffs; apply l6_2 with P; auto.
apply (bet_conga__bet A O P); assumption.
Qed.

Lemma out_preserves_halfa : forall P A O B P' A' B',
  onRay O A A' -> onRay O B B' -> onRay O P P' ->
  HalfA P A O B -> HalfA P' A' O B'.
Proof.
intros P A O B P' A' B' HA HB HP [HNBet [HIn HCongA]].
apply l6_6 in HA; apply l6_6 in HB; apply l6_6 in HP.
split; [|split].
- intro HBet; apply HNBet, bet_out_out_bet with A' B'; assumption.
- apply l11_25 with P A B; assumption.
- apply l11_10 with A P B P; assumption.
Qed.

Lemma halfa__nbet2 : forall A O B P,
  HalfA P A O B -> ~ betweenNonStrict A O P /\ ~ betweenNonStrict B O P.
Proof.
intros A O B P HHalf.
split; [apply (halfa__nbet A O B P)|apply (halfa__nbet B O A P), halfa_sym];
  assumption.
Qed.

Lemma halfa_chara1 : forall P A O B, HalfA P A O B ->
  exists A', exists M, congruent O A' O A /\ onRay O A' B /\
                       midpoint M A A' /\ onRay O M P.
Proof.
intros P A O B HHalf.
destruct (halfa_distincts P A O B HHalf) as [HOA [HOB HOP]].
destruct HHalf as [HNBet [HIn HCongA]].
destruct (l6_11_existence O O A B) as [A' [HOut HCong]]; [auto..|].
destruct (midpoint_existence A A') as [M HM].
exists A', M; split; [assumption|split; [assumption|split; [assumption|]]].
destruct (col_dec A O B) as [HCol|HNCol].
- assert (HOutAB : onRay O A B) by (apply not_bet_out; assumption).
  assert (HAA' : A = A') by (apply (l6_11_uniqueness O O A B); Cong).
  treat_equalities; apply in_angle_out with B; assumption.
- assert (HOA' : O <> A') by (destruct HOut as [HA'O _]; auto).
  assert (HOM : O <> M).
    {
    intro; subst M; apply HNBet.
    apply between_symmetry, l6_2 with A'; Between.
    }
  assert (HMA : M <> A).
    {
    intro; treat_equalities.
    apply HNCol; apply out_col in HOut; Col.
    }
  assert (HInM : insideAngle M A O B).
    {
    apply l11_25 with M A A'; [|apply out_trivial|apply l6_6|apply out_trivial];
      auto.
    repeat split; auto.
    exists M; split; [Between|right; apply out_trivial; auto].
    }
  apply col_inangle2__out with A B; [assumption..|].
  apply conga2_cop2__col_1 with A B; [assumption| |apply conga_comm, HCongA
                                     |Cop..].
  destruct (l11_51 O M A O M A') as [HCongA1 _]; Cong.
  apply l11_10 with M A M A'; [|apply out_trivial..|apply l6_6]; auto.
Qed.

Lemma halfa_chara2 : forall P A O B,
  (exists A', exists M, congruent O A' O A /\ onRay O A' B /\
                        midpoint M A A' /\ onRay O M P) ->
  HalfA P A O B.
Proof.
intros P A O B [A' [M [HCong [HOut [HM1 HM2]]]]].
assert (HA'O : A' <> O) by (destruct HOut as [HA'O _]; assumption).
assert (HMO : M <> O) by (destruct HM2 as [HMO _]; assumption).
assert (HOA : O <> A)
  by (intro; subst A; apply HA'O, (cong_reverse_identity O); Cong).
apply out_preserves_halfa with M A A'; [apply out_trivial; auto|assumption..|].
split; [|split].
- intro HBet; apply HMO.
  apply l7_17 with A A'; [assumption|split; Cong].
- repeat split; auto.
  exists M; split; [Between|right; apply out_trivial; auto].
- destruct (eq_dec_points A A') as [|HAA']; [subst; apply conga_refl; auto|].
  assert_diffs; destruct (l11_51 O A M O A' M); Cong.
Qed.

Lemma halfa_uniqueness : forall O A B P P',
  HalfA P A O B -> HalfA P' A O B -> onRay O P P'.
Proof.
intros O A B P P' HP HP'.
destruct (halfa_distincts P A O B HP) as [HOA [HOB _]].
apply halfa_chara1 in HP; apply halfa_chara1 in HP'.
destruct HP as [A1 [M1 [HCong1 [HOut1 [HM1 HOutM1]]]]].
destruct HP' as [A2 [M2 [HCong2 [HOut2 [HM2 HOutM2]]]]].
assert (HA1A2 : A1 = A2) by (apply (l6_11_uniqueness O O A B); auto).
subst A2.
assert (HM1M2 : M1 = M2) by (apply (l7_17 A A1); assumption).
subst M2.
apply l6_7 with M1; [apply l6_6|]; assumption.
Qed.

Lemma halfa_not_null : forall P A O B,
  ~ collinear A O B -> HalfA P A O B -> ~ collinear A O P.
Proof.
intros P A O B HNCol [_ [HIn HConga]] HCol.
assert (HCol' : collinear B O P) by (apply (col_conga_col A O P); assumption).
apply HNCol.
assert_diffs; ColR.
Qed.

Lemma null_halfa__null : forall P A O B,
  collinear A O B -> HalfA P A O B -> onRay O A P.
Proof.
intros P A O B HCol [HNBet [HIn _]].
apply (in_angle_out A O B P); [apply not_bet_out|]; assumption.
Qed.

Lemma halfa1123__out : forall A O B, HalfA A A O B -> onRay O A B.
Proof.
intros A O B [_ [_ HCongA]].
apply eq_conga_out with A O; CongA.
Qed.

Lemma halfa3123__out : forall A O B, HalfA B A O B -> onRay O A B.
Proof.
intros A O B HHalf.
apply l6_6, halfa1123__out, halfa_sym, HHalf.
Qed.

Lemma halfa__sams : forall P A O B,
  HalfA P A O B -> sumAnglesLessThanStraightAngle A O P A O P.
Proof.
intros P A O B [HNBet [HIn HCongA]].
assert_diffs; apply (conga2_sams__sams A O P P O B); [CongA..|SumA].
Qed.

Lemma halfa__acute : forall P A O B, HalfA P A O B -> acute A O P.
Proof.
intros P A O B HHalf.
apply nbet_sams_suma__acute with A O B;
  [destruct HHalf; assumption
  |apply halfa__sams with B; assumption
  |apply halfa__suma; assumption].
Qed.

Lemma halfa__lea : forall P A O B,
  HalfA P A O B -> lessEqualAngles A O P A O B.
Proof.
intros P A O B [_ [HIn _]].
apply inangle__lea, HIn.
Qed.

Lemma halfa2_lea__lea1 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' -> lessEqualAngles A' O' P' A O P ->
  lessEqualAngles A' O' B' A O B.
Proof.
intros P A O B P' A' O' B' HP HP' HLea.
apply sams_lea2_suma2__lea with A' O' P' A' O' P' A O P A O P;
  [assumption|assumption|apply halfa__sams with B; assumption
  |apply halfa__suma; assumption|apply halfa__suma; assumption].
Qed.

Lemma halfa__ts : forall P A O B,
  ~ collinear A O B -> HalfA P A O B -> oppositeSides O P A B.
Proof.
intros P A O B HNCol HHalf.
assert (HNCol1 : ~ collinear A O P)
  by (apply halfa_not_null with B; assumption).
assert (HNCol2 : ~ collinear B O P)
  by (apply halfa_not_null with A; [Col|apply halfa_sym, HHalf]).
destruct HHalf as [_ [HIn _]].
apply invert_two_sides, in_angle_two_sides; Col.
Qed.

Lemma conga_halfa__conga1 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' ->
  congruentAngles A O P A' O' P' ->
  congruentAngles A O B A' O' B'.
Proof.
intros P A O B P' A' O' B' HP HP' HCongA.
destruct (halfa_distincts P' A' O' B' HP') as [HO'A' [HO'B' HO'P']].
apply (suma2__conga A O P A O P); [apply halfa__suma, HP|].
apply (conga3_suma__suma A' O' P' A' O' P' A' O' B'); [|CongA..].
apply halfa__suma, HP'.
Qed.

Lemma conga_halfa__conga2 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' -> congruentAngles A O B A' O' B' ->
  congruentAngles A O P A' O' P'.
Proof.
intros P A O B P' A' O' B' HP HP' HCongA.
destruct (halfa_distincts P' A' O' B' HP') as [HO'A' [HO'B' HO'P']].
apply sams2_suma2__conga with A O B;
  [apply halfa__sams with B; assumption|apply halfa__suma; assumption
  |apply halfa__sams with B'; assumption|].
apply (conga3_suma__suma A' O' P' A' O' P' A' O' B'); [|CongA..].
apply halfa__suma, HP'.
Qed.

Lemma halfa2_lta__lta1 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' -> lessThanAngles A' O' P' A O P ->
  lessThanAngles A' O' B' A O B.
Proof.
intros P A O B P' A' O' B' HP HP' [HLea HNCongA].
split; [apply halfa2_lea__lea1 with P P'; assumption|].
intro HCongA; apply HNCongA, conga_halfa__conga2 with B' B; assumption.
Qed.

Lemma halfa2_lea__lea2 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' -> lessEqualAngles A' O' B' A O B ->
  lessEqualAngles A' O' P' A O P.
Proof.
intros P A O B P' A' O' B' HP HP' HLea.
destruct (halfa_distincts P A O B HP) as [HOA [HOB HOP]].
destruct (halfa_distincts P' A' O' B' HP') as [HO'A' [HO'B' HO'P']].
destruct (lea_total A O P A' O' P') as [HLea'|HLea']; [auto..| |assumption].
apply conga__lea, conga_halfa__conga2 with B' B; [assumption..|].
apply lea_asym; [assumption|].
apply halfa2_lea__lea1 with P' P; assumption.
Qed.

Lemma halfa2_lta__lta2 : forall P A O B P' A' O' B',
  HalfA P A O B -> HalfA P' A' O' B' -> lessThanAngles A' O' B' A O B ->
  lessThanAngles A' O' P' A O P.
Proof.
intros P A O B P' A' O' B' HP HP' [HLea HNCongA].
split; [apply halfa2_lea__lea2 with B B'; assumption|].
intro HCongA; apply HNCongA, conga_halfa__conga1 with P' P; assumption.
Qed.

Lemma col_halfa__out : forall P A O B,
  collinear A O B -> HalfA P A O B -> onRay O A B.
Proof.
intros P A O B HCol [HNBet _].
apply not_bet_out; assumption.
Qed.

Lemma halfa__coplanar : forall A B C D, HalfA A B C D -> Coplanar A B C D.
Proof.
intros A B C D [_ [HIn _]].
apply inangle__coplanar, HIn.
Qed.

Lemma cop_halfa_perp__os : forall P A O B T,
  HalfA P A O B -> perpendicular O P T O -> Coplanar A O P T ->
  sameSide O T P A.
Proof.
intros P A O B T HP HPerp HCop.
apply acute_cop_perp__one_side; [|assumption|Cop].
apply acute_sym, halfa__acute with B, HP.
Qed.

Lemma cop_halfa_perp__os2 : forall P A O B T,
  HalfA P A O B -> perpendicular O P T O -> Coplanar A O P T ->
  sameSide O T P A /\ sameSide O T P B.
Proof.
intros P A O B T HP HPerp HCop.
split; [apply cop_halfa_perp__os with B; assumption|].
apply cop_halfa_perp__os with A; [apply halfa_sym, HP|assumption|].
destruct (col_dec A O P) as [HCol|HNCol].
- assert (HCol' : collinear B O P); [|Cop].
  destruct HP as [_ [_ HCongA]].
  apply (col_conga_col A O P); assumption.
- apply halfa__coplanar in HP.
  apply coplanar_perm_12, coplanar_trans_1 with A; Cop.
Qed.

Lemma inangle_halfa2__inangle : forall O A B C A' C',
  ~ collinear A O B -> insideAngle C A O B ->
  HalfA A' A O B -> HalfA C' C O B ->
  insideAngle C' A' O B.
Proof.
intros O A B C A' C' HNCol HC HA' HC'.
apply halfa_sym in HA'; apply halfa_sym in HC'.
destruct (col_dec B O C) as [HCol|HNCol'].
- apply out341__inangle;
    [destruct (halfa_distincts A' B O A HA') as [_ [_ HOA']]; auto|].
  apply null_halfa__null with C; assumption.
- apply l11_24, lea_in_angle.
  + apply halfa2_lea__lea2 with A C; [assumption..|].
    apply inangle__lea, l11_24, HC.
  + apply one_side_transitivity with A;
      [|apply one_side_transitivity with C; apply one_side_symmetry];
      apply in_angle_one_side; Col.
    * apply halfa_not_null in HA'; Col.
    * destruct HA' as [_ [HIn _]]; assumption.
    * apply l11_24, HC.
    * apply halfa_not_null in HC'; Col.
    * destruct HC' as [_ [HIn _]]; Col.
Qed.

Definition gHalfA A' O' B' A O B :=
  exists P, HalfA P A O B /\ congruentAngles A' O' B' A O P.

Lemma ghalfa_distincts : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  O' <> A' /\ O' <> B' /\ O <> A /\ O <> B.
Proof.
intros A' O' B' A O B [P [HP HCongA]].
destruct (halfa_distincts P A O B HP) as [HOA [HOB HOP]].
assert_diffs; repeat split; auto.
Qed.

Lemma halfa__ghalfa : forall P A O B, HalfA P A O B -> gHalfA A O P A O B.
Proof.
intros P A O B HP.
destruct (halfa_distincts P A O B HP) as [HOA [_ HOP]].
exists P; split; [assumption|apply conga_refl; auto].
Qed.

Lemma ghalfa_left_comm : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  gHalfA B' O' A' A O B.
Proof.
intros A' O' B' A O B [P [HP HCongA]].
exists P; split; CongA.
Qed.

Lemma ghalfa_right_comm : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  gHalfA A' O' B' B O A.
Proof.
intros A' O' B' A O B [P [[HNBet [HP1 HP2]] HP3]].
exists P; split; [split; [Between|split; [apply l11_24, HP1|CongA]]|].
apply conga_trans with A O P; assumption.
Qed.

Lemma ghalfa_comm : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  gHalfA B' O' A' B O A.
Proof.
intros A' O' B' A O B HHalf.
apply ghalfa_left_comm, ghalfa_right_comm, HHalf.
Qed.

Lemma ghalfa_exists : forall A O B,
  ~ betweenNonStrict A O B -> exists A' O' B', gHalfA A' O' B' A O B.
Proof.
intros A O B HNBet.
destruct (halfa_exists A O B HNBet) as [P HP].
exists A, O, P; apply halfa__ghalfa, HP.
Qed.

Lemma ghalfa__suma : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  sumAngles A' O' B' A' O' B' A O B.
Proof.
intros A' O' B' A O B [P [HHalf HCongA]].
destruct (halfa_distincts P A O B HHalf) as [HOA [HOB HOP]].
apply (conga3_suma__suma A O P A O P A O B); [|CongA..].
apply halfa__suma, HHalf.
Qed.

Lemma ghalfa__acute : forall A' O' B' A O B, gHalfA A' O' B' A O B ->
  acute A' O' B'.
Proof.
intros A' O' B' A O B [P [HHalf HCongA]].
apply (acute_conga__acute A O P); [|CongA].
apply halfa__acute with B, HHalf.
Qed.

Lemma ghalfa_chara : forall A' O' B' A O B,
  gHalfA A' O' B' A O B <->
  (acute A' O' B' /\ sumAngles A' O' B' A' O' B' A O B).
Proof.
intros A' O' B' A O B; split.
- intro HHalf; split; [apply ghalfa__acute with A O B|apply ghalfa__suma];
    assumption.
- intros [HAcute HSuma].
  destruct (halfa_exists A O B) as [P HP];
    [apply (acute_suma__nbet A' O' B'); assumption|].
  exists P; split; [assumption|].
  apply sams2_suma2__conga with A O B; [SumA..| |].
  + apply halfa__sams with B, HP.
  + apply halfa__suma, HP.
Qed.

Lemma ghalfa__out : forall A O B, gHalfA A O B A O B -> onRay O A B.
Proof.
intros A O B HHalf.
rewrite ghalfa_chara in HHalf; destruct HHalf as [HAcute HSuma].
apply (sams_suma__out546 A O B); SumA.
Qed.

Lemma ghalfa_preserves_lta : forall A B C X Y Z A' B' C' X' Y' Z',
  gHalfA A' B' C' A B C -> gHalfA X' Y' Z' X Y Z ->
  lessThanAngles A B C X Y Z -> lessThanAngles A' B' C' X' Y' Z'.
Proof.
intros A B C X Y Z A' B' C' X' Y' Z' [P1 [HP1 HCongA1]] [P2 [HP2 HCongA2]]
  HLta.
apply (conga_preserves_lta A B P1 X Y P2); [CongA..|].
apply halfa2_lta__lta2 with Z C; assumption.
Qed.

(** Given two angles a and b, a/2 = b/2 -> a = b *)

Lemma ghalfa_preserves_conga_1 : forall A B C A' B' C' X Y Z X' Y' Z',
  gHalfA X Y Z A B C -> gHalfA X' Y' Z' A' B' C' ->
  congruentAngles X Y Z X' Y' Z' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' X Y Z X' Y' Z' [P [HP HCongA1]] [P' [HP' HCongA2]]
  HCongA.
apply conga_halfa__conga1 with P P'; [assumption..|].
apply conga_trans with X Y Z; [CongA|].
apply conga_trans with X' Y' Z'; assumption.
Qed.

(** Given two angles a and b, a = b -> a/2 = b/2 *)

Lemma ghalfa_preserves_conga_2 : forall A B C A' B' C' X Y Z X' Y' Z',
  gHalfA X Y Z A B C -> gHalfA X' Y' Z' A' B' C' ->
  congruentAngles A B C A' B' C' ->
  congruentAngles X Y Z X' Y' Z'.
Proof.
intros A B C A' B' C' X Y Z X' Y' Z' [P [HP HCongA1]] [P' [HP' HCongA2]]
  HCongA.
apply conga_trans with A B P; [assumption|].
apply conga_trans with A' B' P'; [|apply conga_sym; assumption].
apply conga_halfa__conga2 with C C'; assumption.
Qed.

(** Unicity of the double angle *)

Lemma ghalfa2__conga_1 : forall A B C A' B' C' A'' B'' C'',
  gHalfA A B C A' B' C' -> gHalfA A B C A'' B'' C'' ->
  congruentAngles A' B' C' A'' B'' C''.
Proof.
intros A B C A' B' C' A'' B'' C''; rewrite 2 ghalfa_chara.
intros [HAcute' HSuma'] [HAcute'' HSuma''].
apply (suma2__conga A B C A B C); assumption.
Qed.

(** Unicity of the half angle *)

Lemma ghalfa2__conga_2 : forall A B C A' B' C' A'' B'' C'',
  gHalfA A' B' C' A B C -> gHalfA A'' B'' C'' A B C ->
  congruentAngles A' B' C' A'' B'' C''.
Proof.
intros A B C A' B' C' A'' B'' C'' [P' [HP' HCongA']] [P'' [HP'' HCongA'']].
destruct (halfa_distincts P' A B C HP') as [HBA _].
apply conga_trans with A B P'; [assumption|].
apply conga_trans with A B P''; [|CongA].
apply out2__conga; [apply out_trivial; auto|].
apply halfa_uniqueness with A C; assumption.
Qed.

(** CongA preserves gHalfA *)

Lemma conga2_ghalfa__ghalfa : forall A B C A' B' C' D E F D' E' F',
  congruentAngles A B C D E F -> congruentAngles A' B' C' D' E' F' ->
  gHalfA A B C A' B' C' ->
  gHalfA D E F D' E' F'.
Proof.
intros A B C A' B' C' D E F D' E' F' HCongA HCongA1.
rewrite 2 ghalfa_chara; intros [HAcute HSuma].
split; [apply (acute_conga__acute A B C)
       |apply (conga3_suma__suma A B C A B C A' B' C')]; assumption.
Qed.

(** Out preserves gHalfA *)

Lemma ghalfa_out4__ghalfa : forall A B C D E F A' C' D' F',
  onRay B A' A -> onRay B C' C -> onRay E D' D -> onRay E F' F ->
  gHalfA A B C D E F ->
  gHalfA A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HA HC HE HF HHalf.
apply conga2_ghalfa__ghalfa with A B C D E F; [apply out2__conga..|];
  assumption.
Qed.

(** Given two angles a and b such that a/2 + b/2 is acute,
    a/2 + b/2 = (a+b)/2 *)

Lemma suma_preserves_ghalfa :
  forall A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z',
  acute X Y Z ->
  sumAngles A B C D E F X Y Z -> sumAngles A' B' C' D' E' F' X' Y' Z' ->
  gHalfA A B C A' B' C' -> gHalfA D E F D' E' F' ->
  gHalfA X Y Z X' Y' Z'.
Proof.
intros A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z' HAcute HSuma HSuma'.
rewrite 3 ghalfa_chara; intros [HAcute1 HSuma1] [HAcute2 HSuma2].
split; [apply HAcute|].
destruct (ex_suma A' B' C' D E F) as [G [H [I HSuma3]]];
  [assert_diffs; auto..|].
assert (HSuma4 : sumAngles A B C X Y Z G H I)
  by (apply suma_assoc_1 with A B C D E F A' B' C'; SumA).
apply suma_assoc_1 with A B C D E F G H I; [SumA..|].
apply suma_assoc_2 with A' B' C' D E F D' E' F'; [|SumA..].
apply sams_assoc_2 with A B C A B C X Y Z; SumA.
Qed.

(** Given two angles a and b, a/2 - b/2 = (a-b)/2 *)

Lemma acute_ghalfa2_sams_suma2__ghalfa456 :
  forall A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z',
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' -> acute D E F ->
  sumAngles A B C D E F X Y Z -> sumAngles A' B' C' D' E' F' X' Y' Z' ->
  gHalfA A B C A' B' C' -> gHalfA X Y Z X' Y' Z' ->
  gHalfA D E F D' E' F'.
Proof.
intros A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z' HSams HAcute HSuma HSuma'.
rewrite 3 ghalfa_chara; intros [HAcute1 HSuma1] [HAcute2 HSuma2].
split; [apply HAcute|].
destruct (ex_suma D E F D E F) as [D'' [E'' [F'' HSuma3]]];
  [assert_diffs; auto..|].
apply (conga3_suma__suma D E F D E F D'' E'' F'');
  [assumption|assert_diffs; apply conga_refl; auto..|].
destruct (ex_suma A' B' C' D E F) as [G [H [I HSuma4]]];
  [assert_diffs; auto..|].
assert (HSuma5 : sumAngles A B C X Y Z G H I)
  by (apply suma_assoc_1 with A B C D E F A' B' C'; SumA).
assert (HSams' : sumAnglesLessThanStraightAngle A' B' C' D E F)
  by (apply sams_assoc_2 with A B C A B C X Y Z; SumA).
apply sams2_suma2__conga456 with A' B' C' X' Y' Z'; try assumption;
  clear dependent D'; clear dependent E'.
- apply sams_assoc_1 with D E F D E F G H I;
    [..|apply sams_assoc_2 with X Y Z A B C X Y Z]; SumA.
- apply suma_assoc_1 with D E F D E F G H I;
    [..|apply suma_assoc_2 with X Y Z A B C X Y Z]; SumA.
Qed.

Lemma acute_ghalfa2_sams_suma2__ghalfa123 :
  forall A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z',
  sumAnglesLessThanStraightAngle A' B' C' D' E' F' -> acute A B C ->
  sumAngles A B C D E F X Y Z -> sumAngles A' B' C' D' E' F' X' Y' Z' ->
  gHalfA D E F D' E' F' -> gHalfA X Y Z X' Y' Z' ->
  gHalfA A B C A' B' C'.
Proof.
intros A B C D E F X Y Z A' B' C' D' E' F' X' Y' Z' HSams HAcute HSuma HSuma'
  HHalf1 HHalf2.
apply acute_ghalfa2_sams_suma2__ghalfa456
  with D E F X Y Z D' E' F' X' Y' Z'; SumA.
Qed.

End HalfAngle.