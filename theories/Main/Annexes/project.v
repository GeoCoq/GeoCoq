(* Gabriel Braun March 2013 *)

Require Export GeoCoq.Main.Annexes.vectors.

Section Projections.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma project_id : forall A B X Y P P',
  Proj P P' A B X Y -> collinear A B P -> P = P'.
Proof.
intros A B X Y P P' [HAB [HXY [HNPar [HCol' [HPar|HEq]]]]] HCol; [|assumption].
exfalso; apply HNPar.
destruct (eq_dec_points P' A) as [|HP'A]; [subst P'|].
- apply par_col_par_2 with P; Col; Par.
- apply par_col_par_2 with P'; Col.
  apply par_left_comm, par_col_par_2 with P; Col; [ColR|Par].
Qed.

(* Unused in GeoCoq. *)
Lemma project_not_id : forall A B X Y P P',
  Proj P P' A B X Y -> ~ collinear A B P -> P <> P'.
Proof.
intros A B X Y P P' [_ [_ [_ [HCol _]]]] HNCol HEq; subst; contradiction.
Qed.

(* Unused in GeoCoq. *)
Lemma project_col : forall A B X Y P, Proj P P A B X Y -> collinear A B P.
Proof.
intros A B X Y P [_ [_ [_ [HCol _]]]]; exact HCol.
Qed.

(* Unused in GeoCoq. *)
Lemma project_not_col : forall A B X Y P P',
  Proj P P' A B X Y -> P <> P' -> ~ collinear A B P.
Proof.
intros A B X Y P P' HProj HPP' HCol.
apply HPP', (project_id A B X Y); assumption.
Qed.

Lemma project_par : forall A B X Y P Q P' Q',
  Proj P P' A B X Y -> Proj Q Q' A B X Y -> parallel P Q X Y -> P' = Q'.
Proof.
intros A B X Y P Q P' Q' HP HQ HPar.
assert (Hdup := HP); destruct Hdup as [HAB [_ [HNPar [HColP HPP']]]].
assert (Hdup := HQ); destruct Hdup as [_ [_ [_ [HColQ HQQ']]]].
destruct (par_distincts P Q X Y HPar) as [_ [HPQ _]].
assert (HCol1 : collinear P Q P')
  by (destruct HPP' as [HPar'|]; [apply par2__col with X Y|subst]; Col).
assert (HCol2 : collinear P Q Q').
  {
  destruct HQQ' as [HPar'|]; [|subst; Col].
  apply col_permutation_4, par2__col with X Y; Par.
  }
destruct (col_dec A B P) as [HCol|HNCol]; [|apply (l6_21 A B P Q); Col].
assert (HNCol : ~ collinear A B Q).
  {
  intro HCol'; apply HNPar.
  destruct (eq_dec_points A P) as [|HAP]; [subst P|].
  - apply par_col_par_2 with Q; Col.
  - apply par_col_par_2 with P; Col.
    apply par_left_comm, par_col_par_2 with Q; Col; ColR.
  }
symmetry; apply (l6_21 A B Q P); Col.
Qed.

Lemma ker_col : forall P Q P' A B X Y,
  Proj P P' A B X Y -> Proj Q P' A B X Y -> collinear P Q P'.
Proof.
intros P Q P' A B X Y [_ [_ [_ [_ [HPar1|]]]]] [_ [_ [_ [_ [HPar2|]]]]];
subst; Col.
apply col_permutation_1, par2__col with X Y; Par.
Qed.

Lemma ker_par : forall P Q P' A B X Y,
  P <> Q -> Proj P P' A B X Y -> Proj Q P' A B X Y -> parallel P Q X Y.
Proof.
intros P Q P' A B X Y HPQ HP HQ.
assert (HCol := ker_col P Q P' A B X Y HP HQ).
destruct HP as [_ [_ [_ [_ [HPar1|]]]]];
destruct HQ as [_ [_ [_ [_ [HPar2|]]]]];
subst; [apply par_col_par_2 with P'; Col|assumption|Par|contradiction].
Qed.

Lemma project_uniqueness : forall P P' Q' A B X Y,
  Proj P P' A B X Y -> Proj P Q' A B X Y -> P' = Q'.
Proof.
intros P P' Q' A B X Y HP HQ.
destruct (col_dec A B P) as [HCol|HNCol].
- apply (project_id A B X Y) in HP; [|assumption].
  apply (project_id A B X Y) in HQ; [|assumption].
  congruence.
- assert (Hdup := HP); destruct Hdup as [_ [_ [_ [HColP [HPar1|]]]]];
  [|exfalso; subst; contradiction].
  assert (Hdup := HQ); destruct Hdup as [_ [_ [_ [HColQ [HPar2|]]]]];
  [|exfalso; subst; contradiction].
  apply (l6_21 A B P P'); Col; [intro; subst; contradiction|].
  apply par2__col with X Y; Par.
Qed.

Lemma project_existence : forall P A B X Y,
  X <> Y -> A <> B -> ~ parallel X Y A B -> exists! P', Proj P P' A B X Y.
Proof.
intros P A B X Y HXY HAB HNPar.
destruct (parallel_existence X Y P HXY) as [C [D [HCD [HPar HCol]]]].
destruct (not_par_inter_exists C D A B) as [P' [HCol1 HCol2]].
  {
  intro HPar'; apply HNPar, par_trans with C D; assumption.
  }
assert (HProj : Proj P P' A B X Y).
  {
  repeat split; [assumption|assumption|intro; apply HNPar; Par|Col|].
  destruct (eq_dec_points P P') as [|HPP']; [right; assumption|left].
  apply par_symmetry, par_col2_par with C D; Col.
  }
exists P'; split; [assumption|].
intros Q' HQ'; apply project_uniqueness with P A B X Y; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma project_col_eq : forall P Q P' Q' A B X Y,
  P <> P' -> collinear P Q P' -> Proj P P' A B X Y -> Proj Q Q' A B X Y ->
  P' = Q'.
Proof.
intros P Q P' Q' A B X Y HPP' HCol HP HQ.
destruct (eq_dec_points P Q) as [|HPQ];
[subst Q; apply project_uniqueness with P A B X Y; assumption|].
apply project_par with A B X Y P Q; [assumption..|].
destruct HP as [_ [_ [_ [_ [HPar|]]]]]; [|contradiction].
apply par_col_par_2 with P'; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma par_col_project : forall P P' A B X Y,
  A <> B -> ~ parallel A B X Y -> parallel P P' X Y -> collinear A B P' ->
  Proj P P' A B X Y.
Proof.
intros P P' A B X Y HAB HNPar HPar HCol.
destruct (par_distincts P P' X Y HPar) as [_ [_ HXY]].
repeat split; [..|left]; assumption.
Qed.

Lemma project_preserves_bet : forall A B X Y P Q R P' Q' R',
  betweenNonStrict P Q R ->
  Proj P P' A B X Y -> Proj Q Q' A B X Y -> Proj R R' A B X Y ->
  betweenNonStrict P' Q' R'.
Proof.
intros A B X Y P Q R P' Q' R' HBet HP HQ HR.
assert (Hdup := HP); destruct Hdup as [HAB [HXY [HNPar [HColP HP']]]].
assert (Hdup := HQ); destruct Hdup as [_ [_ [_ [HColQ HQ']]]].
assert (Hdup := HR); destruct Hdup as [_ [_ [_ [HColR HR']]]].
assert (HCol : collinear P' Q' R') by (apply (col3 A B); Col).
destruct (eq_dec_points P' Q') as [|HPQ]; [subst; Between|].
destruct (eq_dec_points R' Q') as [|HRQ]; [subst; Between|].
destruct (parallel_existence1 X Y Q' HXY) as [Q'' HQ''].
assert (HQ'Q'' : Q' <> Q'') by (apply par_distincts in HQ''; spliter; auto).
assert (HL : forall S S', Proj S S' A B X Y -> collinear Q' Q'' S -> S' = Q').
  {
  intros S S' HS HColS.
  destruct (eq_dec_points S Q') as [|HSQ'];
  [subst; symmetry; apply project_id with A B X Y; assumption|].
  apply project_par with A B X Y S Q'; [assumption|repeat split; Col|].
  apply par_left_comm, par_col_par_2 with Q''; Col; Par.
  }
assert (HColQ' : collinear Q' Q'' Q).
  {
  destruct HQ' as [HPar|]; [|subst; Col].
  apply par2__col with X Y; Par.
  }
assert (HNColP : ~ collinear Q' Q'' P) by (intro; apply HPQ, HL with P; auto).
assert (HNColR : ~ collinear Q' Q'' R) by (intro; apply HRQ, HL with R; auto).
assert (HOS : forall S S', Proj S S' A B X Y -> ~ collinear Q' Q'' S ->
                sameSide Q' Q'' S S').
  {
  intros S S' [_ [_ [_ [_ [HPar|]]]]] HNColS;
  [|subst; apply one_side_reflexivity; Col].
  apply l12_6, par_not_col_strict with S; Col.
  apply par_trans with X Y; Par.
  }
apply col_two_sides_bet with Q''; Col.
apply l9_8_2 with P; [|apply HOS; auto].
apply l9_2, l9_8_2 with R; [|apply HOS; auto].
apply l9_2; repeat split; Col; exists Q; split; Col.
Qed.

Lemma triangle_par : forall A B C A' B' C',
  ~ collinear A B C -> parallel A B A' B' -> parallel B C B' C' ->
  parallel A C A' C' ->
  congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNC HPAB HPBC HPAC.
destruct (par_distincts A B A' B' HPAB) as [_ [HAB HA'B']].
destruct (par_distincts B C B' C' HPBC) as [_ [HBC HB'C']].
destruct (par_distincts A C A' C' HPAC) as [_ [HAC HA'C']].
destruct (midpoint_existence B B') as [M HM].
destruct (symmetric_point_construction A' M) as [A'' HA''].
destruct (symmetric_point_construction C' M) as [C'' HC''].
assert (HCong1 : congruent A' B' A'' B) by (apply l7_13 with M; Midpoint).
assert (HCong2 : congruent C' B' C'' B) by (apply l7_13 with M; Midpoint).
assert (HA''B : A'' <> B)
  by (intro; subst A''; apply HA'B'; apply cong_identity with B; Cong).
assert (HC''B : C'' <> B)
  by (intro; subst C''; apply HB'C'; apply cong_identity with B; Cong).
assert (HCongA : congruentAngles A' B' C' A'' B C'').
  {
  apply cong3_conga; [assumption|intro; subst; tauto|].
  repeat split; Cong; apply l7_13 with M; Midpoint.
  }
assert (HColA : collinear B A A'').
  {
  apply par_id, par_comm, par_trans with A' B'; [Par|].
  apply l12_17 with M; Midpoint.
  }
assert (HColC : collinear B C C'').
  {
  apply par_id, par_trans with B' C'; [Par|].
  apply l12_17 with M; Midpoint.
  }
assert (HPar : parallel A C A'' C'')
  by (apply par_trans with A' C'; [|apply l12_17 with M]; Midpoint).
assert (HNPar : ~ parallel B C A C)
  by (intro HF; apply par_comm, par_id in HF; Col).
assert (HPrA : Proj A C B C A C)
  by (repeat split; Col; left; apply par_reflexivity; auto).
assert (HPrB : Proj B B B C A C) by (repeat split; Col).
assert (HPrA'' : Proj A'' C'' B C A C) by (repeat split; Col; left; Par).
apply conga_trans with A'' B C''; [|apply conga_sym; auto].
destruct (or_bet_out A B A'') as [HBet|[HOut|HNCol]]; [| |exfalso; Col].
- apply l11_14; auto; apply (project_preserves_bet B C A C A B A''); auto.
- apply out2__conga; [apply l6_6; auto|].
  destruct HOut as [_ [_ [HBet|HBet]]]; repeat split; auto;
  [right|left]; apply (project_preserves_bet B C A C B A A'' B C C'')
                || apply (project_preserves_bet B C A C B A'' A B C'' C); auto.
Qed.

(* Unused in GeoCoq. *)
Lemma par3_conga3 : forall A B C A' B' C',
  ~ collinear A B C -> parallel A B A' B' -> parallel B C B' C' ->
  parallel A C A' C' ->
  similarTriangles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNCol HPar1 HPar2 HPar3.
split; [apply triangle_par; assumption|].
split; [apply triangle_par; [Col|assumption|Par|Par]|].
apply triangle_par; [Col|Par|assumption|Par].
Qed.

Lemma project_par_dir : forall P P' A B X Y,
  P <> P' -> Proj P P' A B X Y -> parallel P P' X Y.
Proof.
intros P P' A B X Y HPP' [_ [_ [_ [_ [HPar|]]]]]; [assumption|contradiction].
Qed.

Lemma project_idem : forall P P' A B X Y,
  Proj P P' A B X Y -> Proj P' P' A B X Y.
Proof.
intros P P' A B X Y [HAB [HXY [HNPar [HCol _]]]].
repeat split; [..|right; reflexivity]; assumption.
Qed.

(** Translating along the direction of the projection does not change the
    projection. *)

Lemma eqv_eq_project : forall P Q R S P' Q' A B X Y,
  EqV P Q R S -> Proj P P' A B X Y -> Proj Q Q' A B X Y ->
  Proj R P' A B X Y ->
  Proj S Q' A B X Y.
Proof.
intros P Q R S P' Q' A B X Y HEqV HP HQ HR.
assert (Hdup := HQ); destruct Hdup as [HAB [HXY [HNPar _]]].
destruct (project_existence S A B X Y) as [S' [HS _]];
[assumption..|intro; apply HNPar; Par|].
apply eqv_permut in HEqV.
destruct (eq_dec_points P R) as [|HPR].
- subst R; apply null_vector in HEqV; subst S.
  assumption.
- assert (HQS : Q <> S)
    by (intro; subst S; apply HPR, (null_vector Q), eqv_sym, HEqV).
  assert (HQ'S' : Q' = S'); [|subst; assumption].
  apply project_par with A B X Y Q S; [assumption..|].
  apply par_trans with P R; [apply par_symmetry, eqv_par; assumption|].
  apply ker_par with P' A B; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma eqv_project_eq_eq : forall P Q R S P' Q' S' A B X Y,
  EqV P Q R S -> Proj P P' A B X Y -> Proj Q Q' A B X Y ->
  Proj R P' A B X Y -> Proj S S' A B X Y ->
  Q' = S'.
Proof.
intros P Q R S P' Q' S' A B X Y HEqV HP HQ HR HS.
apply project_uniqueness with S A B X Y; [|assumption].
apply eqv_eq_project with P Q R P'; assumption.
Qed.

Lemma project_par_eqv : forall P P' Q Q' A B X Y,
  Proj P P' A B X Y -> Proj Q Q' A B X Y -> parallel P Q A B ->
  EqV P Q P' Q'.
Proof.
intros P P' Q Q' A B X Y HP HQ HPar.
destruct (par_distincts P Q A B HPar) as [_ [HPQ HAB]].
assert (Hdup := HP); destruct Hdup as [_ [HXY [HNPar [HColP' _]]]].
destruct (vector_construction P Q P') as [T HEqV].
assert (HP'T : P' <> T)
  by (intro; subst T; apply HPQ, (null_vector P'), eqv_sym, HEqV).
assert (HQT : Proj Q T A B X Y).
  {
  repeat split; [assumption..| |].
  - assert (HPar' : parallel A B P' T)
      by (apply par_trans with P Q; [Par|apply eqv_par; assumption]).
    destruct HPar' as [HPars|[_ [_ [HCol1 HCol2]]]];
    [exfalso; apply HPars; exists P'; split; Col|].
    destruct (eq_dec_points A P') as [|HAP']; [subst P'|]; ColR.
  - apply eqv_permut in HEqV.
    destruct (eq_dec_points P P') as [|HPP'];
    [subst P'; right; apply (null_vector P), HEqV|left].
    apply par_trans with P P'; [apply par_symmetry, eqv_par; assumption|].
    apply project_par_dir with A B; assumption.
  }
assert (HTQ' : T = Q') by (apply project_uniqueness with Q A B X Y; assumption).
subst; assumption.
Qed.

Lemma eqv_cong : forall A B C D, EqV A B C D -> congruent A B C D.
Proof.
intros A B C D HEqV.
apply eqv_mid_char in HEqV; [destruct HEqV as [M [HM1 HM2]]|..].
assert (HCong : congruent A B D C) by (apply l7_13 with M; Midpoint); Cong.
Qed.

Lemma project_preserves_eqv : forall P Q R S P' Q' R' S' A B X Y,
  EqV P Q R S ->
  Proj P P' A B X Y -> Proj Q Q' A B X Y ->
  Proj R R' A B X Y -> Proj S S' A B X Y ->
  EqV P' Q' R' S'.
Proof.
intros P Q R S P' Q' R' S' A B X Y HEqV HP HQ HR HS.
assert (Hdup := HP); destruct Hdup as [HAB [HXY [HNPar [HColP _]]]].
assert (Hdup := HR); destruct Hdup as [_ [_ [_ [HColR _]]]].
destruct (vector_construction P Q P') as [T HT1].
destruct (vector_construction R S R') as [U HU1].
assert (HT2 : Proj T Q' A B X Y)
  by (apply eqv_eq_project with P Q P' P'; [assumption..|];
      apply project_idem with P; assumption).
assert (HU2 : Proj U S' A B X Y)
  by (apply eqv_eq_project with R S R' R'; [assumption..|];
      apply project_idem with R; assumption).
assert (HEqV' : EqV P' R' T U).
  {
  apply eqv_permut, eqv_trans with P Q; [apply eqv_sym; assumption|].
  apply eqv_trans with R S; assumption.
  }
apply eqv_permut.
destruct (eq_dec_points P' R') as [|HP'R'].
- subst R'; apply null_vector in HEqV'; subst U.
  assert (HQ'S' : Q' = S')
    by (apply project_uniqueness with T A B X Y; assumption).
  subst; apply eqv_trivial.
- apply eqv_trans with T U; [assumption|].
  apply project_par_eqv with A B X Y; [assumption..|].
  apply par_col2_par with P' R'; [auto|apply par_symmetry, eqv_par|ColR..];
  assumption.
Qed.

Lemma projp_to_project : forall P P' A B X Y,
  perpendicular A B X Y -> Projp P P' A B -> Proj P P' A B X Y.
Proof.
intros P P' A B X Y HPerp [HAB [[HCol HPerp']|[HCol HEq]]].
- repeat split; [assumption|assert_diffs; auto|apply perp_not_par, HPerp
                |assumption|left].
  apply l12_9_2D with A B; Perp.
- subst; repeat split; [assumption|assert_diffs; auto|apply perp_not_par, HPerp
                       |assumption|right; reflexivity].
Qed.

Lemma projp_is_project_perp : forall P P' A B,
  Projp P P' A B -> exists X Y, Proj P P' A B X Y /\ perpendicular A B X Y.
Proof.
intros P P' A B HProjp.
destruct (perp_vector A B) as [X [Y HPerp]]; [destruct HProjp; assumption|].
exists X, Y; split; [apply projp_to_project|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma projp_is_project : forall P P' A B,
  Projp P P' A B -> exists X Y, Proj P P' A B X Y.
Proof.
intros P P' A B HProjp.
destruct (projp_is_project_perp P P' A B HProjp) as [X [Y [HProj _]]].
exists X, Y; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma project_to_projp : forall P P' A B X Y,
  Proj P P' A B X Y -> perpendicular A B X Y -> Projp P P' A B.
Proof.
intros P P' A B X Y [HAB [_ [_ [HCol [HPar|HEq]]]]] HPerp;
split; [assumption| |assumption|].
- left; split; [assumption|].
  apply perp_sym, par_perp__perp with X Y; Par; Perp.
- right; subst; split; [assumption|reflexivity].
Qed.

(* Unused in GeoCoq. *)
Lemma projp_project_to_perp : forall P P' A B X Y,
  P <> P' -> Projp P P' A B -> Proj P P' A B X Y -> perpendicular A B X Y.
Proof.
intros P P' A B X Y HPP' [_ [[_ HPerp]|[_ HEq]]] [_ [_ [_ [_ [HPar|HEq']]]]];
[|contradiction..].
apply perp_sym, par_perp__perp with P P'; Perp.
Qed.

(* Unused in GeoCoq. *)
Lemma project_par_project : forall P P' A B X Y X' Y',
  Proj P P' A B X Y -> parallel X Y X' Y' -> Proj P P' A B X' Y'.
Proof.
intros P P' A B X Y X' Y' [HAB [HXY [HNPar [HCol HPP']]]] HPar.
destruct (par_distincts X Y X' Y' HPar) as [_ [_ HX'Y']].
repeat split; [assumption|assumption| |assumption|].
- intro HPar'; apply HNPar, par_trans with X' Y'; Par.
- destruct HPP' as [HPar'|]; [left; apply par_trans with X Y|right]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma project_project_par : forall P P' A B X Y X' Y',
  P <> P' -> Proj P P' A B X Y -> Proj P P' A B X' Y' -> parallel X Y X' Y'.
Proof.
intros P P' A B X Y X' Y' HPP' HP HP'.
apply par_trans with P P'; [apply par_symmetry|];
apply project_par_dir with A B; assumption.
Qed.

Lemma projp_preserves_bet : forall A B C A' B' C' X Y,
  betweenNonStrict A B C ->
  Projp A A' X Y -> Projp B B' X Y -> Projp C C' X Y ->
  betweenNonStrict A' B' C'.
Proof.
intros A B C A' B' C' X Y HBet HA HB HC.
destruct (projp_is_project_perp A A' X Y HA) as [T [U [HProj HPerp]]].
apply (project_preserves_bet X Y T U A B C A' B' C' HBet HProj);
apply projp_to_project; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma projp_preserves_eqv : forall A B C A' B' C' D D' X Y,
  EqV A B C D ->
  Projp A A' X Y -> Projp B B' X Y -> Projp C C' X Y -> Projp D D' X Y ->
  EqV A' B' C' D'.
Proof.
intros A B C A' B' C' D D' X Y HEqV HA HB HC HD.
destruct (projp_is_project_perp A A' X Y HA) as [T [U [HProj HPerp]]].
apply (project_preserves_eqv A B C D A' B' C' D' X Y T U HEqV HProj);
apply projp_to_project; assumption.
Qed.

Lemma projp2_col : forall A B C P Q,
  Projp P A B C -> Projp Q A B C -> collinear A P Q.
Proof.
intros A B C P Q [HBC1 HP] [HBC2 HQ].
destruct HP as [[HCol1 HPerp1]|[HCol1 HEq1]];
destruct HQ as [[HCol2 HPerp2]|[HCol2 HEq2]]; treat_equalities; Col.
apply perp2__col with B C; Perp.
Qed.

Lemma projp_projp_perp : forall P P1 P2 Q1 Q2,
  P1 <> P2 -> Projp P1 P Q1 Q2 -> Projp P2 P Q1 Q2 ->
  perpendicular P1 P2 Q1 Q2.
Proof.
intros P P1 P2 Q1 Q2 HP1P2 [_ HP1] [_ HP2].
destruct HP1 as [[HCol1 HPerp1]|[HCol1 HEq1]];
destruct HP2 as [[HCol2 HPerp2]|[HCol2 HEq2]];
treat_equalities; Perp; [|intuition].
apply perp_sym, perp_col0 with P1 P; Perp; Col.
apply col_permutation_2, perp2__col with Q1 Q2; Perp.
Qed.

Lemma perp_projp2_eq : forall A A' B B' C D,
  Projp A A' C D -> Projp B B' C D -> perpendicular A B C D -> A' = B'.
Proof.
intros A A' B B' C D [HCD HA'] [_ HB'] HPerp.
assert (HColA : collinear A B A').
  {
  destruct HA' as [[_ HPerpA]|[_ HEq]]; [|subst; Col].
  apply par_id, l12_9_2D with C D; Perp.
  }
assert (HColB : collinear A B B').
  {
  destruct HB' as [[_ HPerpB]|[_ HEq]]; [|subst; Col].
  apply col_permutation_4, par_id, l12_9_2D with C D; Perp.
  }
assert (HColA' : collinear C D A')
  by (destruct HA' as [[HCol _]|[HCol HEq]]; [|subst]; Col).
assert (HColB' : collinear C D B')
  by (destruct HB' as [[HCol _]|[HCol HEq]]; [|subst]; Col).
destruct (perp_not_col2 A B C D HPerp) as [HNCol|HNCol];
[apply (l6_21 A B C D)|apply (l6_21 A B D C)]; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma col_par_projp2_eq : forall L11 L12 L21 L22 P P' P'',
  collinear L11 L12 P -> parallel L11 L12 L21 L22 ->
  Projp P P' L21 L22 -> Projp P' P'' L11 L12 ->
  P = P''.
Proof.
intros L11 L12 L21 L22 P P' P'' HCol1 HPar [HDiff1 HP'] [HDiff2 HP''].
destruct HP' as [[HCol2 HPerp1]|[HCol2 HEq1]];
destruct HP'' as [[HCol3 HPerp2]|[HCol3 HEq2]].
- assert (HPar' : parallel P P' P' P'').
    {
    apply l12_9_2D with L11 L12; Perp.
    apply perp_sym, par_perp__perp with L21 L22; Par.
    }
  destruct HPar' as [HPars|[_ [_ [HCol4 _]]]];
  [exfalso; apply HPars; exists P'; Col|].
  destruct (perp_not_col2 L11 L12 P' P'' HPerp2) as [HNCol|]; [|intuition].
  apply (l6_21 L11 L12 P' P); Col; assert_diffs; auto.
- treat_equalities.
  assert (HPerp2 : perpendicular L11 L12 P' P)
    by (apply par_perp__perp with L21 L22; Par; Perp).
  destruct (perp_not_col2 L11 L12 P' P HPerp2) as [HNCol|]; [|intuition].
  apply (l6_21 L11 L12 P' P); Col; assert_diffs; auto.
- treat_equalities.
  destruct (perp_not_col2 L11 L12 P P'' HPerp2) as [HNCol|]; [|intuition].
  apply (l6_21 L11 L12 P P''); Col; assert_diffs; auto.
- treat_equalities; reflexivity.
Qed.

Lemma col_2_par_projp2_cong : forall A A' B B' L11 L12 L21 L22,
  collinear L11 L12 A' -> collinear L11 L12 B' ->
  parallel L11 L12 L21 L22 ->
  Projp A' A L21 L22 -> Projp B' B L21 L22 ->
  congruent A B A' B'.
Proof.
intros A A' B B' L11 L12 L21 L22 HColA' HColB' [HPars|HPar] HProjpA HProjpB.
- destruct (eq_dec_points A' B') as [|HA'B'].
  + treat_equalities.
    assert (HAB : A = B) by (apply projp_id with A' L21 L22; assumption).
    treat_equalities; Cong.
  + destruct (eq_dec_points A B) as [|HAB].
    * treat_equalities; exfalso.
      assert (HCol : collinear A A' B')
        by (apply projp2_col with L21 L22; auto).
      assert (HColA : collinear L21 L22 A) by (apply projp_col with A'; auto).
      apply HPars; exists A; split; [assert_diffs; ColR|Col].
    * assert (HPlg : parallelogram A B B' A').
        {
        apply pars_par_plg.
        - apply par_strict_col2_par_strict with L11 L12; auto.
          apply par_strict_symmetry, par_strict_col2_par_strict with L21 L22;
          [auto|assumption|apply projp_col with A'|apply projp_col with B'];
          assumption.
        - destruct HProjpA as [_ [[HColA HPerp1]|[HColA _]]];
          [|exfalso; apply HPars; exists A'; Col].
          destruct HProjpB as [_ [[HColB HPerp2]|[HColB _]]];
          [|exfalso; apply HPars; exists B'; Col].
          apply l12_9_2D with L21 L22; Perp.
        }
      apply plg_cong in HPlg; [destruct HPlg as [HCong _]|..]; Cong.
- destruct HPar as [HL1 [HL2 [HCol1 HCol2]]].
  assert (HAA' : A = A')
    by (symmetry; apply col_projp_eq with L21 L22; [ColR|assumption]).
  assert (HBB' : B = B')
    by (symmetry; apply col_projp_eq with L21 L22; [ColR|assumption]).
  treat_equalities; Cong.
Qed.

Lemma projp_par_projp : forall P P1 P2 A1 A2 B1 B2,
  parallel A1 A2 B1 B2 -> Projp P P1 A1 A2 -> Projp P1 P2 B1 B2 -> Projp P P2
    B1 B2.
Proof.
intros P P1 P2 A1 A2 B1 B2 HPar HP1 HP2.
assert (HCol := projp_col B1 B2 P1 P2 HP2).
split; [destruct HP2; auto|].
elim (eq_dec_points P P2); intro HDiff; [subst; right; split; Col|left; split;
  auto].
elim (eq_dec_points P P1); intro HPP1;
[subst P1; destruct HP2 as [_ [[_ HPerp]|[_ Heq]]]; [Perp|contradiction]|].
assert (HPerp1 : perpendicular B1 B2 P P1).
  {
  destruct HP1 as [_ [[_ HPerp]|[_ Heq]]]; [|contradiction].
  apply par_perp__perp with A1 A2; Perp.
  }
elim (eq_dec_points P1 P2); intro HP1P2; [subst; auto|].
destruct HP2 as [_ [[_ HPerp2]|[_ Heq]]]; [|contradiction].
assert (collinear P1 P P2) by (apply perp2__col with B1 B2; Perp).
apply perp_col0 with P1 P; Perp; Col.
Qed.

End Projections.