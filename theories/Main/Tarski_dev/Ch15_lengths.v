Require Export GeoCoq.Main.Tarski_dev.Ch14_order.

Section T15.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** Lemma 15.2 *)
(** Cong corresponds to length equality.*)
(** Le corresponds to length inequality.*)

Lemma length_pos : forall O E E' A B L,
  Length O E E' A B L -> LeP O E E' O L.
Proof.
intros O E E' A B L [_ [_ [HLe _]]]; exact HLe.
Qed.

Lemma length_id_1 : forall O E E' A B,
  Length O E E' A B O -> A = B.
Proof.
intros O E E' A B [_ [_ [_ HCong]]].
apply (cong_reverse_identity O), HCong.
Qed.

Lemma length_id_2 : forall O E E' A,
  O <> E -> Length O E E' A A O.
Proof.
intros O E E' A HOE.
repeat split; [assumption|Col|right; reflexivity|Cong].
Qed.

Lemma length_id : forall O E E' A B,
  Length O E E' A B O <-> (A = B /\ O <> E).
Proof.
intros O E E' A B; split.
- intro HL; split; [apply (length_id_1 O E E'), HL|destruct HL; assumption].
- intros [HAB HOE]; subst B; apply length_id_2, HOE.
Qed.

Lemma length_eq_cong_1 : forall O E E' A B C D AB,
  Length O E E' A B AB -> Length O E E' C D AB -> congruent A B C D.
Proof.
intros O E E' A B C D AB [_ [_ [_ HCong1]]] [_ [_ [_ HCong2]]].
apply cong_transitivity with O AB; Cong.
Qed.

Lemma length_eq_cong_2 : forall O E E' A B C D AB,
  Length O E E' A B AB -> congruent A B C D -> Length O E E' C D AB.
Proof.
intros O E E' A B C D AB [HOE [HCol [HLe HCong1]]] HCong2.
repeat split; [assumption..|apply cong_transitivity with A B; Cong].
Qed.

Lemma ltP_pos : forall O E E' A, LtP O E E' O A  -> Ps O E A.
Proof.
intros O E E' A [A' [HDiff HPs]].
destruct (diff_ar2 O E E' A O A' HDiff) as [HNC [HA _]].
rewrite (diff_uniqueness O E E' A O A A'); [assumption|apply diff_A_O|];
  assumption.
Qed.

Lemma leP_O_ps : forall O E E' X, LeP O E E' O X -> X = O \/ Ps O E X.
Proof.
intros O E E' X [HLt|HX]; [right; apply (ltP_pos O E E'), HLt|left; auto].
Qed.

Lemma bet_leP : forall O E E' AB CD,
  betweenNonStrict O AB CD -> LeP O E E' O AB -> LeP O E E' O CD ->
  LeP O E E' AB CD.
Proof.
intros O E E' AB CD HBet HLe1 [HLt2|HCD];
  [|subst CD; right; symmetry; apply between_identity, HBet].
destruct (eq_dec_points AB CD) as [|HABCD]; [right; assumption|left].
destruct (ltP_ar2 O E E' O CD HLt2) as [HNC [_ [HCD _]]].
assert (HPs2 := ltP_pos O E E' CD HLt2).
destruct HPs2 as [HCDO [HEO HBet2]].
assert (HAB : collinear O E AB) by ColR.
destruct (diff_exists O E E' CD AB HNC HCD HAB) as [D HD].
exists D; split; [assumption|].
assert (HPlg : parallelogramFlat O AB CD D)
  by (apply (diff_to_plg O E E'); [right|]; assumption).
apply plgf_char in HPlg; destruct HPlg as [_ [_ [HC1 [HC2 _]]]].
assert (HBet' : betweenNonStrict CD D O)
  by (apply (l4_6 O AB CD); [|repeat split]; Cong).
split; [intro; subst D; apply HABCD, eq_sym, (diff_null_eq O E E'), HD|].
split; [assumption|].
destruct HBet2 as [HBet2|HBet2];
  [left; apply (between_exchange4 O D CD E)|apply (l5_3 O D E CD)]; Between.
Qed.

Lemma leP_bet : forall O E E' AB CD,
  LeP O E E' AB CD -> LeP O E E' O AB -> LeP O E E' O CD ->
  betweenNonStrict O AB CD.
Proof.
intros O E E' AB CD [[X [HDiff HPs]]|HAB] HLe1 HLe2;
  [|subst; apply between_trivial].
apply diff_sum in HDiff.
destruct (leP_O_ps O E E' AB HLe1) as [|HPs1];
  [subst AB; apply between_trivial2|].
apply (l14_36_a O E E' AB X CD); [assumption|].
apply l6_7 with E; [assumption|apply l6_6, HPs].
Qed.

Lemma length_Ar2 : forall O E E' A B AB,
  Length O E E' A B AB -> (collinear O E AB /\ ~ collinear O E E') \/ AB = O.
Proof.
intros O E E' A B AB [_ [HAB [[[P [HDiff _]]|HO] _]]];
  [left; split; [assumption|]|right; symmetry; assumption].
destruct (diff_ar2 O E E' AB O P HDiff) as [HNC _]; assumption.
Qed.

Lemma length_leP_le_1 : forall O E E' A B C D AB CD,
  Length O E E' A B AB -> Length O E E' C D CD -> LeP O E E' AB CD ->
  lessEqual A B C D.
Proof.
intros O E E' A B C D AB CD [_ [_ [HLe1 HC1]]] [_ [_ [HLe2 HC2]]] HLe.
assert (HBet := leP_bet O E E' AB CD HLe HLe1 HLe2).
apply (l5_6 O AB O CD); [apply bet__le1213, HBet|Cong..].
Qed.

Lemma length_leP_le_2 : forall O E E' A B C D AB CD,
  Length O E E' A B AB -> Length O E E' C D CD -> lessEqual A B C D ->
  LeP O E E' AB CD.
Proof.
intros O E E' A B C D AB CD [_ [_ [HLe1 HC1]]] [_ [_ [HLe2 HC2]]] HLe.
apply bet_leP; [|assumption..].
destruct (leP_O_ps O E E' AB HLe1) as [|HPs1];
  [subst AB; apply between_trivial2|].
destruct (leP_O_ps O E E' CD HLe2) as [|HPs2].
- subst CD; exfalso; destruct HPs1 as [HABO _]; apply HABO.
  assert (HCD : C = D) by (apply (cong_reverse_identity O); Cong).
  subst D; assert (HAB : A = B) by (apply le_zero with C; assumption).
  subst B; symmetry; apply cong_identity with A, HC1.
- apply l6_13_1; [apply l6_7 with E; [assumption|apply l6_6, HPs2]|].
  apply (l5_6 A B C D); Cong.
Qed.

Lemma l15_3 : forall O E E' A B C, Sum O E E' A B C -> congruent O B A C.
Proof.
intros O E E' A B C HSum.
apply eqv_cong, eqv_permut, (sum__eqv O E E'), HSum.
Qed.

(** Lemma 15.4. *)
(** Triangular equality. *)
Lemma length_uniqueness : forall O E E' A B AB AB',
  Length O E E' A B AB -> Length O E E' A B AB' -> AB = AB'.
Proof.
intros O E E' A B AB AB' [_ [_ [HLe1 HC1]]] [_ [_ [HLe2 HC2]]].
destruct (eq_dec_points A B) as [|HAB].
- subst B; transitivity O.
  + symmetry; apply cong_identity with A, HC1.
  + apply cong_identity with A, HC2.
- destruct (leP_O_ps O E E' AB HLe1) as [|HPs1];
    [subst AB; exfalso; apply HAB, (cong_reverse_identity O), HC1|].
  destruct (leP_O_ps O E E' AB' HLe2) as [|HPs2];
    [subst AB'; exfalso; apply HAB, (cong_reverse_identity O), HC2|].
  apply (l6_11_uniqueness O A B E); assumption.
Qed.

Lemma length_cong : forall O E E' A B AB,
  Length O E E' A B AB -> congruent A B O AB.
Proof.
intros O E E' A B AB [_ [_ [_ HCong]]]; Cong.
Qed.

Lemma length_Ps : forall O E E' A B AB,
  AB <> O -> Length O E E' A B AB -> Ps O E AB.
Proof.
intros O E E' A B AB HABO [_ [_ [HLe _]]].
destruct (leP_O_ps O E E' AB HLe) as [|HPs]; [contradiction|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma length_not_col_null : forall O E E' A B AB,
  collinear O E E' -> Length O E E' A B AB -> AB = O.
Proof.
intros O E E' A B AB HCol [_ [_ [[[X [HDiff _]]|HAB] _]]];
  [|symmetry; assumption].
exfalso; destruct (diff_ar2 O E E' AB O X HDiff) as [HNC _]; contradiction.
Qed.

(* Unused in GeoCoq. *)
Lemma triangular_equality_equiv :
  (forall O E A , O <> E -> (forall E' B C AB BC AC,
   betweenNonStrict A B C ->
   Length O E E' A B AB -> Length O E E' B C BC -> Length O E E' A C AC ->
   Sum O E E' AB BC AC)) <->
  (forall O E E' A B C AB BC AC,
   O <> E -> betweenNonStrict A B C ->
   Length O E E' A B AB -> Length O E E' B C BC -> Length O E E' A C AC ->
   Sum O E E' AB BC AC).
Proof.
split.
- intros HTri O E E' A B C AB BC AC HOE; apply (HTri O E A HOE E' B C).
- intros HTri O E A HOE E' B C AB BC AC; apply (HTri O E E' A B C AB BC AC HOE).
Qed.

(* Unused in GeoCoq. *)
Lemma not_triangular_equality1 : forall O E A ,
  O <> E ->
  ~ (forall E' B C AB BC AC,
  betweenNonStrict A B C ->
  Length O E E' A B AB -> Length O E E' B C BC -> Length O E E' A C AC ->
  Sum O E E' AB BC AC).
Proof.
intros O E A HOE HTri.
assert (HL := length_id_2 O E E A HOE).
destruct (HTri E A A O O O (between_trivial A A) HL HL HL) as [[HNC _] _].
apply HNC; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma length_O : forall O E E', O <> E -> Length O E E' O O O.
Proof.
intros O E E' HOE.
apply length_id_2, HOE.
Qed.

Lemma triangular_equality_bis : forall O E E' A B C AB BC AC,
  A <> B \/ A <> C \/ B <> C -> O <> E -> betweenNonStrict A B C ->
  Length O E E' A B AB -> Length O E E' B C BC -> Length O E E' A C AC ->
  Sum O E E' AB BC AC.
Proof.
intros O E E' A B C AB BC AC HD HOE HBet HAB HBC HAC.
assert (HPos : forall P Q L, Length O E E' P Q L -> P <> Q ->
                 Ps O E L /\ ~ collinear O E E').
  {
  intros P Q L [_ [_ [[HLt|HL] HCong]]] HPQ;
    [|subst L; exfalso; apply HPQ, (cong_reverse_identity O); Cong].
  split; [apply (ltP_pos O E E'), HLt|].
  destruct (ltP_ar2 O E E' O L HLt) as [HNC _]; assumption.
  }
assert (HNC : ~ collinear O E E')
  by (destruct HD as [HD|[HD|HD]];
      [destruct (HPos A B AB)|destruct (HPos A C AC)|destruct (HPos B C BC)];
      assumption).
assert (HCol1 : collinear O E AB) by (destruct HAB as [_ [? _]]; assumption).
assert (HCol2 : collinear O E BC) by (destruct HBC as [_ [? _]]; assumption).
assert (HCol3 : collinear O E AC) by (destruct HAC as [_ [? _]]; assumption).
destruct (eq_dec_points A B) as [|HAB0].
- subst B.
  assert (HABO : AB = O)
    by (apply (length_uniqueness O E E' A A); [|apply length_id_2]; assumption).
  rewrite (length_uniqueness O E E' A C BC AC HBC HAC), HABO.
  apply sum_O_B; assumption.
- destruct (eq_dec_points B C) as [|HBC0].
  + subst C.
    assert (HBCO : BC = O)
      by (apply (length_uniqueness O E E' B B); [|apply length_id_2];
          assumption).
    rewrite (length_uniqueness O E E' A B AB AC HAB HAC), HBCO.
    apply sum_A_O; assumption.
  + destruct (HPos A B AB HAB HAB0) as [HPs1 _].
    destruct (HPos B C BC HBC HBC0) as [HPs2 _].
    assert (HAC0 : A <> C)
      by (intro; subst C; apply HAB0, between_identity, HBet).
    destruct (HPos A C AC HAC HAC0) as [HPs3 _].
    destruct (sum_exists O E E' HNC AB BC HCol1 HCol2) as [AC' HS].
    assert (HBet' : betweenNonStrict O AB AC')
      by (apply (l14_36_a O E E' AB BC); [assumption|];
          apply l6_7 with E; [|apply l6_6]; assumption).
    assert (HCong : congruent O AC' A C).
      {
      apply (l2_11 O AB AC' A B C); [assumption|assumption| |].
      - apply cong_symmetry, (length_cong O E E'), HAB.
      - apply cong_transitivity with O BC;
          apply cong_symmetry; [apply (l15_3 O E E'), HS|].
        apply (length_cong O E E'), HBC.
      }
    rewrite (l6_11_uniqueness O A C E AC AC');
      [assumption
      |assumption
      |apply cong_symmetry, (length_cong O E E'), HAC
      |apply (sum_pos_pos O E E' AB BC); assumption
      |assumption].
Qed.

Lemma triangular_equality : forall O E E' A B C AB BC AC,
  O <> E -> betweenNonStrict A B C ->
  Is_length O E E' A B AB -> Is_length O E E' B C BC ->
  Is_length O E E' A C AC ->
  Sumg O E E' AB BC AC.
Proof.
intros O E E' A B C AB BC AC HOE HBet [HAB|[HF _]] [HBC|[HF' _]] [HAC|[HF'' _]];
  try (exfalso; apply HOE; assumption).
destruct (eq_dec_points A B) as [|HAB0];
  [|left; apply (triangular_equality_bis O E E' A B C); [left|..]; assumption].
destruct (eq_dec_points B C) as [|HBC0];
  [|left; apply (triangular_equality_bis O E E' A B C); [right; right|..];
    assumption].
subst B C.
assert (HABO : AB = O)
  by (apply (length_uniqueness O E E' A A); [|apply length_id_2]; assumption).
assert (HBCO : BC = O)
  by (apply (length_uniqueness O E E' A A); [|apply length_id_2]; assumption).
assert (HACO : AC = O)
  by (apply (length_uniqueness O E E' A A); [|apply length_id_2]; assumption).
subst AB BC AC.
destruct (col_dec O E E') as [HCol|HNC];
  [right; split; [intros [HNC _]; contradiction|reflexivity]|].
left; apply sum_O_O, HNC.
Qed.

(** Lemma 15.5. *)
(** Known as Thales theorem or intercept theorem. *)
Lemma length_out : forall O E E' A B C D AB CD,
  A <> B -> C <> D -> Length O E E' A B AB -> Length O E E' C D CD ->
  onRay O AB CD.
Proof.
intros O E E' A B C D AB CD HAB HCD HL1 HL2.
assert (HABO : AB <> O)
  by (intro; subst AB; apply HAB, (length_id_1 O E E'), HL1).
assert (HCDO : CD <> O)
  by (intro; subst CD; apply HCD, (length_id_1 O E E'), HL2).
apply l6_7 with E;
  [apply (length_Ps O E E' A B)|apply l6_6, (length_Ps O E E' C D)];
  assumption.
Qed.

Lemma image_preserves_bet1 : forall X Y A B C A' B' C',
  betweenNonStrict A B C -> reflection A A' X Y -> reflection B B' X Y ->
  reflection C C' X Y -> betweenNonStrict A' B' C'.
Proof.
intros X Y A B C A' B' C' HBet HR1 HR2 HR3.
destruct (eq_dec_points X Y) as [|HXY].
- subst Y.
  destruct HR1 as [[HXX _]|[_ HM1]]; [exfalso; apply HXX; reflexivity|].
  destruct HR2 as [[HXX _]|[_ HM2]]; [exfalso; apply HXX; reflexivity|].
  destruct HR3 as [[HXX _]|[_ HM3]]; [exfalso; apply HXX; reflexivity|].
  apply (l7_15 A B C A' B' C' X); Midpoint.
- destruct HR1 as [[_ HR1]|[HXY' _]]; [|contradiction].
  destruct HR2 as [[_ HR2]|[HXY' _]]; [|contradiction].
  destruct HR3 as [[_ HR3]|[HXY' _]]; [|contradiction].
  apply (image_preserves_bet A B C A' B' C' X Y); assumption.
Qed.

Lemma image_preserves_out : forall X Y A B C A' B' C',
  onRay A B C -> reflection A A' X Y -> reflection B B' X Y ->
  reflection C C' X Y -> onRay A' B' C'.
Proof.
intros X Y A B C A' B' C' [HBA [HCA HBet]] HR1 HR2 HR3.
split; [intro; subst B'; apply HBA, (l10_2_uniqueness X Y A'); assumption|].
split; [intro; subst C'; apply HCA, (l10_2_uniqueness X Y A'); assumption|].
destruct HBet as [HBet|HBet];
  [left; apply (image_preserves_bet1 X Y A B C)
  |right; apply (image_preserves_bet1 X Y A C B)]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma project_preserves_out : forall A B C A' B' C' P Q X Y,
  onRay A B C -> ~ parallel A B X Y ->
  Proj A A' P Q X Y -> Proj B B' P Q X Y -> Proj C C' P Q X Y ->
  onRay A' B' C'.
Proof.
intros A B C A' B' C' P Q X Y [HBA [HCA HBet]] HNP HPj1 HPj2 HPj3.
split; [|split].
- intro; subst B'; apply HNP, (ker_par A B A' P Q X Y); auto.
- intro; subst C'.
  assert (HPar : parallel A C X Y) by (apply (ker_par A C A' P Q X Y); auto).
  apply HNP, (par_col_par_2 A C); [auto|destruct HBet; Col|assumption].
- destruct HBet as [HBet|HBet];
    [left; apply (project_preserves_bet P Q X Y A B C A' B' C')
    |right; apply (project_preserves_bet P Q X Y A C B A' C' B')];
    assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma conga_bet_conga : forall A B C D E F A' C' D' F',
  congruentAngles A B C D E F -> A' <> B -> C' <> B -> D' <> E -> F' <> E ->
  betweenNonStrict A B A' -> betweenNonStrict C B C' ->
  betweenNonStrict D E D' -> betweenNonStrict F E F' ->
  congruentAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HConga HA'B HC'B HD'E HF'E HBet1 HBet2 HBet3
  HBet4.
assert (HConga' := l11_13 A B C D E F A' D' HConga HBet1 HA'B HBet3 HD'E).
apply conga_comm, (l11_13 C B A' F E D' C' F'); [CongA|assumption..].
Qed.

Lemma thales : forall O E E' P A B C D A1 B1 C1 D1 AD,
  O <> E -> collinear P A B -> collinear P C D -> ~ collinear P A C ->
  Pj A C B D ->
  Length O E E' P A A1 -> Length O E E' P B B1 ->
  Length O E E' P C C1 -> Length O E E' P D D1 ->
  Prodg O E E' A1 D1 AD ->
  Prodg O E E' C1 B1 AD.
Proof.
intros O E E' P A B C D A1 B1 C1 D1 AD HOE HPAB HPCD HNCol HPj HA1 HB1 HC1 HD1
  HAD.
destruct (col_dec O E E') as [HCol|HNColE].
  {
  right; split; [intros [HNC _]; contradiction|].
  destruct HAD as [[[HNC _] _]|[_ HAD]]; [contradiction|assumption].
  }
assert (HPA : P <> A) by (intro; subst; apply HNCol; Col).
assert (HPC : P <> C) by (intro; subst; apply HNCol; Col).
assert (HAC : A <> C) by (intro; subst; apply HNCol; Col).
assert (HCA1 : collinear O E A1) by (destruct HA1 as [_ [? _]]; assumption).
assert (HCB1 : collinear O E B1) by (destruct HB1 as [_ [? _]]; assumption).
assert (HCC1 : collinear O E C1) by (destruct HC1 as [_ [? _]]; assumption).
assert (HCD1 : collinear O E D1) by (destruct HD1 as [_ [? _]]; assumption).
destruct HAD as [HAD|[HNAr2 _]];
  [|exfalso; apply HNAr2; repeat split; assumption].
destruct (eq_dec_points P B) as [|HPB].
  {
  subst B.
  assert (HDP : D = P).
    {
    destruct HPj as [HPar|]; [|auto].
    exfalso; apply HNCol.
    assert (HPar' : parallel C A C P)
      by (apply par_comm, par_col_par with D; Col).
    apply par_id in HPar'; Col.
    }
  subst D.
  apply length_cong in HB1; apply length_cong in HD1; treat_equalities.
  apply prod_O_r_eq in HAD; subst AD.
  left; apply prod_0_r; assumption.
  }
assert (HPar : parallel A C B D).
  {
  destruct HPj as [|]; [assumption|subst D].
  exfalso; apply HPB, (l6_21 P A C P); Col.
  }
assert (HPD : P <> D).
  {
  intro; subst D; apply HNCol.
  assert (HPar' : parallel A C P A) by (apply par_col2_par with B P; Col).
  assert (HC : collinear A P C) by (apply par_id; Par).
  Col.
  }
assert (HOA1B1 : onRay O A1 B1) by (apply (length_out O E E' P A P B); auto).
assert (HOA1C1 : onRay O A1 C1) by (apply (length_out O E E' P A P C); auto).
assert (HOC1D1 : onRay O C1 D1) by (apply (length_out O E E' P C P D); auto).
assert (HNCol1 : ~ collinear O A1 E') by (intro; apply HNColE; ColR).
destruct (l10_16 P A C O A1 E') as [C1' [HC3 HOS]];
  [Col|Col|apply (length_cong O E E'), HA1|].
assert (HNCol2 : ~ collinear O A1 C1')
  by (apply one_side_not_col124 with E'; assumption).
assert (HNCol3 : ~ collinear O C1 C1')
  by (intro; apply HNCol2; apply out_col in HOA1C1; ColR).
destruct (midpoint_existence C1 C1') as [M HM].
assert (HOM : O <> M)
  by (intro; subst M; apply HNCol3; apply midpoint_col in HM; Col).
destruct (l10_2_existence O M D1) as [D1' HRD].
assert (HRC : reflection C1' C1 O M).
  {
  apply cong_midpoint__image; [|assumption].
  apply (length_cong O E E') in HC1; destruct HC3 as [_ [HC3 _]].
  apply cong_transitivity with P C; Cong.
  }
assert (HOC1'D1' : onRay O C1' D1')
  by (apply (image_preserves_out O M O C1 D1);
      [assumption|apply image_triv|apply l10_4; assumption..]).
assert (HCongD : congruent O D1 O D1')
  by (apply (l10_10 O M); [apply image_triv|assumption]).
assert (HPj1 : Pj C1 C1' D1 D1').
  {
  apply is_image_is_image_spec in HRC; [|assumption].
  apply is_image_is_image_spec in HRD; [|assumption].
  destruct HRD as [_ [HPerpD|]]; [|right; assumption].
  destruct HRC as [_ [HPerpC|]];
    [|treat_equalities; exfalso; apply HNCol3; Col].
  left; apply l12_9_2D with O M; Perp.
  }
assert (HPar1 : parallel A P B P)
  by (apply par_col2_par with A P; Col; apply par_reflexivity; auto).
assert (HPar2 : parallel P C P D)
  by (apply par_col2_par with P C; Col; apply par_reflexivity; auto).
assert (HA : congruentAngles C A P D B P) by (apply triangle_par; Col; Par).
assert (HP : congruentAngles A P C B P D) by (apply triangle_par; Col; Par).
assert (HB1D1' : B1 <> D1').
  {
  intro; subst D1'.
  apply HNCol2; apply out_col in HOA1B1; apply out_col in HOC1'D1'; ColR.
  }
assert (HO : congruentAngles B1 O D1' B P D).
  {
  apply conga_trans with A1 O C1'; [apply out2__conga; Out|].
  apply conga_trans with A P C; [|assumption].
  destruct HC3 as [HC31 [HC32 HC33]].
  apply conga_sym, cong3_conga; [auto|auto|repeat split; Cong].
  }
destruct (l11_49 B1 O D1' B P D) as [_ HB];
  [assumption
  |apply (length_cong O E E') in HB1; Cong
  |apply (length_cong O E E') in HD1; apply cong_transitivity with O D1; Cong
  |].
destruct (HB HB1D1') as [HB' _]; clear HB.
assert (HPar3 : parallel A1 C1' B1 D1').
  {
  apply (l12_22_b A1 C1' B1 D1' O); [assumption| |].
  - apply out_one_side; [left; Col|assumption].
  - apply conga_trans with C A P.
    + destruct HC3 as [HC31 [HC32 HC33]].
      apply conga_sym, cong3_conga; [auto|auto|repeat split; Cong].
    + apply conga_trans with D B P; [assumption|CongA].
  }
assert (HProd : Prod O C1 C1' A1 D1 B1).
  {
  repeat split; [assumption|ColR..|].
  exists D1'; repeat split; [assumption|apply out_col; assumption|left; Par].
  }
destruct (prod_x_axis_unit_change O C1 C1' A1 D1 C1 B1 E) as [Y [HY1 HY2]];
  [repeat split; Col; ColR
  |ColR
  |auto
  |exists B1; split; [assumption|apply prod_1_l; Col; ColR]
  |].
left; apply prod_y_axis_change with C1'; [|assumption].
replace AD with Y; [assumption|].
apply (prod_uniqueness O E E' A1 D1); [|assumption].
apply prod_y_axis_change with C1'; assumption.
Qed.

Lemma projp_length_prod : forall O E E' A B C A' B' C' L1 L2 AB AC A'B' A'C' T,
  betweenNonStrict A B C ->
  Projp A A' L1 L2 -> Projp B B' L1 L2 -> Projp C C' L1 L2 ->
  Length O E E' A B AB -> Length O E E' A C AC ->
  Length O E E' A' B' A'B' -> Length O E E' A' C' A'C' ->
  Prod O E E' T AC AB -> Prod O E E' T A'C' A'B'.
Proof.
intros O E E' A B C A' B' C' L1 L2 AB AC A'B' A'C' T.
intros HBet HA' HB' HC' HAB HAC HA'B' HA'C' HT.
assert (HOE : O <> E) by (destruct HAB; assumption).
assert (HCols : ~ collinear O E E' /\ collinear O E T /\ collinear O E AC /\
                collinear O E AB)
  by (unfold Prod, Ar2 in HT; spliter; repeat split; assumption).
destruct HCols as [HNC [HColT [HColAC HColAB]]].
assert (HColLB : collinear O E A'B') by (destruct HA'B' as [_ []]; assumption).
assert (HColLC : collinear O E A'C') by (destruct HA'C' as [_ []]; assumption).
destruct (eq_dec_points A' C') as [|HA'C'0].
  {
  subst C'.
  assert (A' = B')
    by (apply between_identity, projp_preserves_bet with A B C L1 L2;
        assumption).
  subst B'.
  assert (A'B' = O)
    by (apply length_uniqueness with O E E' A' A'; [|apply length_id_2]; auto).
  assert (A'C' = O)
    by (apply length_uniqueness with O E E' A' A'; [|apply length_id_2]; auto).
  subst A'B' A'C'; apply prod_0_r; assumption.
  }
destruct (parallel_existence L1 L2 A) as [A1 [A2 [HA12 [HPar HCol]]]];
[destruct HA'; assumption|].
assert (HA : Projp A' A A1 A2).
  {
  split; [assumption|].
  destruct HA' as [_ [[_ HPerp]|[_ Heq]]];
  [left; split; [Col|]|right; subst; split; Col].
  apply par_perp__perp with L1 L2; Perp.
  }
destruct (projp_existence A1 A2 B') as [B'' HB'']; [assumption|].
destruct (projp_existence A1 A2 C') as [C'' HC'']; [assumption|].
assert (HB : Projp B B'' A1 A2) by (apply projp_par_projp with B' L1 L2; auto).
assert (HC : Projp C C'' A1 A2) by (apply projp_par_projp with C' L1 L2; auto).
assert (HLB : Length O E E' A B'' A'B').
  {
  apply length_eq_cong_2 with A' B'; [assumption|].
  apply cong_symmetry, col_2_par_projp2_cong with L1 L2 A1 A2;
  [apply projp_col with A|apply projp_col with B|..]; assumption.
  }
assert (HLC : Length O E E' A C'' A'C').
  {
  apply length_eq_cong_2 with A' C'; [assumption|].
  apply cong_symmetry, col_2_par_projp2_cong with L1 L2 A1 A2;
  [apply projp_col with A|apply projp_col with C|..]; assumption.
  }
assert (HAC'' : A <> C'').
  {
  intro; subst C''.
  assert (A'C' = O)
    by (apply length_uniqueness with O E E' A A; [|apply length_id_2]; auto).
  subst A'C'; apply HA'C'0, length_id_1 with O E E'; assumption.
  }
assert (HAC0 : AC <> O)
  by (intro; subst AC; apply length_id_1 in HAC; subst C;
      apply HAC'', col_projp_eq with A1 A2; Col).
assert (HColABC : collinear A B C) by (apply bet_col; auto).
assert (HColB'' : collinear A1 A2 B'') by (apply projp_col with B; auto).
assert (HColC'' : collinear A1 A2 C'') by (apply projp_col with C; auto).
destruct (col_dec A C C'') as [HCol1|HNCol1].
  {
  assert (C = C'') by (apply col_projp_eq with A1 A2; [ColR|assumption]).
  subst C''.
  assert (B = B'') by (apply col_projp_eq with A1 A2; [ColR|assumption]).
  subst B''.
  assert (A'B' = AB) by (apply length_uniqueness with O E E' A B; assumption).
  assert (A'C' = AC) by (apply length_uniqueness with O E E' A C; assumption).
  subst A'B' A'C'; assumption.
  }
destruct (prod_exists O E E' HNC AC A'B') as [F HF]; [assumption..|].
assert (HF' : Prodg O E E' A'C' AB F).
  {
  apply thales with A C B C'' B'' AC A'B'; [assumption|Col|ColR|assumption|
  |assumption..|left; assumption].
  destruct (eq_dec_points B B'') as [|HBB'']; [right; assumption|left].
  apply l12_9_2D with A1 A2.
  - destruct HC as [_ [[_ HPerp]|[_ Heq]]]; [Perp|subst; exfalso; Col].
  - destruct HB as [_ [[_ HPerp]|[_ Heq]]]; [Perp|contradiction].
  }
destruct HF' as [HF'|[HF' _]]; [|exfalso; apply HF'; repeat split; Col].
apply prod_comm in HF; apply prod_comm in HF'.
destruct (prod_exists O E E' HNC T A'C') as [K HK]; [assumption..|].
destruct (prod_exists O E E' HNC AC A'C') as [M HM]; [assumption..|].
assert (HKF : Prod O E E' K AC F).
  {
  apply prod_assoc1 with T A'C' M; [assumption|apply prod_comm, HM|].
  apply prod_assoc2 with AC A'C' AB; assumption.
  }
assert (K = A'B') by (apply prod_uniquenessA with O E E' AC F; assumption).
subst K; assumption.
Qed.

Lemma length_existence : forall O E E' A B,
  ~ collinear O E E' -> exists AB, Length O E E' A B AB.
Proof.
intros O E E' A B HNC.
assert (HEO : E <> O) by (intro; subst; apply HNC; Col).
destruct (segment_construction_2 E O A B HEO) as [AB [HBet HCong]].
assert (HCol : collinear O E AB) by (destruct HBet; Col).
exists AB; split; [auto|split; [assumption|split; [|Cong]]].
destruct (eq_dec_points AB O) as [|HABO]; [right; symmetry; assumption|left].
exists AB; split; [apply diff_A_O; assumption|].
split; [assumption|split; [assumption|]].
destruct HBet; [right|left]; assumption.
Qed.

(** Known as Euklid *)
Lemma l15_7 : forall O E E' A B C H AB AC AH AC2,
  O <> E -> rightAngle A C B -> perpendicularAt H C H A B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' A H AH ->
  (Prod O E E' AC AC AC2 <-> Prod O E E' AB AH AC2).
Proof.
intros O E E' A B C H AB AC AH AC2 HOE HPer HPerp HAB HAC HAH.
destruct (perp_in_distinct H C H A B HPerp) as [HCH HAB'].
assert (HABO : AB <> O)
  by (intro; subst AB; apply HAB', (length_id_1 O E E'), HAB).
assert (HNC : ~ collinear O E E')
  by (destruct (length_Ar2 O E E' A B AB HAB) as [[_ ?]|]; [|contradiction];
      assumption).
assert (HCol1 : collinear O E AB) by (destruct HAB as [_ [? _]]; assumption).
assert (HCol2 : collinear O E AC) by (destruct HAC as [_ [? _]]; assumption).
destruct (prod_exists O E E' HNC AC AC HCol2 HCol2) as [P HP].
assert (HP' : Prod O E E' AB AH P).
  {
  destruct (eq_dec_points H A) as [|HHA].
  - subst H.
    assert (HAHO : AH = O)
      by (apply (length_uniqueness O E E' A A); [|apply length_id_2];
          assumption).
    assert (HPer' : rightAngle C A B) by (apply perp_in_per, HPerp).
    assert (HCA : A = C) by (apply (l8_7 B); Perp).
    subst AH C.
    assert (HACO : AC = O)
      by (apply (length_uniqueness O E E' A A); [|apply length_id_2];
          assumption).
    subst AC; rewrite (prod_O_l_eq O E E' O P HP); apply prod_0_r; assumption.
  - assert (HCA : C <> A).
      {
      intro; subst C; apply HHA.
      apply perp_in_right_comm in HPerp; apply perp_in_id in HPerp; assumption.
      }
    assert (HCB : C <> B).
      {
      intro; subst C; apply HCH.
      apply perp_in_id in HPerp; symmetry; assumption.
      }
    assert (HNC' : ~ collinear A C B) by (apply per_not_col; auto).
    assert (HCol3 : collinear A B H)
      by (destruct HPerp as [_ [_ [_ [? _]]]]; Col).
    destruct (segment_construction_2 H A A C HHA) as [C' [HC'1 HC'2]].
    assert (HOut1 : onRay A H C').
      {
      split; [assumption|split; [|assumption]].
      intro; subst C'; apply HCA, eq_sym, (cong_reverse_identity A), HC'2.
      }
    destruct (segment_construction_2 C A A H HCA) as [H' [HH'1 HH'2]].
    assert (HOut2 : onRay A C H').
      {
      split; [assumption|split; [|assumption]].
      intro; subst H'; apply HHA, eq_sym, (cong_reverse_identity A), HH'2.
      }
    destruct (l11_49 H A C H' A C') as [HCong HConga];
      [apply conga_left_comm, out2__conga; Out|Cong|Cong|].
    destruct (HConga (not_eq_sym HCH)) as [HConga1 _].
    assert (HPer1 : rightAngle A H C)
      by (apply l8_2, (perp_in_per_1 C H A B H), HPerp).
    assert (HPer2 := l11_17 A H C A H' C' HPer1 HConga1).
    assert (HH'C' : H' <> C')
      by (intro; subst C'; apply HCH, (cong_reverse_identity H'); Cong).
    assert (HH'A : H' <> A) by (destruct HOut2 as [_ [? _]]; assumption).
    assert (HPar : parallel C B H' C').
      {
      apply (l12_9_2D C B H' C' A C); [apply perp_sym, per_perp; auto|].
      apply perp_sym, (perp_col A H' H' C' C); [auto|apply per_perp; auto|].
      apply out_col in HOut2; Col.
      }
    assert (HL1 : Length O E E' A C' AC)
      by (apply (length_eq_cong_2 O E E' A C); [|Cong]; assumption).
    assert (HL2 : Length O E E' A H' AH)
      by (apply (length_eq_cong_2 O E E' A H); [|Cong]; assumption).
    apply out_col in HOut1; apply out_col in HOut2.
    destruct (thales O E E' A C' B H' C AC AB AH AC P) as [HP0|[HNAr _]];
      [assumption
      |ColR
      |Col
      |intro; apply HNC'; ColR
      |left; Par
      |assumption..
      |left; assumption
      |apply prod_comm, HP0
      |].
    exfalso; apply HNAr; repeat split; [assumption| |assumption..].
    destruct HAH as [_ [? _]]; assumption.
  }
split; intro HP0.
- rewrite <- (prod_uniqueness O E E' AC AC P AC2 HP HP0); assumption.
- rewrite <- (prod_uniqueness O E E' AB AH P AC2 HP' HP0); assumption.
Qed.

Lemma l15_7_1 : forall O E E' A B C H AB AC AH AC2,
  O <> E -> rightAngle A C B -> perpendicularAt H C H A B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' A H AH ->
  Prod O E E' AC AC AC2 ->
  Prod O E E' AB AH AC2.
Proof.
intros O E E' A B C H AB AC AH AC2 HOE HPer HPerp HAB HAC HAH HProd.
apply (l15_7 O E E' A B C H AB AC AH AC2); assumption.
Qed.

Lemma l15_7_2 : forall O E E' A B C H AB AC AH AC2,
  O <> E -> rightAngle A C B -> perpendicularAt H C H A B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' A H AH ->
  Prod O E E' AB AH AC2 ->
  Prod O E E' AC AC AC2.
Proof.
intros O E E' A B C H AB AC AH AC2 HOE HPer HPerp HAB HAC HAH HProd.
apply (l15_7 O E E' A B C H AB AC AH AC2); assumption.
Qed.

Lemma length_sym : forall O E E' A B AB,
  Length O E E' A B AB -> Length O E E' B A AB.
Proof.
intros O E E' A B AB [HOE [HCol [HLe HCong]]].
repeat split; [assumption..|Cong].
Qed.

Lemma pythagoras : forall O E E' A B C AC BC AB AC2 BC2 AB2,
  O <> E -> rightAngle A C B ->
  Length O E E' A B AB ->
  Length O E E' A C AC ->
  Length O E E' B C BC ->
  Prod O E E' AC AC AC2 ->
  Prod O E E' BC BC BC2 ->
  Prod O E E' AB AB AB2 ->
  Sum  O E E' AC2 BC2 AB2.
Proof.
intros O E E' A B C AC BC AB AC2 BC2 AB2 HOE HPer HAB HAC HBC HAC2 HBC2 HAB2.
destruct (prod_ar2 O E E' AB AB AB2 HAB2) as [HNC _].
destruct (prod_ar2 O E E' AC AC AC2 HAC2) as [_ [_ [_ HCol1]]].
destruct (prod_ar2 O E E' BC BC BC2 HBC2) as [_ [_ [_ HCol2]]].
destruct (col_dec A C B) as [HCol|HNCol].
- destruct (l8_9 A C B HPer HCol) as [HAC'|HBC']; subst C.
  + assert (HACO : AC = O)
      by (apply (length_uniqueness O E E' A A); [|apply length_id_2];
          assumption).
    assert (HABBC : AB = BC)
      by (apply (length_uniqueness O E E' A B); [|apply length_sym];
          assumption).
    subst AC BC.
    rewrite (prod_O_l_eq O E E' O AC2 HAC2).
    rewrite (prod_uniqueness O E E' AB AB AB2 BC2 HAB2 HBC2).
    apply sum_O_B; assumption.
  + assert (HBCO : BC = O)
      by (apply (length_uniqueness O E E' B B); [|apply length_id_2];
          assumption).
    assert (HABAC : AB = AC)
      by (apply (length_uniqueness O E E' A B); assumption).
    subst BC AC.
    rewrite (prod_O_l_eq O E E' O BC2 HBC2).
    rewrite (prod_uniqueness O E E' AB AB AB2 AC2 HAB2 HAC2).
    apply sum_A_O; assumption.
- destruct (l8_18_existence A B C) as [P [HP1 HP2]]; [Col|].
  assert (HPerpIn : perpendicularAt P A B C P)
    by (apply (l8_14_2_1b_bis A B C P P); Col).
  destruct (l11_47 A B C P HPer) as [HBet [HAP HBP]]; [Perp|].
  destruct (length_existence O E E' A P HNC) as [AP HAP'].
  destruct (length_existence O E E' B P HNC) as [BP HBP'].
  assert (HSum : Sum O E E' AP BP AB)
    by (apply (triangular_equality_bis O E E' A P B);
        [left|..|apply length_sym|]; assumption).
  apply (distr_l O E E' AB AP BP AB AC2 BC2 AB2); [assumption| | |assumption].
  + apply (l15_7_1 O E E' A B C P AB AC AP AC2); Perp.
  + apply (l15_7_1 O E E' B A C P AB BC BP BC2); Perp;
      apply length_sym; assumption.
Qed.

Lemma is_length_exists : forall O E E' X Y,
  ~ collinear O E E' -> exists XY, Is_length O E E' X Y XY.
Proof.
intros O E E' X Y HNC.
destruct (eq_dec_points X Y) as [|HXY].
- subst Y; exists O; left; apply length_id_2; intro; subst; apply HNC; Col.
- destruct (length_existence O E E' X Y HNC) as [XY HL].
  exists XY; left; assumption.
Qed.

Lemma lt_to_ltp : forall O E E' A B L C D M,
  Length O E E' A B L -> Length O E E' C D M -> lessThan A B C D ->
  LtP O E E' L M.
Proof.
intros O E E' A B L C D M HL HM [HLe HNCong].
destruct (length_leP_le_2 O E E' A B C D L M HL HM HLe) as [HLt|HLM];
  [assumption|].
subst M; exfalso; apply HNCong, (length_eq_cong_1 O E E' A B C D L);
  assumption.
Qed.

Lemma ltp_to_lep : forall O E E' L M, LtP O E E' L M -> LeP O E E' L M.
Proof.
intros O E E' L M HLt.
left; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ltp_to_lt : forall O E E' A B L C D M,
  Length O E E' A B L -> Length O E E' C D M -> LtP O E E' L M ->
  lessThan A B C D.
Proof.
intros O E E' A B L C D M HL HM HLt.
split; [apply (length_leP_le_1 O E E' A B C D L M); [..|left]; assumption|].
intro HCong; apply (ltP_neq O E E' L M HLt).
apply (length_uniqueness O E E' C D);
  [apply (length_eq_cong_2 O E E' A B)|]; assumption.
Qed.

Lemma prod_col : forall O E E' A B AB,
  Ar2 O E E' A B A -> Prod O E E' A B AB -> collinear O E AB.
Proof.
intros O E E' A B AB _ HProd.
destruct (prod_ar2 O E E' A B AB HProd) as [_ [_ [_ HAB]]]; assumption.
Qed.

Lemma square_increase_strict : forall O E E' A B A2 B2,
  Ar2 O E E' A B A -> Ps O E A -> Ps O E B -> LtP O E E' A B ->
  Prod O E E' A A A2 -> Prod O E E' B B B2 ->
  LtP O E E' A2 B2.
Proof.
intros O E E' A B A2 B2 [HNC [HA [HB _]]] HPsA HPsB HLt HA2 HB2.
destruct (prod_ar2 O E E' A A A2 HA2) as [_ [_ [_ HA2']]].
destruct (prod_ar2 O E E' B B B2 HB2) as [_ [_ [_ HB2']]].
destruct (diff_exists O E E' B A HNC HB HA) as [BmA HBmA].
destruct (sum_exists O E E' HNC B A HB HA) as [BpA HBpA].
destruct (diff_exists O E E' B2 A2 HNC HB2' HA2') as [B2mA2 HB2mA2].
destruct (sum_ar2 O E E' B A BpA HBpA) as [_ [_ [_ HBpA']]].
destruct (diff_ar2 O E E' B A BmA HBmA) as [_ [_ [_ HBmA']]].
destruct (prod_exists O E E' HNC BpA BmA HBpA' HBmA') as [F HF].
assert (HF' := diff_of_squares O E E' B A B2 A2 B2mA2 BpA BmA F
                 HB2 HA2 HB2mA2 HBpA HBmA HF).
subst F; exists B2mA2; split; [assumption|].
apply (prod_pos_pos O E E' BpA BmA);
  [apply (sum_pos_pos O E E' B A)|apply (lt_diff_ps O E E' B A)|];
  assumption.
Qed.

Lemma square_increase : forall O E E' A B A2 B2,
  Ar2 O E E' A B A -> Ps O E A -> Ps O E B -> LeP O E E' A B ->
  Prod O E E' A A A2 -> Prod O E E' B B B2 ->
  LeP O E E' A2 B2.
Proof.
intros O E E' A B A2 B2 HAr HPsA HPsB [HLt|HAB] HA2 HB2.
- left; apply (square_increase_strict O E E' A B); assumption.
- subst B; right; apply (prod_uniqueness O E E' A A); assumption.
Qed.

(** A * (- B) = - (A * B). *)

Lemma prod_opp_r : forall O E E' A B C MB MC,
  Prod O E E' A B C -> Opp O E E' B MB -> Opp O E E' C MC ->
  Prod O E E' A MB MC.
Proof.
intros O E E' A B C MB MC HProd HOppB HOppC.
destruct (prod_ar2 O E E' A B C HProd) as [HNC _].
destruct (opp_exists O E E' HNC E (col_trivial_2 O E)) as [ME HME].
apply (prod_assoc2 O E E' A B ME C MB MC);
  [assumption|apply opp_prod|apply opp_prod]; assumption.
Qed.

(** (- A) * (- B) = A * B. *)

Lemma prod_opp2 : forall O E E' A B C MA MB,
  Prod O E E' A B C -> Opp O E E' A MA -> Opp O E E' B MB ->
  Prod O E E' MA MB C.
Proof.
intros O E E' A B C MA MB HProd HOppA HOppB.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [_ [_ HC]]].
destruct (opp_exists O E E' HNC C HC) as [MC HMC].
apply prod_comm, (prod_opp_r O E E' MB A MC MA C);
  [apply prod_comm, (prod_opp_r O E E' A B C)
  |assumption
  |apply (opp_comm O E E' HNC)]; assumption.
Qed.

Lemma signeq__prod_pos : forall O E E' A B C,
  SignEq O E A B -> Prod O E E' A B C -> Ps O E C.
Proof.
intros O E E' A B C [[HPsA HPsB]|[HNgA HNgB]] HProd;
  [apply (prod_pos_pos O E E' A B); assumption|].
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB _]]].
destruct (opp_exists O E E' HNC A HA) as [MA HMA].
destruct (opp_exists O E E' HNC B HB) as [MB HMB].
apply (prod_pos_pos O E E' MA MB);
  [apply (opp_neg_pos O E E' A)
  |apply (opp_neg_pos O E E' B)
  |apply (prod_opp2 O E E' A B)]; assumption.
Qed.

Lemma pos_neg__prod_neg : forall O E E' A B C,
  Ps O E A -> Ng O E B -> Prod O E E' A B C -> Ng O E C.
Proof.
intros O E E' A B C HPs HNg HProd.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [_ [HB HC]]].
destruct (opp_exists O E E' HNC B HB) as [MB HMB].
destruct (opp_exists O E E' HNC C HC) as [MC HMC].
apply (opp_pos_neg O E E' MC); [|apply (opp_comm O E E' HNC), HMC].
apply (prod_pos_pos O E E' A MB);
  [|apply (opp_neg_pos O E E' B)|apply (prod_opp_r O E E' A B C)];
  assumption.
Qed.

Lemma sign_dec : forall O E A,
  collinear O E A -> O <> E -> A = O \/ Ps O E A \/ Ng O E A.
Proof.
intros O E A HA HOE.
destruct (eq_dec_points A O) as [|HAO]; [left; assumption|right].
apply col_pos_or_neg; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma not_signEq_prod_neg : forall O E E' A B C,
  A <> O -> B <> O -> ~ SignEq O E A B -> Prod O E E' A B C -> Ng O E C.
Proof.
intros O E E' A B C HAO HBO HNS HProd.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB _]]].
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (col_pos_or_neg O E A) as [HPsA|HNgA]; [auto..|];
  destruct (col_pos_or_neg O E B) as [HPsB|HNgB]; [auto..| |];
  try (exfalso; apply HNS; solve [left; split; assumption
                                 |right; split; assumption]).
- apply (pos_neg__prod_neg O E E' A B); assumption.
- apply (pos_neg__prod_neg O E E' B A); [..|apply prod_comm]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma prod_pos__signeq : forall O E E' A B C,
  A <> O -> B <> O -> Prod O E E' A B C -> Ps O E C -> SignEq O E A B.
Proof.
intros O E E' A B C HAO HBO HProd HPs.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB _]]].
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (col_pos_or_neg O E A) as [HPsA|HNgA]; [auto..|];
  destruct (col_pos_or_neg O E B) as [HPsB|HNgB]; [auto..| |];
  try solve [left; split; assumption|right; split; assumption];
  exfalso; apply (pos_not_neg O E C HPs).
- apply (pos_neg__prod_neg O E E' A B); assumption.
- apply (pos_neg__prod_neg O E E' B A); [..|apply prod_comm]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma prod_ng___not_signeq : forall O E E' A B C,
  A <> O -> B <> O -> Prod O E E' A B C -> Ng O E C -> ~ SignEq O E A B.
Proof.
intros O E E' A B C HAO HBO HProd HNg HSE.
apply (pos_not_neg O E C); [apply (signeq__prod_pos O E E' A B)|];
  assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ltp__diff_pos : forall O E E' A B D,
  LtP O E E' A B -> Diff O E E' B A D -> Ps O E D.
Proof.
intros O E E' A B D [D' [HDiff HPs]] HD.
rewrite (diff_uniqueness O E E' B A D D'); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma diff_pos__ltp : forall O E E' A B D,
  Diff O E E' B A D -> Ps O E D -> LtP O E E' A B.
Proof.
intros O E E' A B D HDiff HPs.
exists D; split; assumption.
Qed.

Lemma square_increase_rev : forall O E E' A B A2 B2,
  Ps O E A -> Ps O E B -> LtP O E E' A2 B2 ->
  Prod O E E' A A A2 -> Prod O E E' B B B2 ->
  LtP O E E' A B.
Proof.
intros O E E' A B A2 B2 HPsA HPsB HLt HA2 HB2.
destruct (prod_ar2 O E E' A A A2 HA2) as [HNC [HA _]].
destruct (prod_ar2 O E E' B B B2 HB2) as [_ [HB _]].
assert (HNeq := ltP_neq O E E' A2 B2 HLt).
destruct (col_2_le_or_ge O E E' A B HNC HA HB) as [[HLt'|HAB]|HLe];
  [assumption|subst B; exfalso; apply HNeq|exfalso; apply HNeq].
- apply (prod_uniqueness O E E' A A); assumption.
- apply (leP_asym O E E'); [left; assumption|].
  apply (square_increase O E E' B A); [repeat split; assumption|assumption..].
Qed.

(* Unused in GeoCoq. *)
Lemma ltp__ltps: forall O E E' A B, LtP O E E' A B -> LtPs O E E' A B.
Proof.
intros O E E' A B [D [HDiff HPs]].
exists D; split; [assumption|apply diff_sum, HDiff].
Qed.

(* Unused in GeoCoq. *)
Lemma ltps__ltp: forall O E E' A B, LtPs O E E' A B -> LtP O E E' A B.
Proof.
intros O E E' A B [D [HPs HSum]].
exists D; split; [apply sum_diff, HSum|assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma ltp__lep_neq : forall O E E' A B,
  LtP O E E' A B -> LeP O E E' A B /\ A <> B.
Proof.
intros O E E' A B HLt.
split; [left; assumption|apply (ltP_neq O E E'), HLt].
Qed.

Lemma lep_neq__ltp : forall O E E' A B,
  LeP O E E' A B /\ A <> B -> LtP O E E' A B.
Proof.
intros O E E' A B [[HLt|HAB] HNeq]; [assumption|contradiction].
Qed.

Lemma sum_preserves_ltp : forall O E E' A B C AC BC,
  LtP O E E' A B -> Sum O E E' A C AC -> Sum O E E' B C BC ->
  LtP O E E' AC BC.
Proof.
intros O E E' A B C AC BC HLt HSum1 HSum2.
apply lep_neq__ltp; split;
  [apply (compatibility_of_sum_with_order O E E' A B C); [left|..];
   assumption|].
intro; subst BC.
destruct (sum_ar2 O E E' A C AC HSum1) as [HNC _].
apply (ltP_neq O E E' A B HLt), (sum_uniquenessA O E E' HNC C A B AC);
  assumption.
Qed.

Lemma sum_preserves_ltp_rev : forall O E E' A B C AC BC,
  Sum O E E' A C AC -> Sum O E E' B C BC -> LtP O E E' AC BC ->
  LtP O E E' A B.
Proof.
intros O E E' A B C AC BC HSum1 HSum2 HLt.
destruct (sum_ar2 O E E' A C AC HSum1) as [HNC _].
destruct (sum_diff O E E' C A AC (sum_comm O E E' HNC A C AC HSum1))
  as [MC [HMC HSum3]].
destruct (sum_diff O E E' C B BC (sum_comm O E E' HNC B C BC HSum2))
  as [MC' [HMC' HSum4]].
rewrite <- (opp_uniqueness O E E' HNC C MC MC' HMC HMC') in HSum4.
apply (sum_preserves_ltp O E E' AC BC MC A B); assumption.
Qed.

Lemma sum_preserves_lep_rev : forall O E E' A B C AC BC,
  Sum O E E' A C AC -> Sum O E E' B C BC -> LeP O E E' AC BC ->
  LeP O E E' A B.
Proof.
intros O E E' A B C AC BC HSum1 HSum2 [HLt|HEq].
- left; apply (sum_preserves_ltp_rev O E E' A B C AC BC); assumption.
- subst BC; right.
  destruct (sum_ar2 O E E' A C AC HSum1) as [HNC _].
  apply (sum_uniquenessA O E E' HNC C A B AC); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma cong2_lea__le : forall A B C D E F : Tpoint,
  congruent A B D E -> congruent A C D F -> lessEqualAngles F D E C A B ->
  lessEqual E F B C.
Proof.
intros A B C D E F HCong1 HCong2 HLea.
destruct (conga_dec F D E C A B) as [HConga|HNConga].
- destruct (l11_49 F D E C A B HConga) as [HCong _]; [Cong|Cong|].
  exists C; split; [Between|Cong].
- apply lt__le, (t18_18 A B C D E F); [assumption|assumption|split; assumption].
Qed.

Lemma lea_out_lea : forall A B C D E F A' C' D' F',
  onRay B A A' -> onRay B C C' -> onRay E D D' -> onRay E F F' ->
  lessEqualAngles A B C D E F -> lessEqualAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HOut1 HOut2 HOut3 HOut4 [P [HIn HConga]].
exists P; split.
- apply (l11_25 P D E F D' F' P); try apply l6_6; auto.
  assert_diffs; finish.
- apply (l11_10 A B C D E P); try apply l6_6; auto.
  apply out_trivial; unfold congruentAngles in HConga; tauto.
Qed.

Lemma lta_out_lta : forall A B C D E F A' C' D' F',
  onRay B A A' -> onRay B C C' -> onRay E D D' -> onRay E F F' ->
  lessThanAngles A B C D E F -> lessThanAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HOut1 HOut2 HOut3 HOut4 [HLea HNConga].
split; [apply (lea_out_lea A B C D E F); assumption|].
intro HConga; apply HNConga, (l11_10 A' B C' D' E F'); assumption.
Qed.

(** Given a right angle A' B' C' and a triangle A B C, the right triangle
    with vertex B' and legs CA and CB has a hypotenuse S1 such that
    S1 * S1 = CA^2 + CB^2. *)

Lemma pyth_aux : forall O E E' A B C A' B' C' AC BC AC2 BC2 S2,
  O <> E -> ~ collinear O E E' -> C <> A -> C <> B ->
  rightAngle A' B' C' -> A' <> B' -> C' <> B' ->
  Length O E E' A C AC -> Length O E E' B C BC ->
  Prod O E E' AC AC AC2 -> Prod O E E' BC BC BC2 -> Sum O E E' AC2 BC2 S2 ->
  exists AA CC S1, onRay B' AA A' /\ onRay B' CC C' /\
    congruent B' AA C A /\ congruent B' CC C B /\
    Length O E E' AA CC S1 /\ Ps O E S1 /\ Prod O E E' S1 S1 S2.
Proof.
intros O E E' A B C A' B' C' AC BC AC2 BC2 S2 HOE HNC HCA HCB HPer HA'B' HC'B'
  HAC HBC HAC2 HBC2 HSum.
destruct (l6_11_existence B' C A A' HA'B' HCA) as [AA [HOut1 HCong1]].
destruct (l6_11_existence B' C B C' HC'B' HCB) as [CC [HOut2 HCong2]].
destruct (length_existence O E E' AA CC HNC) as [S1 HS1].
assert (HS1' : collinear O E S1) by (destruct HS1 as [_ [? _]]; assumption).
destruct (prod_exists O E E' HNC S1 S1 HS1' HS1') as [SS HSS].
assert (HAA : AA <> B') by (destruct HOut1 as [? _]; assumption).
assert (HPer' : rightAngle AA B' CC).
  {
  apply l8_2, (per_col CC B' A' AA); [auto| |apply out_col in HOut1; Col].
  apply l8_2, (per_col A' B' C' CC); [auto|assumption|].
  apply out_col in HOut2; Col.
  }
assert (HSum' : Sum O E E' AC2 BC2 SS)
  by (apply (pythagoras O E E' AA CC B' AC BC S1);
      [assumption..
      |apply (length_eq_cong_2 O E E' A C); [assumption|Cong]
      |apply (length_eq_cong_2 O E E' B C); [assumption|Cong]
      |assumption|assumption|assumption]).
rewrite (sum_uniqueness O E E' AC2 BC2 S2 SS HSum HSum').
exists AA, CC, S1.
split; [assumption|split; [assumption|split; [Cong|split; [Cong|]]]].
split; [assumption|split; [|assumption]].
apply (length_Ps O E E' AA CC); [|assumption].
intro; subst S1; assert (HAACC := length_id_1 O E E' AA CC HS1).
subst CC; apply HAA, l8_8, HPer'.
Qed.

Lemma pythagoras_obtuse : forall O E E' A B C AC BC AB AC2 BC2 AB2 S2,
  O <> E -> obtuse A C B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' B C BC ->
  Prod O E E' AC AC AC2 -> Prod O E E' BC BC BC2 -> Prod O E E' AB AB AB2 ->
  Sum  O E E' AC2 BC2 S2 -> LtP O E E' S2 AB2.
Proof.
intros O E E' A B C AC BC AB AC2 BC2 AB2 S2 HOE [A' [B' [C' [HPer HLta]]]]
  HAB HAC HBC HAC2 HBC2 HAB2 HSum.
destruct (lta_distincts A' B' C' A C B HLta)
  as [HA'B' [HC'B' [HAC' [HBC' _]]]].
destruct (prod_ar2 O E E' AB AB AB2 HAB2) as [HNC [HAB' _]].
destruct (pyth_aux O E E' A B C A' B' C' AC BC AC2 BC2 S2)
  as [AA [CC [S1 [HOut1 [HOut2 [HC1 [HC2 [HS1 [HPs HS1S2]]]]]]]]];
  [auto..|].
assert (HLt : lessThan AA CC A B)
  by (apply (t18_18 C A B B' AA CC); [Cong|Cong|];
      apply lta_comm, (lta_out_lta A' B' C' A C B);
      [apply l6_6|apply l6_6|apply out_trivial|apply out_trivial|]; auto).
assert (HLtP := lt_to_ltp O E E' AA CC S1 A B AB HS1 HAB HLt).
apply (square_increase_strict O E E' S1 AB S2 AB2);
  [|assumption| |assumption..].
- repeat split;
    [assumption|destruct HS1 as [_ [? _]]|assumption|destruct HS1 as [_ [? _]]];
    assumption.
- apply (length_Ps O E E' A B); [|assumption].
  intro; subst AB; apply (pos_not_neg O E S1 HPs), (ltP_neg O E E'), HLtP.
Qed.

Lemma pythagoras_obtuse_or_per : forall O E E' A B C AC BC AB AC2 BC2 AB2 S2,
  O <> E -> obtuse A C B \/ rightAngle A C B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' B C BC ->
  Prod O E E' AC AC AC2 -> Prod O E E' BC BC BC2 -> Prod O E E' AB AB AB2 ->
  Sum  O E E' AC2 BC2 S2 -> LeP O E E' S2 AB2.
Proof.
intros O E E' A B C AC BC AB AC2 BC2 AB2 S2 HOE [HObt|HPer]
  HAB HAC HBC HAC2 HBC2 HAB2 HSum.
- left; apply (pythagoras_obtuse O E E' A B C AC BC AB AC2 BC2 AB2 S2);
    assumption.
- right; apply (sum_uniqueness O E E' AC2 BC2); [assumption|].
  apply (pythagoras O E E' A B C AC BC AB); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma pythagoras_acute : forall O E E' A B C AC BC AB AC2 BC2 AB2 S2,
  O <> E -> acute A C B ->
  Length O E E' A B AB -> Length O E E' A C AC -> Length O E E' B C BC ->
  Prod O E E' AC AC AC2 -> Prod O E E' BC BC BC2 -> Prod O E E' AB AB AB2 ->
  Sum  O E E' AC2 BC2 S2 -> LtP O E E' AB2 S2.
Proof.
intros O E E' A B C AC BC AB AC2 BC2 AB2 S2 HOE [A' [B' [C' [HPer HLta]]]]
  HAB HAC HBC HAC2 HBC2 HAB2 HSum.
destruct (lta_distincts A C B A' B' C' HLta)
  as [HAC' [HBC' [HA'B' [HC'B' _]]]].
destruct (prod_ar2 O E E' AB AB AB2 HAB2) as [HNC [HAB' _]].
destruct (pyth_aux O E E' A B C A' B' C' AC BC AC2 BC2 S2)
  as [AA [CC [S1 [HOut1 [HOut2 [HC1 [HC2 [HS1 [HPs HS1S2]]]]]]]]];
  [auto..|].
destruct (prod_ar2 O E E' S1 S1 S2 HS1S2) as [_ [HS1' [_ HS2]]].
destruct (eq_dec_points A B) as [|HAB0].
- subst B.
  assert (HABO : AB = O)
    by (apply (length_uniqueness O E E' A A); [|apply length_id_2];
        assumption).
  subst AB; rewrite (prod_O_l_eq O E E' O AB2 HAB2).
  exists S2; split; [apply diff_A_O; assumption|].
  apply (signeq__prod_pos O E E' S1 S1); [left; split|]; assumption.
- assert (HLt : lessThan A B AA CC)
    by (apply (t18_18 B' AA CC C A B); [Cong|Cong|];
        apply lta_comm, (lta_out_lta A C B A' B' C');
        [apply out_trivial|apply out_trivial|apply l6_6|apply l6_6|]; auto).
  assert (HLtP := lt_to_ltp O E E' A B AB AA CC S1 HAB HS1 HLt).
  apply (square_increase_strict O E E' AB S1 AB2 S2); [| |assumption..].
  + repeat split; assumption.
  + apply (length_Ps O E E' A B); [|assumption].
    intro; subst AB; apply HAB0, (length_id_1 O E E'), HAB.
Qed.

Lemma pyth_context : forall O E E' A B C : Tpoint,
  ~ collinear O E E' ->
  exists AB BC AC AB2 BC2 AC2 SS,
    collinear O E AB /\ collinear O E BC /\ collinear O E AC /\
    collinear O E AB2 /\ collinear O E BC2 /\ collinear O E AC2 /\
    Length O E E' A B AB /\ Length O E E' B C BC /\ Length O E E' A C AC /\
    Prod O E E' AB AB AB2 /\ Prod O E E' BC BC BC2 /\ Prod O E E' AC AC AC2 /\
    Sum O E E' AB2 BC2 SS .
Proof.
intros O E E' A B C HNC.
destruct (length_existence O E E' A B HNC) as [AB HAB].
destruct (length_existence O E E' B C HNC) as [BC HBC].
destruct (length_existence O E E' A C HNC) as [AC HAC].
assert (HAB' : collinear O E AB) by (destruct HAB as [_ [? _]]; assumption).
assert (HBC' : collinear O E BC) by (destruct HBC as [_ [? _]]; assumption).
assert (HAC' : collinear O E AC) by (destruct HAC as [_ [? _]]; assumption).
destruct (prod_exists O E E' HNC AB AB HAB' HAB') as [AB2 HAB2].
destruct (prod_exists O E E' HNC BC BC HBC' HBC') as [BC2 HBC2].
destruct (prod_exists O E E' HNC AC AC HAC' HAC') as [AC2 HAC2].
destruct (prod_ar2 O E E' AB AB AB2 HAB2) as [_ [_ [_ HAB2']]].
destruct (prod_ar2 O E E' BC BC BC2 HBC2) as [_ [_ [_ HBC2']]].
destruct (prod_ar2 O E E' AC AC AC2 HAC2) as [_ [_ [_ HAC2']]].
destruct (sum_exists O E E' HNC AB2 BC2 HAB2' HBC2') as [SS HSS].
exists AB, BC, AC, AB2, BC2, AC2, SS.
repeat (split; [assumption|]); assumption.
Qed.

Lemma length_pos_or_null : forall O E E' A B AB,
  Length O E E' A B AB -> Ps O E AB \/ A = B.
Proof.
intros O E E' A B AB HL.
destruct (eq_dec_points A B) as [|HAB]; [right; assumption|left].
apply (length_Ps O E E' A B); [|assumption].
intro; subst AB; apply HAB, (length_id_1 O E E'), HL.
Qed.

Lemma not_neg_pos : forall O E A,
  E <> O -> collinear O E A -> ~ Ng O E A -> Ps O E A \/ A = O.
Proof.
intros O E A HEO HA HNNg.
destruct (eq_dec_points A O) as [|HAO]; [right; assumption|left].
destruct (col_pos_or_neg O E A) as [|HNg]; [auto..|assumption|contradiction].
Qed.

Lemma sum_pos_null : forall O E E' A B,
  ~ Ng O E A -> ~ Ng O E B -> Sum O E E' A B O -> A = O /\ B = O.
Proof.
intros O E E' A B HNA HNB HSum.
destruct (sum_ar2 O E E' A B O HSum) as [HNC [HA [HB _]]].
assert (HEO : E <> O) by (intro; subst; apply HNC; Col).
destruct (not_neg_pos O E A HEO HA HNA) as [HPsA|HAO];
  destruct (not_neg_pos O E B HEO HB HNB) as [HPsB|HBO].
- exfalso; apply (O_not_positive O E), (sum_pos_pos O E E' A B); assumption.
- subst B; split; [apply (sum_A_O_eq O E E' HNC), HSum|reflexivity].
- subst A; split; [reflexivity|apply (sum_O_B_eq O E E' HNC), HSum].
- split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma length_not_neg : forall O E E' A B AB,
  Length O E E' A B AB -> ~ Ng O E AB.
Proof.
intros O E E' A B AB HL HNg.
destruct (length_pos_or_null O E E' A B AB HL) as [HPs|HAB];
  [apply (pos_not_neg O E AB); assumption|].
subst B; destruct HNg as [HABO _]; apply HABO.
destruct HL as [_ [_ [_ HCong]]]; symmetry; apply cong_identity with A, HCong.
Qed.

Lemma signEq_refl : forall O E A,
  O <> E -> collinear O E A -> A = O \/ SignEq O E A A.
Proof.
intros O E A HOE HA.
destruct (sign_dec O E A HA HOE) as [|[HPs|HNg]];
  [left; assumption|right; left|right; right]; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma square_not_neg : forall O E E' A A2, Prod O E E' A A A2 -> ~ Ng O E A2.
Proof.
intros O E E' A A2 HProd HNg.
destruct (prod_ar2 O E E' A A A2 HProd) as [HNC [HA _]].
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
destruct (signEq_refl O E A HOE HA) as [|HSE].
- subst A; destruct HNg as [HA2O _].
  apply HA2O, (prod_O_l_eq O E E' O), HProd.
- apply (pos_not_neg O E A2); [apply (signeq__prod_pos O E E' A A)|];
    assumption.
Qed.

Lemma root_uniqueness : forall O E E' A B C,
  ~ Ng O E A -> ~ Ng O E B -> Prod O E E' A A C -> Prod O E E' B B C -> A = B.
Proof.
intros O E E' A B C HNA HNB HA HB.
destruct (prod_ar2 O E E' A A C HA) as [HNC [HA' [_ HC]]].
destruct (prod_ar2 O E E' B B C HB) as [_ [HB' _]].
destruct (sum_exists O E E' HNC A B HA' HB') as [ApB HApB].
destruct (diff_exists O E E' A B HNC HA' HB') as [AmB HAmB].
destruct (sum_ar2 O E E' A B ApB HApB) as [_ [_ [_ HApB']]].
destruct (diff_ar2 O E E' A B AmB HAmB) as [_ [_ [_ HAmB']]].
destruct (prod_exists O E E' HNC ApB AmB HApB' HAmB') as [P HP].
assert (HPO : O = P)
  by (apply (diff_of_squares O E E' A B C C O ApB AmB P);
      [assumption|assumption|apply diff_null|..]; assumption).
subst P; destruct (prod_null O E E' ApB AmB HP) as [|].
- subst ApB.
  destruct (sum_pos_null O E E' A B HNA HNB HApB) as [HAO HBO].
  rewrite HAO, HBO; reflexivity.
- subst AmB; apply (diff_null_eq O E E'), HAmB.
Qed.

Lemma inter_tangent_circle : forall P Q O M,
  P <> Q -> congruent P O Q O -> collinear P O Q ->
  lessEqual P M P O -> lessEqual Q M Q O -> M = O.
Proof.
intros P Q O M HPQ HCong HCol HLe1 HLe2.
destruct (l7_20 O P Q) as [|[HBet HCong']]; [Col|Cong|contradiction|].
assert (HLe3 : lessEqual P M O P) by (apply (l5_6 P M P O); Cong).
assert (HLe4 : lessEqual Q M O Q) by (apply (l5_6 Q M Q O); Cong).
destruct HLe3 as [A [HA1 HA2]], HLe4 as [B [HB1 HB2]].
assert (HBet' : betweenNonStrict A O B) by eBetween.
assert (HLe5 : lessEqual P Q A B)
  by (apply (triangle_inequality_2 P M Q A O B); Cong).
assert (HLe6 : lessEqual A B P Q).
  {
  apply (bet2_le2__le O O P Q A B); Between.
  - exists A; split; [Between|Cong].
  - exists B; split; [Between|Cong].
  }
destruct (bet_cong_eq P A B Q) as [HBQ HPA];
  [eBetween|eBetween|apply le_anti_symmetry; assumption|].
subst A B; symmetry; apply (l4_18 P Q O M); Cong; Col.
Qed.

Lemma inter_circle_obtuse : forall P Q A T M,
  congruent P A Q A -> lessEqual P M P A -> lessEqual Q M Q A ->
  Projp A T P Q ->
  obtuse P T M \/ rightAngle P T M ->
  lessEqual T M T A.
Proof.
intros P Q A T M HCong HLe1 HLe2 HPj HE.
assert(HH := lower_dim).
set(O := PA) in *; set(E := PB) in *; set(E' := PC) in *.
assert(HD :~ collinear O E E')
  by (intro HC; apply HH; unfold collinear in HC; easy).
clear HH; destruct (eq_dec_points P T) as [|HPT]; [treat_equalities; easy|].
destruct HPj as [HPQ [[HC HPerp]|[HC HPerp]]];
[|assert(M = A); [apply (inter_tangent_circle P Q A M); Col|
                  subst M; apply le_reflexivity]].
assert (HOE : O <> E) by (assert_diffs; easy).
assert (HAT : A <> T) by (apply perp_distinct in HPerp; tauto).
assert(HPer : rightAngle P T A)
  by (apply (perp_col _ _ _ _ T) in HPerp; [Perp|easy..]).
destruct (pyth_context O E E' P T A HD)
  as [PT  [TA [AP [PT2  [TA2 [AP2 [SS  HSS1]]]]]]].
destruct (pyth_context O E E' P T M HD)
  as [PT' [TM [PM [PT2' [TM2 [PM2 [SS' HSS2]]]]]]].
assert(PT = PT')
  by (spliter; apply (length_uniqueness O E E' P T); easy).
subst PT'; assert (PT2 = PT2')
  by (apply (prod_uniqueness O E E' PT PT); easy).
subst PT2'; assert(Pyth : Sum O E E' PT2 TA2 AP2).
  {
  spliter; apply (pythagoras O E E' P A T PT TA AP PT2 TA2 AP2 HOE);
  [..|apply length_sym| | |]; easy.
  }
assert(SS = AP2)
  by (apply(sum_uniqueness O E E' PT2 TA2); easy).
subst SS; assert(Pyth1 : LeP O E E' SS' PM2).
  {
  spliter.
  apply (pythagoras_obtuse_or_per O E E' P M T PT TM PM PT2 TM2 PM2 SS');
  [..|apply length_sym| | | |]; easy.
  }
destruct (eq_dec_points T M) as [|HTM]; [treat_equalities; apply le_trivial|].
assert (HI : P = M -> lessEqual T M T A).
  {
  intro H; subst M.
  assert(HH := length_id_2 O E E' P HOE).
  assert(PM = O)
    by (apply (length_uniqueness O E E' P P); easy).
  subst PM; assert (PM2 = O)
    by (apply(prod_O_l_eq O E E' O); easy).
  subst PM2; assert (HPs : Ps O E SS').
    {
    apply(sum_pos_pos O E E' PT2 TM2 SS'); [..|easy].
    - apply (square_pos O E E' PT); [|easy].
      intro H; subst PT; assert (HF : P <> T) by easy.
      apply HF, (cong_identity P T O), (length_cong O E E'); easy.
    - apply (square_pos O E E' TM); [|easy].
      intro H; subst TM; assert (HF : T <> P) by auto.
      apply HF, (cong_identity T P O), (length_cong O E E'); easy.
    }
  destruct Pyth1 as [HLtP|]; [|subst SS'; destruct HPs; easy].
  apply ltP_neg in HLtP; apply pos_not_neg in HPs; easy.
  }
destruct (eq_dec_points P M) as [HPM|HPM]; [exact (HI HPM)|clear HI].
assert (HLeP1 : LeP O E E' PM AP)
  by (apply(length_leP_le_2 O E E' P M P A PM AP); easy).
assert (HLeP2 : LeP O E E' PM2 AP2).
  {
  apply(square_increase O E E' PM AP); [easy| | |spliter; easy..].
  - destruct HSS2 as [_ [_ [_ [_ [_ [_ [_ [_ [HL _]]]]]]]]].
    apply length_pos_or_null in HL; destruct HL as [|]; [easy|].
    treat_equalities; easy.
  - destruct HSS1 as [_ [_ [_ [_ [_ [_ [_ [_ [HL _]]]]]]]]].
    apply length_pos_or_null in HL; destruct HL as [|]; [easy|].
    treat_equalities; easy.
  }
assert (HLe3 : LeP O E E' SS' AP2)
  by (apply (leP_trans O E E' SS' PM2 AP2); easy).
assert (HLe4 : LeP O E E' TM2 TA2).
  {
  apply(sum_preserves_lep_rev O E E' TM2 TA2 PT2 SS' AP2);
  [apply sum_comm; easy..|easy].
  }
assert (HPs1 : Ps O E TM).
  {
  destruct HSS2 as [_ [_ [_ [_ [_ [_ [_ [HL _]]]]]]]].
  apply length_pos_or_null in HL; destruct HL as [|]; [easy|].
  treat_equalities; easy.
  }
assert (HPs2 : Ps O E TA).
  {
  destruct HSS1 as [_ [_ [_ [_ [_ [_ [_ [HL _]]]]]]]].
  apply length_pos_or_null in HL; destruct HL as [|]; [easy|].
  treat_equalities; easy.
  }
cut (LeP O E E' TM TA);
  [intro; apply (length_leP_le_1 O E E' T M T A TM TA); easy|].
destruct (eq_dec_points TM TA) as [|HTMTA]; [treat_equalities; apply leP_refl|].
apply ltp_to_lep, (square_increase_rev O E E' TM TA TM2 TA2);
  [easy|easy| |easy..].
apply(lep_neq__ltp O E E'); split; [easy|].
intro H; apply HTMTA; subst TM2.
apply pos_not_neg in HPs1; apply pos_not_neg in HPs2.
apply (root_uniqueness O E E' TM TA TA2); easy.
Qed.

(* Unused in GeoCoq. *)
Lemma inter_circle_per : forall P Q A T M,
  congruent P A Q A -> lessEqual P M P A -> lessEqual Q M Q A ->
  Projp A T P Q -> rightAngle P T M ->
  lessEqual T M T A.
Proof.
intros P Q A T M HCong HLe1 HLe2 HPj HPer.
apply (inter_circle_obtuse P Q A T M); [assumption..|right; assumption].
Qed.

Lemma circle_projp_between : forall P Q A T,
  congruent P A Q A -> Projp A T P Q -> betweenNonStrict P T Q.
Proof.
intros P Q A T HCong [HPQ [[HCol HPerp]|[HCol HAT]]].
- destruct (eq_dec_points P T) as [|HPT]; [subst T; Between|].
  assert (HPer : rightAngle A T P).
    {
    apply (perp_col _ _ _ _ T) in HPerp; [|assumption|Col].
    apply l8_2, perp_in_per, perp_in_comm, perp_perp_in, perp_left_comm, HPerp.
    }
  destruct (midpoint_existence P Q) as [T' HT'].
  assert (HPer' : rightAngle A T' P) by (exists Q; split; Cong).
  destruct (col_per2_cases A T' P Q T) as [HT'T|HNC];
    [intro; subst T'; apply HPQ, is_midpoint_id, HT'|auto|assumption
    |apply midpoint_col in HT'; Col|assumption|assumption| |].
  + subst T'; apply midpoint_bet, HT'.
  + exfalso; apply HNC; Col.
- subst T.
  destruct (l7_20 A P Q) as [|HM]; [Col|Cong|contradiction|].
  apply midpoint_bet, HM.
Qed.

(* Unused in GeoCoq. *)
Lemma inter_circle : forall P Q A T M,
  congruent P A Q A -> lessEqual P M P A -> lessEqual Q M Q A ->
  Projp A T P Q -> lessEqual T M T A.
Proof.
intros P Q A T M HCong HLe1 HLe2 HPj.
assert (HBet := circle_projp_between P Q A T HCong HPj).
destruct (eq_dec_points T M) as [|HTM]; [subst M; apply le_trivial|].
destruct (eq_dec_points P T) as [|HPT]; [treat_equalities; assumption|].
destruct (eq_dec_points Q T) as [|HQT]; [treat_equalities; assumption|].
destruct (angle_partition P T M) as [HAcute|[HPer|HObt]].
- apply (inter_circle_obtuse Q P); [Cong|assumption|assumption| |].
  + destruct HPj as [HPQ [[HCol HPerp]|[HCol HAT]]];
      (split; [auto|]);
      [left; split; [Col|Perp]|right; split; [Col|assumption]].
  + left; apply (acute_bet__obtuse P T M Q); assumption.
- apply (inter_circle_obtuse P Q); [assumption..|right; assumption].
- apply (inter_circle_obtuse P Q); [assumption..|left; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma projp_lt : forall P Q A T,
  congruent P A Q A -> Projp A T P Q -> lessThan T A P A.
Proof.
intros P Q A T HCong [HPQ [[HCol HPerp]|[HCol HAT]]].
- assert (HAT : A <> T) by (apply perp_distinct in HPerp; tauto).
  destruct (eq_dec_points P T) as [|HPT].
  + subst T; exfalso.
    destruct (per_lt Q P A) as [_ [_ HNCong]]; [auto|auto|Perp|].
    apply HNCong; Cong.
  + assert (HPer : rightAngle P T A)
      by (apply (perp_col _ _ _ _ T) in HPerp; [Perp|auto|Col]).
    destruct (per_lt P T A) as [_ HLt]; [auto|auto|assumption|].
    apply lt_left_comm, HLt.
- subst T; apply lt1123; intro; subst P.
  apply HPQ, eq_sym, (cong_reverse_identity A); Cong.
Qed.

End T15.