Require Export GeoCoq.Main.Tarski_dev.Ch14_sum.

Section T14_prod.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma prod_ar2 : forall O E E' A B C, Prod O E E' A B C -> Ar2 O E E' A B C.
Proof.
intros O E E' A B C [HAr2 _]; exact HAr2.
Qed.

(** On a grid, the projection on OE' along EE' of a point X of OE is O if
    and only if X is O. *)

Lemma grid_pj_O_iff : forall O E E' X X',
  ~ collinear O E E' -> collinear O E X -> collinear O E' X' ->
  Pj E E' X X' -> (X = O <-> X' = O).
Proof.
intros O E E' X X' HNC HX HX' HPj.
destruct (grid_not_par O E E' HNC) as [HNP1 [_ [HNP3 [HOE [HOE' _]]]]].
split; intro; subst.
- symmetry; apply (pj_col2__eq E E' O E'); Col.
  intro; apply HNP3; Par.
- apply (pj_col2__eq E E' O E); Col.
  intro; apply HNP1; Par.
Qed.

Lemma grid_pj_par : forall O E E' X X',
  ~ collinear O E E' -> collinear O E X -> collinear O E' X' ->
  Pj E E' X X' -> X <> O -> parallel E E' X X' /\ X' <> O.
Proof.
intros O E E' X X' HNC HX HX' HPj HXO.
assert (HX'O : X' <> O)
  by (intro; apply HXO, (grid_pj_O_iff O E E' X X'); assumption).
split; [|assumption].
destruct HPj as [HPar|]; [assumption|subst X'].
exfalso; apply HXO, (l6_21 O E E' O); Col.
intro; subst; apply HNC; Col.
Qed.

Lemma grid_col_npar : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> ~ parallel E' A O E.
Proof.
intros O E E' A HNC HA HPar.
destruct (par_distincts E' A O E HPar) as [_ [HE'A _]].
destruct (not_strict_par E' A O E A HPar) as [HC1 HC2]; Col.
apply HNC; ColR.
Qed.

Lemma project_pj : forall P P' A B X Y, Proj P P' A B X Y -> Pj X Y P P'.
Proof.
intros P P' A B X Y [_ [_ [_ [_ [HPar|]]]]]; [left; Par|right; assumption].
Qed.

Lemma prod_to_prodp : forall O E E' A B C,
  Prod O E E' A B C -> Prodp O E E' A B C.
Proof.
intros O E E' A B C [[HNC [HA [HB HC]]] [B' [HPj1 [HB' HPj2]]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE _]]]].
split; [assumption|split; [assumption|exists B'; split]].
- apply axisTransfer_char; [|split]; assumption.
- apply pj_col_project;
    [assumption
    |intro; subst; apply HNC; Col
    |Col
    |intro; apply (grid_col_npar O E E' A HNC HA); Par
    |apply pj_left_comm, HPj2].
Qed.

(* Unused in GeoCoq. *)
Lemma prodp_to_prod : forall O E E' A B C,
  Prodp O E E' A B C -> Prod O E E' A B C.
Proof.
intros O E E' A B C [HA [HB [B' [HP1 HP2]]]].
assert (HNC : ~ collinear O E E').
  {
  destruct HP1 as [HOE' [HEE' [HNPar _]]].
  intro; apply HNPar; right; repeat split; Col.
  }
apply axisTransfer_char in HP1; [destruct HP1 as [HPj1 HB']|assumption].
destruct HP2 as [_ [_ [_ [HC HPj2]]]].
split; [repeat split; assumption|exists B'; repeat split; [assumption..|]].
destruct HPj2 as [HPar|]; [left; Par|right; assumption].
Qed.

Lemma prod_uniqueness : forall O E E' A B C1 C2,
  Prod O E E' A B C1 ->
  Prod O E E' A B C2 ->
  C1 = C2.
Proof.
intros O E E' A B C1 C2 [[HNC [HA [HB HC1]]] [B1 [HPj1 [HB1 HPj2]]]]
  [[_ [_ [_ HC2]]] [B2 [HPj3 [HB2 HPj4]]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE _]]]].
assert (HB12 : B1 = B2) by (apply (pj_uniqueness O E E' B); assumption).
subst B2; apply (pj_col2__eq E' A O E);
  [assumption|apply (grid_col_npar O E E' A HNC HA)|assumption..|].
apply pj_trans with B1; [apply pj_right_comm|]; assumption.
Qed.

Section Grid.

Variable O E E' : Tpoint.

Variable grid_ok : ~ collinear O E E'.

Lemma prod_exists : forall A B,
  collinear O E A -> collinear O E B ->
  exists C, Prod O E E' A B C.
Proof.
intros A B HA HB.
destruct (grid_not_par O E E' grid_ok) as [_ [_ [_ [HOE _]]]].
destruct (axisTransfer_existence O E E' B grid_ok) as [B' [HB'1 _]].
apply axisTransfer_char in HB'1; [destruct HB'1 as [HPj1 HB']|exact grid_ok].
destruct (project_existence B' O E E' A) as [C [HC _]];
  [intro; subst; apply grid_ok; Col
  |assumption
  |apply grid_col_npar; assumption
  |].
exists C; split; [repeat split; [exact grid_ok|assumption|assumption|]|].
- destruct HC as [_ [_ [_ [HC _]]]]; Col.
- exists B'; repeat split; [assumption..|apply (project_pj B' C O E), HC].
Qed.

End Grid.

(** Lemma 14.17 *)
Lemma prod_0_l : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> Prod O E E' O A O.
Proof.
intros O E E' A HNC HA.
destruct (axisTransfer_existence O E E' A HNC) as [A' [HA'1 _]].
apply axisTransfer_char in HA'1; [destruct HA'1 as [HPj HA']|assumption].
split; [repeat split; Col|exists A'; repeat split; [assumption..|]].
destruct (eq_dec_points A' O) as [|HA'O]; [right; assumption|left].
right; repeat split; Col.
intro; subst; apply HNC; Col.
Qed.

Lemma prod_0_r : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> Prod O E E' A O O.
Proof.
intros O E E' A HNC HA.
split; [repeat split; Col|exists O; repeat split; [apply pj_trivial|Col|]].
apply pj_trivial.
Qed.

Lemma prod_O_l_eq : forall O E E' B C, Prod O E E' O B C -> C = O.
Proof.
intros O E E' B C HProd.
destruct (prod_ar2 O E E' O B C HProd) as [HNC [_ [HB _]]].
apply (prod_uniqueness O E E' O B); [|apply prod_0_l]; assumption.
Qed.

Lemma prod_O_r_eq : forall O E E' A C, Prod O E E' A O C -> C = O.
Proof.
intros O E E' A C HProd.
destruct (prod_ar2 O E E' A O C HProd) as [HNC [HA _]].
apply (prod_uniqueness O E E' A O); [|apply prod_0_r]; assumption.
Qed.

(** Lemma 14.18 *)
Lemma prod_1_l : forall O E E' A,
  ~ collinear O E E' -> collinear O E A ->  Prod O E E' E A A.
Proof.
intros O E E' A HNC HA.
destruct (axisTransfer_existence O E E' A HNC) as [A' [HA'1 _]].
apply axisTransfer_char in HA'1; [destruct HA'1 as [HPj HA']|assumption].
split; [repeat split; Col|exists A'; repeat split; [assumption..|]].
apply pj_comm, HPj.
Qed.

Lemma prod_1_r : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> Prod O E E' A E A.
Proof.
intros O E E' A HNC HA.
split; [repeat split; Col|exists E'; repeat split; [left| |left]];
  [apply par_reflexivity|Col|apply par_reflexivity];
  intro; subst; apply HNC; Col.
Qed.

(** Lemma 14.19 *)
Lemma inv_exists : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> A <> O ->
  exists IA, Prod O E E' IA A E.
Proof.
intros O E E' A HNC HA HAO.
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE [HOE' _]]]]].
destruct (axisTransfer_existence O E E' A HNC) as [A' [HA'1 _]].
apply axisTransfer_char in HA'1; [destruct HA'1 as [HPj HA']|assumption].
assert (HA'O : A' <> O)
  by (intro; apply HAO, (grid_pj_O_iff O E E' A A'); assumption).
assert (HNC' : ~ collinear O E A')
  by (intro; apply HA'O, (l6_21 O E E' O); Col).
destruct (project_existence E' O E A' E) as [IA [HIA _]];
  [intro; subst; Col
  |assumption
  |intro HPar; apply HNC';
   assert (HC : collinear E A' O) by (apply par_id; Par); Col
  |].
destruct HIA as [_ [_ [_ [HIA HPj']]]].
exists IA; split; [repeat split; Col|exists A'; repeat split; [assumption..|]].
destruct HPj' as [HPar|]; [left; Par|subst; contradiction].
Qed.

Lemma prod_null : forall O E E' A B, Prod O E E' A B O -> A = O \/ B = O.
Proof.
intros O E E' A B [[HNC [HA [HB _]]] [B' [HPj1 [HB' HPj2]]]].
destruct (eq_dec_points B O) as [|HBO]; [right; assumption|left].
assert (HB'O : B' <> O)
  by (intro; apply HBO, (grid_pj_O_iff O E E' B B'); assumption).
destruct HPj2 as [HPar|]; [|contradiction].
destruct (not_strict_par E' A B' O E') as [_ HC]; Col.
apply (l6_21 O E E' O); Col.
intro; subst; apply HNC; Col.
Qed.

(** A product of points distinct from O is not degenerate. *)

Lemma prod_nd : forall O E E' A B C,
  Prod O E E' A B C -> A <> O -> B <> O ->
  C <> O /\ exists B', parallel E E' B B' /\ collinear O E' B' /\ B' <> O /\
                       parallel E' A B' C.
Proof.
intros O E E' A B C HProd HAO HBO.
assert (HCO : C <> O)
  by (intro; subst C; destruct (prod_null O E E' A B HProd); contradiction).
destruct HProd as [[HNC [HA [HB HC]]] [B' [HPj1 [HB' HPj2]]]].
destruct (grid_pj_par O E E' B B' HNC HB HB' HPj1 HBO) as [HPar1 HB'O].
split; [assumption|exists B'; repeat split; [assumption..|]].
destruct HPj2 as [HPar2|]; [assumption|subst B'].
exfalso; apply HCO, (l6_21 O E E' O); Col.
intro; subst; apply HNC; Col.
Qed.

(** Lemma 14.20 *)
(** The choice of E' does not affect product *)
Lemma prod_y_axis_change : forall O E E' E'' A B C,
  Prod O E E' A B C -> ~ collinear O E E'' -> Prod O E E'' A B C.
Proof.
intros O E E' E'' A B C HProd HNC''.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB HC]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE [HOE' HEE']]]]].
destruct (grid_not_par O E E'' HNC'') as [_ [_ [_ [_ [HOE'' HEE'']]]]].
assert (HL1 : forall P, collinear O E P -> collinear O E' P -> P = O)
  by (intros; apply (l6_21 O E E' O); Col).
assert (HL2 : forall P, collinear O E P -> collinear O E'' P -> P = O)
  by (intros; apply (l6_21 O E E'' O); Col).
destruct (eq_dec_points B O) as [|HBO];
  [subst B; rewrite (prod_O_r_eq O E E' A C HProd); apply prod_0_r; Col|].
destruct (eq_dec_points A O) as [|HAO];
  [subst A; rewrite (prod_O_l_eq O E E' B C HProd); apply prod_0_l; Col|].
destruct (prod_nd O E E' A B C HProd HAO HBO)
  as [HCO [B' [HPar1 [HB' [HB'O HPar3]]]]].
destruct (axisTransfer_existence O E E'' B HNC'') as [B'' [HB''1 _]].
apply axisTransfer_char in HB''1; [destruct HB''1 as [HPj HB'']|assumption].
destruct (grid_pj_par O E E'' B B'' HNC'' HB HB'' HPj HBO)
  as [HPar2 HB''O].
split; [repeat split; assumption|].
exists B''; repeat split; [left; Par|Col|left].
destruct (col_dec O E' E'') as [HCol|HNCol].
- apply par_comm, (l13_19 E E' A E'' B B' C B'' O); Col; ColR.
- destruct (eq_dec_points B E) as [|HBE].
  + subst B.
    assert (HCA : C = A)
      by (apply (prod_uniqueness O E E' A E); [|apply prod_1_r]; assumption).
    assert (HB''E'' : B'' = E'').
      {
      assert (HC1 : collinear E E'' B'') by (apply par_id; Par).
      apply (l6_21 O E'' E E''); Col.
      }
    subst; apply par_reflexivity; intro; subst; apply HNC''; Col.
  + assert (HB'E' : B' <> E').
      {
      intro; subst B'.
      assert (HC1 : collinear E' E B) by (apply par_id; Par).
      apply HBE, (l6_21 O E E' E); Col.
      }
    assert (HB'B'' : B' <> B'')
      by (intro; subst B''; apply HB'O, (l6_21 O E' E'' O); Col).
    assert (HE'E'' : E' <> E'') by (intro; subst; apply HNCol; Col).
    assert (HPar4 : parallel E' E'' B' B'').
      {
      destruct (col_dec E E' E'') as [HCol'|HNCol'].
      - apply par_col4__par with E E' B B'; Col.
        apply par_id, par_trans with E E'; [|apply par_trans with E E'']; Par.
        assert_diffs; right; repeat split; Col.
      - apply l13_15 with E B O; Col; [apply all_coplanar| |];
          apply par_not_col_strict with B; Col; intro; apply HBE;
          solve [apply (l6_21 O E E' E); Col|apply (l6_21 O E E'' E); Col].
      }
    destruct (col_dec E' E'' A) as [HCol'|HNCol'].
    * assert (HB''C : B'' <> C) by (intro; subst; apply HCO, HL2; Col).
      apply par_col4__par with E' A B' C; Col; [intro; subst; Col|].
      apply par2__col with E' E''; Par.
      apply par_symmetry, par_col4__par with E' A B' C; Col.
      intro; subst; apply HCO, HL1; Col.
    * apply l13_15 with E' B' O; Col; try apply all_coplanar; try ColR;
        apply par_not_col_strict with B'; Col; intro;
        first [apply HNCol; ColR|apply HAO, HL1; ColR].
Qed.

(** Lemma 14.22 *)
(** Parallel projection on the second axis preserves products. *)
Lemma proj_preserves_prod : forall O E E' A B C A' B' C',
  Prod O E E' A B C -> Ar1 O E' A' B' C' ->
  Pj E E' A A' -> Pj E E' B B' -> Pj E E' C C' ->
  Prod O E' E A' B' C'.
Proof.
intros O E E' A B C A' B' C' HProd [HOE' [HA' [HB' HC']]] HPjA HPjB HPjC.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB HC]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE _]]]].
assert (HNC' : ~ collinear O E' E) by (intro; apply HNC; Col).
destruct (eq_dec_points A O) as [|HAO].
- subst A.
  assert (HCO := prod_O_l_eq O E E' B C HProd); subst C.
  assert (HA'O : A' = O)
    by (apply (grid_pj_O_iff O E E' O A' HNC HA HA' HPjA); reflexivity).
  assert (HC'O : C' = O)
    by (apply (grid_pj_O_iff O E E' O C' HNC HC HC' HPjC); reflexivity).
  subst A' C'; apply prod_0_l; assumption.
- destruct (eq_dec_points B O) as [|HBO].
  + subst B.
    assert (HCO := prod_O_r_eq O E E' A C HProd); subst C.
    assert (HB'O : B' = O)
      by (apply (grid_pj_O_iff O E E' O B' HNC HB HB' HPjB); reflexivity).
    assert (HC'O : C' = O)
      by (apply (grid_pj_O_iff O E E' O C' HNC HC HC' HPjC); reflexivity).
    subst B' C'; apply prod_0_r; assumption.
  + destruct (prod_nd O E E' A B C HProd HAO HBO)
      as [HCO [B'' [HPar1 [HB'' [HB''O HPar2]]]]].
    assert (HB''B' : B'' = B')
      by (apply (pj_uniqueness O E E' B);
          [assumption..|left; assumption|assumption]).
    subst B''.
    destruct (grid_pj_par O E E' A A' HNC HA HA' HPjA HAO) as [HParA HA'O].
    destruct (grid_pj_par O E E' C C' HNC HC HC' HPjC HCO) as [HParC HC'O].
    split; [repeat split; assumption|].
    exists B; repeat split; [apply pj_comm, HPjB|assumption|left].
    apply par_comm, (l13_19 E' A A' E B' C C' B O);
      try solve [auto|Col|ColR|Par].
    * intro; apply HNC; ColR.
    * apply par_trans with E E'; Par.
Qed.

(** Lemma 14.23 *)
(** Product is associative.*)
Lemma prod_assoc1 : forall O E E' A B C AB BC ABC,
  Prod O E E' A B AB -> Prod O E E' B C BC ->
  (Prod O E E' A BC ABC -> Prod O E E' AB C ABC).
Proof.
intros O E E' A B C AB BC ABC HP1 HP2 HP3.
destruct (prod_ar2 O E E' A B AB HP1) as [HNC [HA [HB HAB]]].
destruct (prod_ar2 O E E' B C BC HP2) as [_ [_ [HC HBC]]].
destruct (prod_ar2 O E E' A BC ABC HP3) as [_ [_ [_ HABC]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [_ [HOE' _]]]]].
destruct (eq_dec_points A O) as [|HAO].
- subst A; rewrite (prod_O_l_eq O E E' B AB HP1).
  rewrite (prod_O_l_eq O E E' BC ABC HP3); apply prod_0_l; assumption.
- destruct (eq_dec_points B O) as [|HBO].
  + subst B; rewrite (prod_O_r_eq O E E' A AB HP1).
    rewrite (prod_O_l_eq O E E' C BC HP2) in HP3.
    rewrite (prod_O_r_eq O E E' A ABC HP3); apply prod_0_l; assumption.
  + destruct (eq_dec_points C O) as [|HCO].
    * subst C; rewrite (prod_O_r_eq O E E' B BC HP2) in HP3.
      rewrite (prod_O_r_eq O E E' A ABC HP3); apply prod_0_r; assumption.
    * destruct (prod_nd O E E' A B AB HP1 HAO HBO)
        as [HABO [B' [HPar1 [HB' [HB'O HPar2]]]]].
      destruct (prod_nd O E E' B C BC HP2 HBO HCO)
        as [HBCO [C' [HPar3 [HC' [HC'O HPar4]]]]].
      assert (HBCO' : BC <> O) by assumption.
      destruct (prod_nd O E E' A BC ABC HP3 HAO HBCO')
        as [HABCO [BC' [HPar5 [HBC' [HBC'O HPar6]]]]].
      split; [repeat split; assumption|].
      exists C'; repeat split; [left; Par|assumption|left].
      apply (l13_19 B' B E' AB BC' BC C' ABC O);
        try solve [auto|Col|ColR|Par].
      -- intro; apply HNC; ColR.
      -- apply par_trans with E E'; Par.
      -- apply par_trans with E' A; Par.
Qed.

Lemma prod_assoc2 : forall O E E' A B C AB BC ABC,
  Prod O E E' A B AB -> Prod O E E' B C BC ->
  (Prod O E E' AB C ABC -> Prod O E E' A BC ABC).
Proof.
intros O E E' A B C AB BC ABC HP1 HP2 HP3.
destruct (prod_ar2 O E E' A B AB HP1) as [HNC [HA _]].
destruct (prod_ar2 O E E' B C BC HP2) as [_ [_ [_ HBC]]].
destruct (prod_exists O E E' HNC A BC HA HBC) as [X HX].
rewrite (prod_uniqueness O E E' AB C ABC X);
  [assumption..|apply (prod_assoc1 O E E' A B C AB BC X); assumption].
Qed.

Lemma prod_assoc : forall O E E' A B C AB BC ABC,
  Prod O E E' A B AB -> Prod O E E' B C BC ->
  (Prod O E E' A BC ABC <-> Prod O E E' AB C ABC).
Proof.
intros O E E' A B C AB BC ABC HP1 HP2.
split; [apply (prod_assoc1 O E E' A B C AB BC ABC)
       |apply (prod_assoc2 O E E' A B C AB BC ABC)]; assumption.
Qed.

Lemma prod_comm : forall O E E' A B C, Prod O E E' A B C -> Prod O E E' B A C.
Proof.
intros O E E' A B C HProd.
destruct (prod_ar2 O E E' A B C HProd) as [HNC [HA [HB HC]]].
destruct (eq_dec_points A O) as [|HAO];
  [subst A; rewrite (prod_O_l_eq O E E' B C HProd);
   apply prod_0_r; assumption|].
destruct (eq_dec_points B O) as [|HBO];
  [subst B; rewrite (prod_O_r_eq O E E' A C HProd);
   apply prod_0_l; assumption|].
destruct (prod_nd O E E' A B C HProd HAO HBO)
  as [HCO [B' [HPar1 [HB' [HB'O HPar2]]]]].
destruct (axisTransfer_existence O E E' A HNC) as [A' [HA'1 _]].
apply axisTransfer_char in HA'1; [destruct HA'1 as [HPj HA']|assumption].
destruct (grid_pj_par O E E' A A' HNC HA HA' HPj HAO) as [HPar3 HA'O].
split; [repeat split; assumption|].
exists A'; repeat split; [assumption..|left].
apply par_comm, par_symmetry, (l13_11 C B A E' A' B' O);
  try solve [auto|Col|ColR|Par].
- intro; apply HNC; ColR.
- apply par_trans with E E'; Par.
Qed.

Lemma prod_uniquenessA : forall O E E' A A' B C,
  B <> O -> Prod O E E' A B C -> Prod O E E' A' B C -> A = A'.
Proof.
intros O E E' A A' B C HBO HP1 HP2.
destruct (prod_ar2 O E E' A B C HP1) as [HNC [HA [HB HC]]].
destruct (prod_ar2 O E E' A' B C HP2) as [_ [HA' _]].
destruct (eq_dec_points A O) as [|HAO].
- subst A; rewrite (prod_O_l_eq O E E' B C HP1) in HP2.
  destruct (prod_null O E E' A' B HP2); [auto|contradiction].
- destruct (eq_dec_points A' O) as [|HA'O].
  + subst A'; rewrite (prod_O_l_eq O E E' B C HP2) in HP1.
    destruct (prod_null O E E' A B HP1); contradiction.
  + destruct (prod_nd O E E' A B C HP1 HAO HBO)
      as [HCO [B1 [HPar1 [HB1 [_ HPar2]]]]].
    destruct (prod_nd O E E' A' B C HP2 HA'O HBO)
      as [_ [B2 [HPar3 [HB2 [_ HPar4]]]]].
    assert (HB12 : B1 = B2)
      by (apply (pj_uniqueness O E E' B); [assumption..|left|left]; Par).
    subst B2.
    destruct (par_distincts E' A B1 C HPar2) as [_ [HE'A _]].
    assert (HCol : collinear E' A A')
      by (apply par_id, par_trans with B1 C; Par).
    apply (l6_21 O E E' A); Col.
Qed.

Lemma prod_uniquenessB : forall O E E' A B B' C,
  A <> O -> Prod O E E' A B C -> Prod O E E' A B' C -> B = B'.
Proof.
intros O E E' A B B' C HAO HP1 HP2.
apply (prod_uniquenessA O E E' B B' A C HAO);
  apply prod_comm; assumption.
Qed.

(** Lemma 14.24 *)
(** Left distributivity of product over sum.*)
Lemma distr_l : forall O E E' A B C D AB AC AD,
  Sum O E E' B C D -> Prod O E E' A B AB -> Prod O E E' A C AC ->
  (Prod O E E' A D AD -> Sum O E E' AB AC AD).
Proof.
intros O E E' A B C D AB AC AD HSum HP1 HP2 HP3.
destruct (prod_ar2 O E E' A B AB HP1) as [HNC [HA [HB HAB]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE [HOE' _]]]]].
destruct (eq_dec_points A O) as [|HAO].
- subst A; rewrite (prod_O_l_eq O E E' B AB HP1).
  rewrite (prod_O_l_eq O E E' C AC HP2), (prod_O_l_eq O E E' D AD HP3).
  apply sum_O_O; assumption.
- destruct HP1 as [_ [B' [HPjB [HB' HPj1]]]].
  destruct HP2 as [[_ [_ [HC HAC]]] [C' [HPjC [HC' HPj2]]]].
  destruct HP3 as [[_ [_ [HD HAD]]] [D' [HPjD [HD' HPj3]]]].
  assert (HSum1 : Sum O E' E B' C' D')
    by (apply (proj_preserves_sum O E E' B C D); [|repeat split|..];
        assumption).
  assert (HSum2 : Sum O E' A B' C' D')
    by (apply (sum_y_axis_change O E' E); [|intro; apply HNC; ColR];
        assumption).
  assert (HSum3 : Sum O A E' AB AC AD)
    by (apply (proj_preserves_sum O E' A B' C' D');
        [|repeat split; [auto|ColR..]|..]; assumption).
  apply (sum_x_axis_unit_change O A E' E); [assumption|ColR|auto].
Qed.

(** Lemma 14.24 *)
(** Right distributivity of product over sum.*)
Lemma distr_r : forall O E E' A B C D AC BC DC,
  Sum O E E' A B D -> Prod O E E' A C AC -> Prod O E E' B C BC ->
  (Prod O E E' D C DC -> Sum O E E' AC BC DC).
Proof.
intros O E E' A B C D AC BC DC HSum HP1 HP2 HP3.
apply (distr_l O E E' C A B D AC BC DC); [|apply prod_comm..]; assumption.
Qed.

(** We omit lemma 14.26 which states that we have a division ring. *)

Lemma prod_1_l_eq : forall O E E' A B, Prod O E E' A B B -> A = E \/ B = O.
Proof.
intros O E E' A B HProd.
destruct (prod_ar2 O E E' A B B HProd) as [HNC [_ [HB _]]].
destruct (eq_dec_points B O) as [|HBO]; [right; assumption|left].
apply (prod_uniquenessA O E E' A E B B HBO); [|apply prod_1_l]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma prod_1_r_eq : forall O E E' A B, Prod O E E' A B A -> B = E \/ A = O.
Proof.
intros O E E' A B HProd.
apply (prod_1_l_eq O E E'), prod_comm, HProd.
Qed.

(** A translation preserves parallel projections. *)

Lemma eqv2_pj : forall P Q U V X Y U' V' X' Y',
  EqV P Q U U' -> EqV P Q V V' -> EqV P Q X X' -> EqV P Q Y Y' ->
  Pj U V X Y -> Pj U' V' X' Y'.
Proof.
intros P Q U V X Y U' V' X' Y' HU HV HX HY [HPar|].
- destruct (par_distincts U V X Y HPar) as [_ [HUV HXY]].
  assert (HPar1 : parallel U V U' V')
    by (apply eqv_par; [assumption|];
        apply eqv_permut, eqv_trans with P Q; [apply eqv_sym|]; assumption).
  assert (HPar2 : parallel X Y X' Y')
    by (apply eqv_par; [assumption|];
        apply eqv_permut, eqv_trans with P Q; [apply eqv_sym|]; assumption).
  left; apply par_trans with U V; [Par|apply par_trans with X Y; Par].
- subst Y; right; apply (vector_construction_uniqueness P Q X); assumption.
Qed.

(** Lemma 14.27. *)
(** Sum and product are preserved by parallel projection on a different
    x-axis. This lemma is used to prove that there is an isomorphism between
    number lines. *)
Lemma change_grid_prod : forall O E E' A B C O' A' B' C',
  parallelNonReflexive O E O' E' -> Ar1 O E A B C -> Ar1 O' E' A' B' C' ->
  Pj O O' E E' -> Pj O O' A A' -> Pj O O' B B' -> Pj O O' C C' ->
  Prod O E E' A B C ->
  Prod O' E' E A' B' C'.
Proof.
intros O E E' A B C O' A' B' C' HPS [HOE [HA [HB HC]]]
  [HO'E' [HA' [HB' HC']]] HPjE HPjA HPjB HPjC HProd.
assert (HNC1 := par_strict_not_col_1 O E O' E' HPS).
assert (HNC2 := par_strict_not_col_3 O E O' E' HPS).
assert (HOO' : O <> O') by (intro; subst; apply HNC1; Col).
destruct (prod_y_axis_change O E E' O' A B C HProd HNC1)
  as [_ [B'' [HPj1 [HB'' HPj2]]]].
destruct (vector_construction O O' O') as [Q HQ].
destruct (vector_construction O O' B'') as [B1 HB1].
assert (HCol : forall X X', collinear O O' X -> EqV O O' X X' ->
                 collinear O O' X').
  {
  intros X X' HX HX'.
  apply (pj_col__col O O' X); [left; apply eqv_par|]; assumption.
  }
assert (HQ1 := HCol O' Q (col_trivial_2 O O') HQ).
assert (HB11 := HCol B'' B1 HB'' HB1).
assert (HO'Q : O' <> Q).
  {
  intro; subst Q; apply HOO', (null_vector O' O O'), eqv_sym, HQ.
  }
assert (HNC3 : ~ collinear O' E' Q)
  by (intro; apply HO'Q, (l6_21 O' E' O O'); Col).
apply (prod_y_axis_change O' E' Q E);
  [|intro; apply (par_not_col O E O' E' E); Col].
split; [repeat split; assumption|].
exists B1; repeat split; [|ColR|];
  [apply (eqv2_pj O O' E O' B B'')|apply (eqv2_pj O O' O' A B'' C)];
  try assumption; apply (pars_pj__eqv O E O' E'); Col.
Qed.

(** Lemma 14.29 *)
(** From Pappus-Pascal we can derive that the product is symmetric, hence we
    have a field. *)

(* already done : prod_comm *)

Lemma prod_sym : forall O E E' A B C,
  Prod O E E' A B C -> Prod O E E' B A C.
Proof.
intros O E E' A B C HProd.
apply (prod_comm O E E'), HProd.
Qed.

(** Lemma 14.31 *)
Lemma l14_31_1 : forall O E E' A B C D,
  Ar2_4 O E E' A B C D -> C <> O ->
  (exists X, Prod O E E' A B X /\ Prod O E E' C D X) -> Prod O C E' A B D.
Proof.
intros O E E' A B C D [HNC [HA [HB [HC HD]]]] HCO [X [HP1 HP2]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE [HOE' HEE']]]]].
assert (HNC' : ~ collinear O C E') by (intro; apply HNC; ColR).
destruct (eq_dec_points A O) as [|HAO].
- subst A; rewrite (prod_O_l_eq O E E' B X HP1) in HP2.
  destruct (prod_null O E E' C D HP2) as [|HDO]; [contradiction|subst D].
  apply prod_0_l; [assumption|ColR].
- destruct (eq_dec_points B O) as [|HBO].
  + subst B; rewrite (prod_O_r_eq O E E' A X HP1) in HP2.
    destruct (prod_null O E E' C D HP2) as [|HDO]; [contradiction|subst D].
    apply prod_0_r; [assumption|ColR].
  + destruct (eq_dec_points D O) as [|HDO].
    * subst D; rewrite (prod_O_r_eq O E E' C X HP2) in HP1.
      destruct (prod_null O E E' A B HP1); contradiction.
    * destruct (prod_nd O E E' A B X HP1 HAO HBO)
        as [HXO [B' [HPar1 [HB' [HB'O HPar2]]]]].
      destruct (prod_nd O E E' C D X HP2 HCO HDO)
        as [_ [D' [HPar3 [HD' [HD'O HPar4]]]]].
      destruct (prod_ar2 O E E' A B X HP1) as [_ [_ [_ HX]]].
      destruct (project_existence B O E' E' C) as [B'' [HB'' _]];
        [intro; subst; apply HNC'; Col
        |assumption
        |intro HPar; apply HNC';
         assert (HC1 : collinear E' C O) by (apply par_id; Par); Col
        |].
      destruct HB'' as [_ [_ [_ [HB'' HPj]]]].
      assert (HB''O : B'' <> O).
        {
        intro; subst B''; destruct HPj as [HPar|]; [|contradiction].
        apply HNC.
        destruct (not_strict_par B O E' C C HPar) as [HC1 _]; [ColR|Col|].
        ColR.
        }
      assert (HPar5 : parallel B B'' E' C).
        {
        destruct HPj as [|HBB'']; [assumption|subst B''].
        exfalso; apply HBO, (l6_21 O E E' O); Col.
        }
      split; [repeat split; [assumption|ColR..]|].
      exists B''; repeat split; [left; Par|assumption|left].
      assert (HPar6 : parallel E B'' C B')
        by (apply (l13_11 E C B B' B'' E' O);
            try solve [auto|Col|ColR|Par]; intro; apply HNC; ColR).
      assert (HPar7 : parallel A D' C B')
        by (apply (l13_11 A C X B' D' E' O);
            try solve [auto|Col|ColR|Par]; intro; apply HNC; ColR).
      apply par_symmetry, par_comm, (l13_11 D A E E' B'' D' O);
        try solve [auto|Col|ColR|Par].
      -- intro; apply HNC; ColR.
      -- apply par_trans with C B'; Par.
Qed.

(** Division: if A is not O, then AB / A exists. *)

Lemma prod_B_exists : forall O E E' A AB,
  Ar2 O E E' A AB O -> A <> O -> exists B, Prod O E E' A B AB.
Proof.
intros O E E' A AB [HNC [HA [HAB _]]] HAO.
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE _]]]].
destruct (inv_exists O E E' A HNC HA HAO) as [IA HIA].
destruct (prod_ar2 O E E' IA A E HIA) as [_ [HIA' _]].
assert (HIAO : IA <> O)
  by (intro; subst IA; apply HOE, eq_sym, (prod_O_l_eq O E E' A E HIA)).
destruct (prod_exists O E E' HNC IA AB HIA' HAB) as [B HB].
destruct (prod_ar2 O E E' IA AB B HB) as [_ [_ [_ HB']]].
destruct (prod_exists O E E' HNC A B HA HB') as [X HX].
exists B.
rewrite <- (prod_uniquenessB O E E' IA X AB B HIAO); [assumption| |assumption].
apply (prod_assoc2 O E E' IA A B E X B); [assumption..|].
apply prod_1_l; assumption.
Qed.

Lemma l14_31_2 : forall O E E' A B C D ,
  Ar2_4 O E E' A B C D -> C <> O -> Prod O C E' A B D ->
  (exists X, Prod O E E' A B X /\ Prod O E E' C D X).
Proof.
intros O E E' A B C D [HNC [HA [HB [HC HD]]]] HCO HProd.
destruct (prod_exists O E E' HNC A B HA HB) as [X HX].
destruct (prod_ar2 O E E' A B X HX) as [_ [_ [_ HX']]].
destruct (prod_B_exists O E E' C X) as [D' HD'];
  [repeat split; Col|assumption|].
destruct (prod_ar2 O E E' C D' X HD') as [_ [_ [HD'1 _]]].
rewrite (prod_uniqueness O C E' A B D D');
  [exists X; split; assumption|assumption|].
apply (l14_31_1 O E E'); [repeat split|assumption|exists X; split];
  assumption.
Qed.

Lemma prod_x_axis_unit_change : forall O E E' A B C D U,
  Ar2_4 O E E' A B C D -> collinear O E U -> U <> O ->
  ( exists X, Prod O E E' A B X /\ Prod O E E' C D X) ->
  ( exists Y, Prod O U E' A B Y /\ Prod O U E' C D Y).
Proof.
intros O E E' A B C D U HAr HCol HUO HX.
(** By 14.31, A.B = C.D does not depend on the unit. *)
assert (HAr' : Ar2_4 O U E' A B C D).
  {
  destruct HAr as [HNC [HA [HB [HC HD]]]].
  assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
  repeat split; [intro; apply HNC; ColR|ColR..].
  }
destruct (eq_dec_points C O) as [|HCO];
  [|apply l14_31_2; [assumption..|apply (l14_31_1 O E E'); assumption]].
subst C; destruct HX as [X [HX1 HX2]].
rewrite (prod_O_l_eq O E E' D X HX2) in HX1.
destruct HAr' as [HNC [HA [HB [_ HD]]]].
exists O; destruct (prod_null O E E' A B HX1); subst;
  split; [apply prod_0_l|apply prod_0_l|apply prod_0_r|apply prod_0_l];
  assumption.
Qed.

Lemma opp_prod : forall O E E' ME X MX,
  Opp O E E' E ME -> Opp O E E' X MX -> Prod O E E' X ME MX.
Proof.
intros O E E' ME X MX HOpp1 HOpp2.
destruct (sum_ar2 O E E' ME E O HOpp1) as [HNC [HME _]].
destruct (sum_ar2 O E E' MX X O HOpp2) as [_ [_ [HX _]]].
destruct (prod_exists O E E' HNC X ME HX HME) as [MX' HMX].
assert (HSum : Sum O E E' X MX' O)
  by (apply (distr_l O E E' X E ME O X MX' O);
      [apply (sum_comm O E E' HNC)|apply prod_1_r|assumption|apply prod_0_r];
      assumption).
rewrite (opp_uniqueness O E E' HNC X MX MX');
  [assumption..|apply sum_opp, HSum].
Qed.

Lemma distr_l_diff : forall O E E' A B C BMC AB AC ABMC,
  Diff O E E' B C BMC -> Prod O E E' A B AB ->
  Prod O E E' A C AC -> Prod O E E' A BMC ABMC ->
  Diff O E E' AB AC ABMC.
Proof.
intros O E E' A B C BMC AB AC ABMC HBMC HAB HAC HABMC.
apply diff_sum in HBMC; apply sum_diff.
apply (distr_l O E E' A C BMC B); assumption.
Qed.

Lemma diff_of_squares : forall O E E' A B A2 B2 A2MB2 APB AMB F,
  Prod O E E' A A A2 -> Prod O E E' B B B2 -> Diff O E E' A2 B2 A2MB2 ->
  Sum O E E' A B APB -> Diff O E E' A B AMB -> Prod O E E' APB AMB F ->
  A2MB2 = F.
Proof.
intros O E E' A B A2 B2 A2MB2 APB AMB F HA2 HB2 HA2MB2 HAPB HAMB HF.
destruct (prod_ar2 O E E' A A A2 HA2) as [HNC [HA _]].
destruct (prod_ar2 O E E' B B B2 HB2) as [_ [HB _]].
destruct (prod_ar2 O E E' APB AMB F HF) as [_ [_ [HAMB' _]]].
destruct (prod_exists O E E' HNC A AMB HA HAMB') as [F1 HF1].
destruct (prod_exists O E E' HNC B AMB HB HAMB') as [F2 HF2].
destruct (prod_ar2 O E E' A AMB F1 HF1) as [_ [_ [_ HF1']]].
destruct (prod_ar2 O E E' B AMB F2 HF2) as [_ [_ [_ HF2']]].
destruct (sum_exists O E E' HNC F1 F2 HF1' HF2') as [F' HF'].
assert (HFF' : F = F')
  by (apply (sum_uniqueness O E E' F1 F2);
      [apply (distr_r O E E' A B AMB APB)|]; assumption).
subst F'.
destruct (prod_exists O E E' HNC A B HA HB) as [AB HAB].
assert (HDiff1 : Diff O E E' A2 AB F1)
  by (apply (distr_l_diff O E E' A A B AMB); assumption).
assert (HDiff2 : Diff O E E' AB B2 F2)
  by (apply (distr_l_diff O E E' B A B AMB);
      [|apply (prod_comm O E E')|..]; assumption).
apply (diff_uniqueness O E E' A2 B2); [assumption|].
apply (sum_diff_diff_b O E E' B2 AB A2 F2 F1); assumption.
Qed.

Lemma eq_squares_eq_or_opp : forall O E E' A B A2,
  Prod O E E' A A A2 -> Prod O E E' B B A2 -> A = B \/ Opp O E E' A B.
Proof.
intros O E E' A B A2 HA2 HB2.
destruct (prod_ar2 O E E' A A A2 HA2) as [HNC [HA [_ HA2']]].
destruct (prod_ar2 O E E' B B A2 HB2) as [_ [HB _]].
destruct (sum_exists O E E' HNC A B HA HB) as [APB HAPB].
destruct (diff_exists O E E' A B HNC HA HB) as [AMB HAMB].
destruct (sum_ar2 O E E' A B APB HAPB) as [_ [_ [_ HAPB']]].
destruct (diff_ar2 O E E' A B AMB HAMB) as [_ [_ [_ HAMB']]].
destruct (prod_exists O E E' HNC APB AMB HAPB' HAMB') as [P HP].
assert (HPO : O = P)
  by (apply (diff_of_squares O E E' A B A2 A2 O APB AMB P);
      [assumption|assumption|apply diff_null|..]; assumption).
subst P; destruct (prod_null O E E' APB AMB HP) as [|].
- subst APB; right; apply sum_opp; assumption.
- subst AMB; left; apply (diff_null_eq O E E'); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma diff_2_prod : forall O E E' A B AMB BMA ME,
  Opp O E E' E ME -> Diff O E E' A B AMB -> Diff O E E' B A BMA ->
  Prod O E E' AMB ME BMA.
Proof.
intros O E E' A B AMB BMA ME HOpp HAMB HBMA.
apply opp_prod; [|apply (diff_opp O E E' A B)]; assumption.
Qed.

End T14_prod.