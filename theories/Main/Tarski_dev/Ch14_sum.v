Require Export GeoCoq.Main.Tarski_dev.Ch13_6_Desargues_Hessenberg.

Section T14_sum.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma Pj_exists : forall A B C,
  exists D, Pj A B C D.
Proof.
intros A B C.
exists C; right; reflexivity.
Qed.

Lemma pj_trivial : forall A B C, Pj A B C C.
Proof.
intros A B C.
right; reflexivity.
Qed.

Lemma pj_right_comm : forall A B C D, Pj A B C D -> Pj A B D C.
Proof.
intros A B C D [HPar|HCD]; [left; Par|right; auto].
Qed.

Lemma pj_left_comm : forall A B C D, Pj A B C D -> Pj B A C D.
Proof.
intros A B C D [HPar|HCD]; [left; Par|right; assumption].
Qed.

Lemma pj_comm : forall A B C D, Pj A B C D -> Pj B A D C.
Proof.
intros A B C D HPj.
apply pj_left_comm, pj_right_comm, HPj.
Qed.

Lemma pj_trans : forall A B P Q R, Pj A B P Q -> Pj A B Q R -> Pj A B P R.
Proof.
intros A B P Q R [HPar1|] [HPar2|]; subst; [|left; easy..|right; easy].
destruct (eq_dec_points P R) as [|HPR]; [right; assumption|left].
apply par_col_par with Q; [assumption..|].
assert (HC : collinear Q P R) by (apply par_id, par_trans with A B; Par).
Col.
Qed.

Lemma pj_col__col : forall A B P Q,
  Pj A B P Q -> collinear A B P -> collinear A B Q.
Proof.
intros A B P Q [HPar|]; [|subst; easy].
intro HP; apply (not_strict_par A B P Q P); Col.
Qed.

(** Two points of a line which are parallel projections of each other along
    a direction which is not the one of the line are equal. *)

Lemma pj_col2__eq : forall A B C D P Q,
  C <> D -> ~ parallel A B C D -> collinear C D P -> collinear C D Q ->
  Pj A B P Q -> P = Q.
Proof.
intros A B C D P Q HCD HNPar HP HQ [HPar|]; [|assumption].
destruct (eq_dec_points P Q) as [|HPQ]; [assumption|].
exfalso; apply HNPar, par_trans with P Q; [assumption|].
apply (par_col2_par_bis P Q P Q); [|apply par_reflexivity|..]; assumption.
Qed.

Lemma grid_not_par : forall O E E', ~ collinear O E E' ->
  ~ parallel O E E E' /\ ~ parallel O E O E' /\ ~ parallel O E' E E' /\
  O <> E /\ O <> E' /\ E <> E'.
Proof.
intros O E E' HNC.
repeat split; intro HPar; apply HNC; [| | |subst; Col..].
- assert (HC : collinear E O E') by (apply par_id; Par); Col.
- apply par_id, HPar.
- assert (HC : collinear E' O E) by (apply par_id; Par); Col.
Qed.

(* a inclure dans project.v *)

(* Unused in GeoCoq. *)
Lemma project_col_project : forall A B C P P' X Y,
  A <> C -> collinear A B C ->
  Proj P P' A B X Y ->
  Proj P P' A C X Y.
Proof.
intros A B C P P' X Y HAC HCol [HAB [HXY [HNPar [HCol' HPar]]]].
repeat split; [assumption..| |ColR|assumption].
intro HPar'; apply HNPar, par_col_par_2 with C; Col.
Qed.

Lemma project_trivial : forall P A B X Y,
  A <> B -> X <> Y ->
  collinear A B P -> ~ parallel A B X Y ->
  Proj P P A B X Y.
Proof.
intros P A B X Y HAB HXY HCol HNPar.
repeat split; [assumption..|right; reflexivity].
Qed.

Lemma pj_col_project : forall P P' A B X Y,
  A <> B -> X <> Y ->
  collinear P' A B ->
  ~ parallel A B X Y ->
  Pj X Y P P' ->
  Proj P P' A B X Y.
Proof.
intros P P' A B X Y HAB HXY HCol HNPar [HPar|].
- repeat split; [assumption..|Col|left; Par].
- subst; apply project_trivial; Col.
Qed.

(** Transfer of a point from the axis OE to the axis OE' of a grid. *)

Lemma axisTransfer_existence : forall O E E' A,
  ~ collinear O E E' -> exists! A', axisTransfer O E E' A A'.
Proof.
intros O E E' A HNCol.
assert_diffs.
apply project_existence; auto.
intro HPar; apply HNCol.
assert (collinear E' O E) by (apply par_id; Par).
Col.
Qed.

(* Unused in GeoCoq. *)
Lemma axisTransfer_uniqueness : forall O E E' A A' A'',
  axisTransfer O E E' A A' -> axisTransfer O E E' A A'' -> A' = A''.
Proof.
intros O E E' A A' A'' H1 H2.
apply (project_uniqueness A A' A'' O E' E E'); assumption.
Qed.

(** This is the form in which the transfer appears in the definitions of
    [Sum] and [Prod]. *)

Lemma axisTransfer_char : forall O E E' A A', ~ collinear O E E' ->
  (axisTransfer O E E' A A' <-> Pj E E' A A' /\ collinear O E' A').
Proof.
intros O E E' A A' HNCol.
assert_diffs.
split.
- intros [_ [_ [_ [HCol HPar]]]]; split; [|assumption].
  destruct HPar; [left; Par|right; assumption].
- intros [HPj HCol].
  apply pj_col_project; Col.
  intro HPar; apply HNCol.
  assert (collinear E' O E) by (apply par_id; Par).
  Col.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_to_sump : forall O E E' A B C,
  Sum O E E' A B C -> Sump O E E' A B C.
Proof.
intros O E E' A B C
  [[HNC [HA [HB HC]]] [A' [C' [HPj1 [HA' [HPj2 [HPj3 HPj4]]]]]]].
destruct (grid_not_par O E E' HNC)
  as [HNP1 [HNP2 [HNP3 [HOE [HOE' HEE']]]]].
destruct (parallel_existence1 O E A' HOE) as [P' HPar].
destruct (par_distincts O E A' P' HPar) as [_ [_ HA'P']].
split; [assumption|split; [assumption|exists A', C', P']].
split; [apply pj_col_project; Col|split; [assumption|split]].
- apply pj_col_project;
    [assumption..| |intro; apply HNP2, par_trans with A' P'; Par|assumption].
  destruct (eq_dec_points A' C') as [|HA'C']; [subst; Col|].
  destruct HPj2 as [HPar2|]; [|contradiction].
  assert (HC1 : collinear A' C' P')
    by (apply par_id, par_trans with O E; Par).
  Col.
- apply pj_col_project, pj_left_comm; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma sump_to_sum : forall O E E' A B C,
  Sump O E E' A B C -> Sum O E E' A B C.
Proof.
intros O E E' A B C [HA [HB [A' [C' [P' [HP1 [HPar [HP2 HP3]]]]]]]].
destruct HP1 as [_ [_ [_ [HA' HPj1]]]].
destruct HP2 as [HA'P' [_ [_ [HC' HPj2]]]].
destruct HP3 as [HOE [HEE' [HNPar [HC HPj3]]]].
assert (HNC : ~ collinear O E E')
  by (intro; apply HNPar; right; repeat split; Col).
split; [repeat split; assumption|].
exists A', C'; split; [|split; [assumption|split; [|split]]].
- destruct HPj1 as [HPar1|]; [left; Par|right; assumption].
- destruct (eq_dec_points A' C') as [|HA'C']; [right; assumption|left].
  apply par_col_par with P'; Col.
- destruct HPj2 as [HPar2|]; [left; Par|right; assumption].
- destruct HPj3 as [HPar3|]; [left; Par|right; assumption].
Qed.

Lemma sum_ar2 : forall O E E' A B C, Sum O E E' A B C -> Ar2 O E E' A B C.
Proof.
intros O E E' A B C [HAr2 _]; exact HAr2.
Qed.

(** C = A + B if and only if the vector OA is equal to the vector BC. *)

Lemma sum__eqv : forall O E E' A B C, Sum O E E' A B C -> EqV O A B C.
Proof.
intros O E E' A B C
  [[HNC [HA [HB HC]]] [A' [C' [HPj1 [HA' [HPj2 [HPj3 HPj4]]]]]]].
destruct (grid_not_par O E E' HNC)
  as [HNP1 [HNP2 [HNP3 [HOE [HOE' HEE']]]]].
assert (HNP4 : ~ parallel E E' O E) by (intro; apply HNP1; Par).
assert (HNP5 : ~ parallel E E' O E') by (intro; apply HNP3; Par).
assert (HNP6 : ~ parallel O E' O E) by (intro; apply HNP2; Par).
destruct (eq_dec_points A O) as [|HAO].
- subst A.
  assert (HA'O : O = A') by (apply (pj_col2__eq E E' O E'); Col).
  subst A'.
  assert (HBC' : B = C')
    by (apply (pj_col2__eq O E' O E); Col; apply (pj_col__col O E O); Col).
  subst C'.
  assert (HBC : C = B) by (apply (pj_col2__eq E E' O E), pj_comm; Col).
  subst C; right; split; reflexivity.
- assert (HA'O : A' <> O)
    by (intro; subst A'; apply HAO, (pj_col2__eq E E' O E); Col).
  assert (HNC' : ~ collinear O E A') by (intro; apply HNC; ColR).
  destruct (eq_dec_points B O) as [|HBO].
  + subst B.
    assert (HA'C' : A' = C')
      by (apply (pj_col2__eq O E O E'); Col; apply (pj_col__col O E' O); Col).
    subst C'.
    assert (HAC : A = C)
      by (apply (pj_col2__eq E E' O E); Col;
          apply pj_trans with A'; [|apply pj_left_comm]; assumption).
    subst C; apply eqv_refl.
  + assert (HA'C' : A' <> C').
      {
      intro; subst C'; apply HBO, (l6_21 O E E' O); Col.
      assert (HC1 : collinear O E' B)
        by (apply (pj_col__col O E' A'); [apply pj_right_comm|]; assumption).
      Col.
      }
    assert (HPS : parallelNonReflexive O E A' C').
      {
      destruct HPj2 as [HPar|]; [|contradiction].
      apply par_not_col_strict with A'; Col.
      }
    assert (HNC1 : ~ collinear O E C')
      by apply (par_strict_not_col_4 O E A' C' HPS).
    assert (HCC' : C <> C') by (intro; subst C'; Col).
    assert (HNC2 : ~ collinear A A' C') by (apply (par_not_col O E); Col).
    assert (HPar1 : parallel A A' C' C).
      {
      destruct HPj1 as [HPar1|]; [|subst; contradiction].
      destruct HPj4 as [HPar2|]; [|subst; contradiction].
      apply par_trans with E E'; Par.
      }
    assert (HAC : A <> C) by (intro; subst C; apply HNC2, par_id; Par).
    assert (HPlg1 : parallelogram O B C' A').
      {
      apply par_2_plg; [intro; apply HNC1; ColR| |].
      - destruct HPj2 as [HPar2|]; [|contradiction].
        apply par_col_par_2 with E; Col; Par.
      - destruct HPj3 as [HPar3|]; [|subst; contradiction].
        apply par_col_par_2 with E'; Col.
      }
    assert (HPlg2 : parallelogram A' C' C A).
      {
      apply par_2_plg; [intro; apply (par_not_col O E A' C' C); Col| |Par].
      apply par_col2_par with O E;
        [auto|apply par_symmetry, par_strict_par, HPS|Col..].
      }
    apply eqv_permut, eqv_trans with A' C'; left; assumption.
Qed.

Lemma eqv__sum : forall O E E' A B C,
  Ar2 O E E' A B C -> EqV O A B C -> Sum O E E' A B C.
Proof.
intros O E E' A B C HAr2 HEqV; split; [assumption|].
destruct HAr2 as [HNC [HA [HB HC]]].
destruct (grid_not_par O E E' HNC) as [_ [_ [_ [HOE [HOE' _]]]]].
destruct (axisTransfer_existence O E E' A HNC) as [A' [HA'1 _]].
apply axisTransfer_char in HA'1; [destruct HA'1 as [HPj1 HA']|exact HNC].
destruct (vector_construction O B A') as [C' HEqV1].
exists A', C'; repeat split; [assumption..| | |].
- destruct (eq_dec_points B O) as [|HBO];
    [subst; right; apply null_vector with O; assumption|left].
  apply par_col_par_2 with B; Col; apply eqv_par; auto.
- apply eqv_permut in HEqV1.
  destruct (eq_dec_points A' O) as [|HA'O];
    [subst; right; apply null_vector with O; assumption|left].
  apply par_col_par_2 with A'; Col; apply eqv_par; auto.
- assert (HEqV2 : EqV A' A C' C)
    by (apply eqv_permut, eqv_trans with O B;
        [apply eqv_sym|apply eqv_permut]; assumption).
  destruct (eq_dec_points A' A) as [|HA'A];
    [subst; right; apply null_vector with A; assumption|left].
  destruct HPj1 as [HPar|]; [|subst; contradiction].
  apply par_trans with A' A; [|apply eqv_par]; Par.
Qed.

(** We are not faithful to Tarski's def because for uniqueness we do not need
    the assumption that A and B are on line OE as it is implied by the
    definition of sum. *)

Lemma sum_uniqueness : forall O E E' A B C1 C2,
  Sum O E E' A B C1 ->
  Sum O E E' A B C2 ->
  C1 = C2.
Proof.
intros O E E' A B C1 C2 HSum1 HSum2.
apply (vector_construction_uniqueness O A B);
  apply (sum__eqv O E E'); assumption.
Qed.

(** Lemma 14.6 *)

Section Grid.

Variable O E E' : Tpoint.

Variable grid_ok : ~ collinear O E E'.

Lemma sum_exists : forall A B,
  collinear O E A -> collinear O E B ->
  exists C, Sum O E E' A B C.
Proof.
intros A B HA HB.
destruct (vector_construction O A B) as [C HEqV].
exists C; apply eqv__sum;
  [repeat split; [exact grid_ok|assumption..|]|assumption].
destruct (eq_dec_points A O) as [|HAO].
- subst A; apply null_vector in HEqV; subst C; assumption.
- apply (pj_col__col O E B); [left|assumption].
  apply par_col_par_2 with A;
    [intro; subst; apply grid_ok; Col|Col|apply eqv_par; auto].
Qed.

Lemma opp_exists : forall A,
  collinear O E A ->
  exists MA, Opp O E E' A MA.
Proof.
intros A HA.
destruct (symmetric_point_construction A O) as [MA HMA].
exists MA; apply eqv__sum; [repeat split; [exact grid_ok| |assumption|Col]|].
- destruct (eq_dec_points A O) as [|HAO];
    [subst; apply is_midpoint_id in HMA; subst; Col|].
  assert (HC := midpoint_col A O MA HMA).
  ColR.
- apply eqv_comm, mid_eqv, l7_2, HMA.
Qed.

(** 14.10 *)

Lemma sum_O_O : Sum O E E' O O O.
Proof.
apply eqv__sum; [repeat split; [exact grid_ok|Col..]|apply eqv_trivial].
Qed.

(* Unused in GeoCoq. *)
Lemma opp0 : Opp O E E' O O.
Proof.
exact sum_O_O.
Qed.

Lemma sum_A_O : forall A, collinear O E A -> Sum O E E' A O A.
Proof.
intros A HA.
apply eqv__sum; [repeat split; [exact grid_ok|Col..]|apply eqv_refl].
Qed.

Lemma sum_O_B : forall B, collinear O E B -> Sum O E E' O B B.
Proof.
intros B HB.
apply eqv__sum; [repeat split; [exact grid_ok|Col..]|apply eqv_trivial].
Qed.

Lemma sum_O_B_eq : forall B C, Sum O E E' O B C -> B = C.
Proof.
intros B C HSum.
apply (sum_uniqueness O E E' O B); [apply sum_O_B|assumption].
destruct HSum as [[_ [_ [HB _]]] _]; assumption.
Qed.

Lemma sum_A_O_eq : forall A C, Sum O E E' A O C -> A = C.
Proof.
intros A C HSum.
apply (sum_uniqueness O E E' A O); [apply sum_A_O|assumption].
destruct HSum as [[_ [HA _]] _]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma opp0_uniqueness : forall M, Opp O E E' O M -> M = O.
Proof.
intros M HOpp.
apply sum_A_O_eq, HOpp.
Qed.

(* Unused in GeoCoq. *)
Lemma proj_pars : forall A A' C',
  A <> O -> collinear O E A -> parallel O E A' C' -> Proj A A' O E' E E' ->
  parallelNonReflexive O E A' C'.
Proof.
intros A A' C' HAO HA HPar HProj.
destruct (grid_not_par O E E' grid_ok) as [HNP [_ [_ [HOE _]]]].
apply axisTransfer_char in HProj; [destruct HProj as [HPj HA']|exact grid_ok].
apply par_not_col_strict with A'; [assumption|Col|intro HA'1].
assert (HA'O : A' = O)
  by (apply (l6_21 O E E' O); Col; intro; subst; apply grid_ok; Col).
subst A'; apply HAO, (pj_col2__eq E E' O E); Col.
intro; apply HNP; Par.
Qed.

(* Unused in GeoCoq. *)
Lemma proj_col : forall A A' C',
  A = O -> collinear O E A -> parallel O E A' C' -> Proj A A' O E' E E' ->
  A' = O.
Proof.
intros A A' C' HAO HA HPar HProj.
destruct (grid_not_par O E E' grid_ok) as [_ [_ [HNP [_ [HOE' _]]]]].
apply axisTransfer_char in HProj; [destruct HProj as [HPj HA']|exact grid_ok].
subst A; symmetry; apply (pj_col2__eq E E' O E'); Col.
intro; apply HNP; Par.
Qed.

Lemma proj_id : forall A A',
  Proj A A' O E' E E' -> collinear O E A -> collinear O E A' -> A = O.
Proof.
intros A A' HProj HA HA'1.
destruct (grid_not_par O E E' grid_ok) as [HNP [_ [_ [HOE _]]]].
apply axisTransfer_char in HProj; [destruct HProj as [HPj HA']|exact grid_ok].
assert (HA'O : A' = O)
  by (apply (l6_21 O E E' O); Col; intro; subst; apply grid_ok; Col).
subst A'; apply (pj_col2__eq E E' O E); Col.
intro; apply HNP; Par.
Qed.

Lemma sum_uniquenessB : forall A X Y C,
  Sum O E E' A X C -> Sum O E E' A Y C -> X = Y.
Proof using grid_ok TE.
intros A X Y C HSum1 HSum2.
apply (vector_construction_uniqueness A C O);
  apply eqv_sym, eqv_permut, (sum__eqv O E E'); assumption.
Qed.

Lemma sum_uniquenessA : forall B X Y C,
  Sum O E E' X B C -> Sum O E E' Y B C -> X = Y.
Proof using grid_ok TE.
intros B X Y C HSum1 HSum2.
apply (vector_construction_uniqueness B C O);
  apply eqv_sym, (sum__eqv O E E'); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_A_B_A : forall A B, Sum O E E' A B A -> B = O.
Proof.
intros A B HSum.
apply (sum_uniquenessB A B O A); [assumption|apply sum_A_O].
destruct HSum as [[_ [HA _]] _]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_A_B_B : forall A B, Sum O E E' A B B -> A = O.
Proof.
intros A B HSum.
apply (sum_uniquenessA B A O B); [assumption|apply sum_O_B].
destruct HSum as [[_ [_ [HB _]]] _]; assumption.
Qed.

Lemma sum_cong : forall A B C,
  Sum O E E' A B C -> (A <> O \/ B <> O) -> parallelogramFlat O A C B.
Proof.
intros A B C HSum HOr.
destruct (grid_not_par O E E' grid_ok) as [_ [_ [_ [HOE _]]]].
destruct (sum_ar2 O E E' A B C HSum) as [_ [HA [_ HC]]].
destruct (sum__eqv O E E' A B C HSum) as [HPlg|[HOA HBC]].
- split; [assumption|ColR].
- subst A C; destruct HOr as [|HBO]; [contradiction|].
  split; [apply plg_trivial1; auto|Col].
Qed.

Lemma sum_cong2 : forall A B C,
  Sum O E E' A B C ->
  (A <> O \/ B <> O) ->
  (congruent O A B C /\ congruent O B A C).
Proof.
intros A B C HSum HOr.
destruct (plgf_char O A C B) as [HPlgf _].
destruct (HPlgf (sum_cong A B C HSum HOr)) as [_ [_ [HCong1 [HCong2 _]]]].
split; Cong.
Qed.

(** 14.12 *)

Lemma sum_comm : forall A B C, Sum O E E' A B C -> Sum O E E' B A C.
Proof.
intros A B C HSum.
destruct (sum_ar2 O E E' A B C HSum) as [_ [HA [HB HC]]].
apply eqv__sum; [repeat split; [exact grid_ok|assumption..]|].
apply eqv_permut, (sum__eqv O E E'), HSum.
Qed.

Lemma cong_sum : forall A B C,
  O <> C \/ B <> A -> Ar2 O E E' A B C ->
  congruent O A B C -> congruent O B A C ->
  Sum O E E' A B C.
Proof.
intros A B C HOr HAr2 HCong1 HCong2.
destruct (grid_not_par O E E' grid_ok) as [_ [_ [_ [HOE _]]]].
apply eqv__sum; [assumption|left].
destruct HAr2 as [_ [HA [HB HC]]].
apply plgf__plg, plgf_char; repeat split; [ColR|ColR|Cong|Cong|].
destruct HOr; [left|right]; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_iff_cong : forall A B C,
  Ar2 O E E' A B C -> (O <> C \/ B <> A) ->
  ((congruent O A B C /\ congruent O B A C) <-> Sum O E E' A B C).
Proof.
intros A B C HAr2 HOr; split.
- intros [HCong1 HCong2]; apply cong_sum; assumption.
- intro HSum; apply sum_cong2; [assumption|].
  destruct (eq_dec_points A O) as [|HAO]; [subst A; right|left; assumption].
  intro; subst B; destruct HOr as [HOC|HOO];
    [apply HOC, sum_O_B_eq, HSum|apply HOO; reflexivity].
Qed.

Lemma opp_comm : forall X Y, Opp O E E' X Y -> Opp O E E' Y X.
Proof.
intros X Y HOpp.
apply sum_comm, HOpp.
Qed.

Lemma opp_uniqueness :
  forall A MA1 MA2,
  Opp O E E' A MA1 ->
  Opp O E E' A MA2 ->
  MA1 = MA2.
Proof.
intros A MA1 MA2 HOpp1 HOpp2.
apply (sum_uniquenessA A MA1 MA2 O); assumption.
Qed.

End Grid.

Lemma pj_uniqueness : forall O E E' A A' A'',
  ~ collinear O E E' -> collinear O E A ->
  collinear O E' A' -> collinear O E' A'' ->
  Pj E E' A A' -> Pj E E' A A'' -> A' = A''.
Proof.
intros O E E' A A' A'' HNC HA HA' HA'' HPj1 HPj2.
destruct (grid_not_par O E E' HNC) as [_ [_ [HNP [_ [HOE' _]]]]].
apply (pj_col2__eq E E' O E'); [assumption|intro; apply HNP; Par|assumption..|].
apply pj_trans with A; [apply pj_right_comm|]; assumption.
Qed.

(** 14.13 *)

Lemma proj_preserves_sum :
  forall O E E' A B C A' B' C',
  Sum O E E' A B C ->
  Ar1 O E' A' B' C' ->
  Pj E E' A A' ->
  Pj E E' B B' ->
  Pj E E' C C' ->
  Sum O E' E A' B' C'.
Proof.
intros O E E' A B C A' B' C' HSum [HOE' [HA' [HB' HC']]] HPjA HPjB HPjC.
destruct (sum_ar2 O E E' A B C HSum) as [HNC _].
destruct (grid_not_par O E E' HNC) as [_ [_ [HNP [_ [_ HEE']]]]].
apply eqv__sum; [repeat split; [intro; apply HNC; Col|assumption..]|].
apply (project_preserves_eqv O A B C O A' B' C' O E' E E');
  [apply (sum__eqv O E E'), HSum
  |apply project_trivial
  |apply pj_col_project..]; Col.
Qed.

(** 14.14 *)

Lemma sum_assoc_1 : forall O E E' A B C AB BC ABC,
  Sum O E E' A B AB -> Sum O E E' B C BC -> Sum O E E' A BC ABC ->
  Sum O E E' AB C ABC.
Proof.
intros O E E' A B C AB BC ABC HSum1 HSum2 HSum3.
destruct (sum_ar2 O E E' A B AB HSum1) as [HNC [_ [_ HAB]]].
destruct (sum_ar2 O E E' B C BC HSum2) as [_ [_ [HC _]]].
destruct (sum_ar2 O E E' A BC ABC HSum3) as [_ [_ [_ HABC]]].
apply (sum__eqv O E E') in HSum1, HSum2, HSum3.
apply eqv__sum; [repeat split; assumption|].
apply eqv_permut, eqv_trans with B BC; [apply eqv_permut; assumption|].
apply eqv_permut, eqv_trans with O A; [apply eqv_sym|]; assumption.
Qed.

Lemma sum_assoc_2 : forall O E E' A B C AB BC ABC,
  Sum O E E' A B AB ->
  Sum O E E' B C BC ->
  Sum O E E' AB C ABC ->
  Sum O E E' A BC ABC.
Proof.
intros O E E' A B C AB BC ABC HSum1 HSum2 HSum3.
destruct (sum_ar2 O E E' A B AB HSum1) as [HNC [HA _]].
destruct (sum_ar2 O E E' B C BC HSum2) as [_ [_ [_ HBC]]].
destruct (sum_ar2 O E E' AB C ABC HSum3) as [_ [_ [_ HABC]]].
apply (sum__eqv O E E') in HSum1, HSum2, HSum3.
apply eqv__sum; [repeat split; assumption|].
apply eqv_trans with B AB; [assumption|].
apply eqv_permut, eqv_trans with O C; [apply eqv_sym|]; apply eqv_permut;
  assumption.
Qed.

Lemma sum_assoc : forall O E E' A B C AB BC ABC,
  Sum O E E' A B AB ->
  Sum O E E' B C BC ->
  (Sum O E E' A BC ABC <-> Sum O E E' AB C ABC).
Proof.
intros O E E' A B C AB BC ABC HSum1 HSum2.
split; [apply (sum_assoc_1 O E E' A B C AB BC ABC)
       |apply (sum_assoc_2 O E E' A B C AB BC ABC)]; assumption.
Qed.

(** 14.15 *)

Lemma sum_y_axis_change :
  forall O E E' E'' A B C,
  Sum O E E' A B C ->
  ~ collinear O E E'' ->
  Sum O E E'' A B C.
Proof.
intros O E E' E'' A B C HSum HNC.
destruct (sum_ar2 O E E' A B C HSum) as [_ [HA [HB HC]]].
apply eqv__sum; [repeat split; assumption|apply (sum__eqv O E E'), HSum].
Qed.

(** 14.16 *)

Lemma sum_x_axis_unit_change :
  forall O E E' U A B C,
  Sum O E E' A B C ->
  collinear O E U ->
  U <> O ->
  Sum O U E' A B C.
Proof.
intros O E E' U A B C HSum HU HUO.
destruct (sum_ar2 O E E' A B C HSum) as [HNC [HA [HB HC]]].
assert (HOE : O <> E) by (intro; subst; apply HNC; Col).
apply eqv__sum; [repeat split; [intro; apply HNC; ColR|ColR..]|].
apply (sum__eqv O E E'), HSum.
Qed.

(** The parallel projection between two parallel lines along a direction
    which is not the one of the lines is a translation. *)

Lemma pars_pj__eqv : forall O E O' E' X X',
  parallelNonReflexive O E O' E' -> collinear O E X -> collinear O' E' X' ->
  Pj O O' X X' -> EqV O O' X X'.
Proof.
intros O E O' E' X X' HPS HX HX' HPj.
assert (HNC1 := par_strict_not_col_3 O E O' E' HPS).
assert (HOO' : O <> O') by (intro; subst; Col).
destruct (eq_dec_points X O) as [|HXO].
- subst X.
  assert (HX'O' : X' = O')
    by (apply (l6_21 O' E' O O'); Col; apply (pj_col__col O O' O); Col).
  subst X'; apply eqv_refl.
- assert (HNC2 : ~ collinear O X X').
    {
    intro HC; apply (par_not_col O' E' O E X'); Par; ColR.
    }
  assert (HXX' : X <> X') by (intro; subst; apply HNC2; Col).
  destruct HPj as [HPar|]; [|contradiction].
  left; apply plg_permut, plg_comm2, par_2_plg; [assumption| |Par].
  destruct (eq_dec_points X' O') as [|HX'O'].
    {
    subst X'; exfalso; apply HXO, (l6_21 O E O' O); Col.
    - apply (par_strict_not_col_1 O E O' E' HPS).
    - assert (HC : collinear O' O X) by (apply par_id; Par).
      Col.
    }
  apply par_col2_par with O' E'; [assumption| |Col..].
  apply par_symmetry, par_col2_par with O E; [auto|Par|Col..].
Qed.

(** 14.27 (sums) *)

Lemma change_grid_sum :
  forall O E E' A B C O' A' B' C',
  parallelNonReflexive O E O' E' ->
  Ar1 O E A B C ->
  Ar1 O' E' A' B' C' ->
  Pj O O' E E' ->
  Pj O O' A A' ->
  Pj O O' B B' ->
  Pj O O' C C' ->
  Sum O E E' A B C ->
  Sum O' E' E A' B' C'.
Proof.
intros O E E' A B C O' A' B' C' HPS [_ [HA [HB HC]]] [_ [HA' [HB' HC']]]
  _ HPjA HPjB HPjC HSum.
apply eqv__sum;
  [repeat split; [intro; apply (par_not_col O E O' E' E); Col|assumption..]|].
apply eqv_trans with O A;
  [apply eqv_sym, eqv_permut, (pars_pj__eqv O E O' E'); assumption|].
apply eqv_trans with B C; [apply (sum__eqv O E E'), HSum|].
apply eqv_permut, eqv_trans with O O'; [apply eqv_sym|];
  apply (pars_pj__eqv O E O' E'); assumption.
Qed.

Lemma double_null_null : forall O E E' A, Sum O E E' A A O -> A = O.
Proof.
intros O E E' A HSum.
symmetry; apply eqv_opp_null, (sum__eqv O E E'), HSum.
Qed.

(* Unused in GeoCoq. *)
Lemma not_null_double_not_null : forall O E E' A C,
  Sum O E E' A A C -> A <> O -> C <> O.
Proof.
intros O E E' A C HSum HAO HCO.
subst C; apply HAO, (double_null_null O E E'), HSum.
Qed.

(* Unused in GeoCoq. *)
Lemma double_not_null_not_nul : forall O E E' A C,
  Sum O E E' A A C -> C <> O -> A <> O.
Proof.
intros O E E' A C HSum HCO HAO.
subst A; apply HCO, eq_sym, (null_vector O O C), (sum__eqv O E E'), HSum.
Qed.

Lemma diff_ar2 : forall O E E' A B AMB,
  Diff O E E' A B AMB -> Ar2 O E E' A B AMB.
Proof.
intros O E E' A B AMB [MB [HOpp HSum]].
destruct (sum_ar2 O E E' MB B O HOpp) as [HNC [_ [HB _]]].
destruct (sum_ar2 O E E' A MB AMB HSum) as [_ [HA [_ HAMB]]].
repeat split; assumption.
Qed.

(** D = A - B if and only if the vector OD is equal to the vector BA. *)

Lemma diff__eqv : forall O E E' A B D, Diff O E E' A B D -> EqV O D B A.
Proof.
intros O E E' A B D [B' [HOpp HSum]].
apply (sum__eqv O E E') in HOpp, HSum.
apply eqv_sym, eqv_comm, eqv_permut, eqv_trans with O B';
  [apply eqv_sym, eqv_permut|]; assumption.
Qed.

Lemma eqv__diff : forall O E E' A B D,
  Ar2 O E E' A B D -> EqV O D B A -> Diff O E E' A B D.
Proof.
intros O E E' A B D [HNC [HA [HB HD]]] HEqV.
destruct (opp_exists O E E' HNC B HB) as [B' HOpp].
exists B'; split; [assumption|].
destruct (sum_ar2 O E E' B' B O HOpp) as [_ [HB' _]].
apply eqv__sum; [repeat split; assumption|].
apply (sum__eqv O E E') in HOpp.
apply eqv_permut, eqv_trans with B O; [assumption|].
apply eqv_permut, eqv_sym, HEqV.
Qed.

Lemma diff_null : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> Diff O E E' A A O.
Proof.
intros O E E' A HNC HA.
apply eqv__diff; [repeat split; [assumption..|Col]|apply eqv_trivial].
Qed.

Lemma diff_exists : forall O E E' A B,
  ~ collinear O E E' -> collinear O E A -> collinear O E B ->
  exists D, Diff O E E' A B D.
Proof.
intros O E E' A B HNC HA HB.
destruct (opp_exists O E E' HNC B HB) as [MB HOpp].
destruct (sum_ar2 O E E' MB B O HOpp) as [_ [HMB _]].
destruct (sum_exists O E E' HNC A MB HA HMB) as [C HSum].
exists C, MB; split; assumption.
Qed.

Lemma diff_uniqueness : forall O E E' A B D1 D2,
  Diff O E E' A B D1 -> Diff O E E' A B D2 -> D1 = D2.
Proof.
intros O E E' A B D1 D2 HDiff1 HDiff2.
apply (vector_construction_uniqueness B A O);
  apply eqv_sym, (diff__eqv O E E' A B); assumption.
Qed.

Lemma diff_A_O : forall O E E' A,
  ~ collinear O E E' -> collinear O E A -> Diff O E E' A O A.
Proof.
intros O E E' A HNC HA.
apply eqv__diff; [repeat split; Col|apply eqv_refl].
Qed.

Lemma diff_O_A : forall O E E' A mA,
  ~ collinear O E E' -> Opp O E E' A mA -> Diff O E E' O A mA.
Proof.
intros O E E' A mA HNC HOpp.
exists mA; split; [assumption|apply (sum_O_B O E E' HNC)].
destruct (sum_ar2 O E E' mA A O HOpp) as [_ [HmA _]]; assumption.
Qed.

Lemma diff_O_A_opp : forall O E E' A mA,
  Diff O E E' O A mA -> Opp O E E' A mA.
Proof.
intros O E E' A mA [A' [HOpp HSum]].
destruct (sum_ar2 O E E' O A' mA HSum) as [HNC _].
rewrite <- (sum_O_B_eq O E E' HNC A' mA HSum); assumption.
Qed.

Lemma diff_uniquenessA : forall O E E' A A' B C,
  Diff O E E' A B C -> Diff O E E' A' B C -> A = A'.
Proof.
intros O E E' A A' B C HDiff1 HDiff2.
apply (vector_construction_uniqueness O C B);
  apply (diff__eqv O E E'); assumption.
Qed.

Lemma diff_uniquenessB : forall O E E' A B B' C,
  Diff O E E' A B C -> Diff O E E' A B' C -> B = B'.
Proof.
intros O E E' A B B' C HDiff1 HDiff2.
apply (vector_construction_uniqueness C A O);
  apply eqv_sym, eqv_permut, (diff__eqv O E E' A); assumption.
Qed.

Lemma diff_null_eq : forall O E E' A B, Diff O E E' A B O -> A = B.
Proof.
intros O E E' A B HDiff.
symmetry; apply (null_vector O), (diff__eqv O E E'), HDiff.
Qed.

Lemma midpoint_opp: forall O E E' A B,
  Ar2 O E E' O A B -> midpoint O A B -> Opp O E E' A B.
Proof.
intros O E E' A B [HNC [_ [HA HB]]] HM.
apply eqv__sum; [repeat split; [assumption..|Col]|].
apply eqv_permut, eqv_comm, mid_eqv, HM.
Qed.

Lemma sum_diff : forall O E E' A B S, Sum O E E' A B S -> Diff O E E' S A B.
Proof.
intros O E E' A B S HSum.
destruct (sum_ar2 O E E' A B S HSum) as [HNC [HA [HB HS]]].
apply eqv__diff; [repeat split; assumption|].
apply eqv_permut, (sum__eqv O E E'), HSum.
Qed.

Lemma diff_sum : forall O E E' A B S, Diff O E E' S A B -> Sum O E E' A B S.
Proof.
intros O E E' A B S HDiff.
destruct (diff_ar2 O E E' S A B HDiff) as [HNC [HS [HA HB]]].
apply eqv__sum; [repeat split; assumption|].
apply eqv_permut, (diff__eqv O E E'), HDiff.
Qed.

Lemma diff_opp : forall O E E' A B AmB BmA,
  Diff O E E' A B AmB -> Diff O E E' B A BmA -> Opp O E E' AmB BmA.
Proof.
intros O E E' A B AmB BmA HDiff1 HDiff2.
destruct (diff_ar2 O E E' A B AmB HDiff1) as [HNC [_ [_ HAmB]]].
destruct (diff_ar2 O E E' B A BmA HDiff2) as [_ [_ [_ HBmA]]].
apply eqv__sum; [repeat split; [assumption..|Col]|].
apply eqv_trans with A B; [apply (diff__eqv O E E'), HDiff2|].
apply eqv_sym, eqv_comm, (diff__eqv O E E'), HDiff1.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_stable : forall O E E' A B C S1 S2,
  A = B -> Sum O E E' A C S1 -> Sum O E E' B C S2 -> S1 = S2.
Proof.
intros O E E' A B C S1 S2 HAB HSum1 HSum2.
subst B; apply (sum_uniqueness O E E' A C); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma diff_stable : forall O E E' A B C D1 D2,
  A = B -> Diff O E E' A C D1 -> Diff O E E' B C D2 -> D1 = D2.
Proof.
intros O E E' A B C D1 D2 HAB HDiff1 HDiff2.
subst B; apply (diff_uniqueness O E E' A C); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma plg_to_sum : forall O E E' A B C,
  Ar2 O E E' A B C -> parallelogramFlat O A C B -> Sum O E E' A B C.
Proof.
intros O E E' A B C HAr2 HPlgf.
apply eqv__sum; [|left; apply plgf__plg]; assumption.
Qed.

Lemma opp_midpoint :
  forall O E E' A MA,
  Opp O E E' A MA ->
  midpoint O A MA.
Proof.
intros O E E' A MA HOpp.
apply l7_2, eqv_mid, eqv_comm, (sum__eqv O E E'), HOpp.
Qed.

Lemma diff_to_plg : forall O E E' A B dBA,
  A <> O \/ B <> O -> Diff O E E' B A dBA -> parallelogramFlat O A B dBA.
Proof.
intros O E E' A B dBA HOr HDiff.
apply diff_sum in HDiff.
destruct (sum_ar2 O E E' A dBA B HDiff) as [HNC _].
apply (sum_cong O E E' HNC); [assumption|].
destruct (eq_dec_points A O) as [|HAO]; [subst A; right|left; assumption].
rewrite (sum_O_B_eq O E E' HNC dBA B HDiff).
destruct HOr as [HOO|HBO]; [exfalso; apply HOO; reflexivity|assumption].
Qed.

Lemma sum3_col : forall O E E' A B C S,
  sum3 O E E' A B C S ->
  ~ collinear O E E' /\ collinear O E A /\ collinear O E B /\
  collinear O E C /\ collinear O E S.
Proof.
intros O E E' A B C S [AB [HSum1 HSum2]].
destruct (sum_ar2 O E E' A B AB HSum1) as [HNC [HA [HB _]]].
destruct (sum_ar2 O E E' AB C S HSum2) as [_ [_ [HC HS]]].
repeat split; assumption.
Qed.

Lemma sum3_permut : forall O E E' A B C S,
  sum3 O E E' A B C S -> sum3 O E E' C A B S.
Proof.
intros O E E' A B C S HSum3.
destruct (sum3_col O E E' A B C S HSum3) as [HNC [HA [_ [HC _]]]].
destruct HSum3 as [AB [HSum1 HSum2]].
destruct (sum_exists O E E' HNC C A HC HA) as [CA HSum3].
exists CA; split; [assumption|].
apply (sum_assoc_1 O E E' C A B CA AB S);
  [assumption..|apply (sum_comm O E E' HNC), HSum2].
Qed.

Lemma sum3_comm_1_2 : forall O E E' A B C S,
  sum3 O E E' A B C S -> sum3 O E E' B A C S.
Proof.
intros O E E' A B C S HSum3.
destruct (sum3_col O E E' A B C S HSum3) as [HNC _].
destruct HSum3 as [AB [HSum1 HSum2]].
exists AB; split; [apply (sum_comm O E E' HNC)|]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum3_comm_2_3 : forall O E E' A B C S,
  sum3 O E E' A B C S -> sum3 O E E' A C B S.
Proof.
intros O E E' A B C S HSum3.
apply sum3_comm_1_2, sum3_permut, HSum3.
Qed.

(* Unused in GeoCoq. *)
Lemma sum3_exists : forall O E E' A B C,
  Ar2 O E E' A B C -> exists S, sum3 O E E' A B C S.
Proof.
intros O E E' A B C [HNC [HA [HB HC]]].
destruct (sum_exists O E E' HNC A B HA HB) as [AB HSum1].
destruct (sum_ar2 O E E' A B AB HSum1) as [_ [_ [_ HAB]]].
destruct (sum_exists O E E' HNC AB C HAB HC) as [S HSum2].
exists S, AB; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum3_uniqueness : forall O E E' A B C S1 S2,
  sum3 O E E' A B C S1 -> sum3 O E E' A B C S2 -> S1 = S2.
Proof.
intros O E E' A B C S1 S2 [AB1 [HSum1 HSum2]] [AB2 [HSum3 HSum4]].
assert (HAB : AB1 = AB2)
  by (apply (sum_uniqueness O E E' A B); assumption).
subst AB2; apply (sum_uniqueness O E E' AB1 C); assumption.
Qed.

Lemma sum4_col : forall O E E' A B C D S,
  Sum4 O E E' A B C D S ->
  ~ collinear O E E' /\ collinear O E A /\ collinear O E B /\
  collinear O E C /\ collinear O E D /\ collinear O E S.
Proof.
intros O E E' A B C D S [ABC [HSum3 HSum]].
destruct (sum3_col O E E' A B C ABC HSum3) as [HNC [HA [HB [HC _]]]].
destruct (sum_ar2 O E E' ABC D S HSum) as [_ [_ [HD HS]]].
repeat split; assumption.
Qed.

Lemma sum22_col : forall O E E' A B C D S,
  sum22 O E E' A B C D S ->
  ~ collinear O E E' /\ collinear O E A /\ collinear O E B /\
  collinear O E C /\ collinear O E D /\ collinear O E S.
Proof.
intros O E E' A B C D S [AB [CD [HSum1 [HSum2 HSum3]]]].
destruct (sum_ar2 O E E' A B AB HSum1) as [HNC [HA [HB _]]].
destruct (sum_ar2 O E E' C D CD HSum2) as [_ [HC [HD _]]].
destruct (sum_ar2 O E E' AB CD S HSum3) as [_ [_ [_ HS]]].
repeat split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_to_sum3 : forall O E E' A B AB X S,
  Sum O E E' A B AB -> Sum O E E' AB X S -> sum3 O E E' A B X S.
Proof.
intros O E E' A B AB X S HSum1 HSum2.
exists AB; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum3_to_sum4 : forall O E E' A B C X ABC S,
  sum3 O E E' A B C ABC -> Sum O E E' ABC X S -> Sum4 O E E' A B C X S.
Proof.
intros O E E' A B C X ABC S HSum3 HSum.
exists ABC; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_A_exists : forall O E E' A AB,
  Ar2 O E E' A AB O -> exists B, Sum O E E' A B AB.
Proof.
intros O E E' A AB [HNC [HA [HAB _]]].
destruct (diff_exists O E E' AB A HNC HAB HA) as [B HDiff].
exists B; apply diff_sum, HDiff.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_B_exists : forall O E E' B AB,
  Ar2 O E E' B AB O -> exists A, Sum O E E' A B AB.
Proof.
intros O E E' B AB [HNC [HB [HAB _]]].
destruct (diff_exists O E E' AB B HNC HAB HB) as [A HDiff].
exists A; apply (sum_comm O E E' HNC), diff_sum, HDiff.
Qed.

Lemma sum4_equiv : forall O E E' A B C D S,
  Sum4 O E E' A B C D S <-> sum22 O E E' A B C D S.
Proof.
intros O E E' A B C D S; split.
- intro HSum4.
  destruct (sum4_col O E E' A B C D S HSum4)
    as [HNC [_ [_ [HC [HD _]]]]].
  destruct HSum4 as [ABC [[AB [HSum1 HSum2]] HSum3]].
  destruct (sum_exists O E E' HNC C D HC HD) as [CD HSum4].
  exists AB, CD; split; [assumption|split; [assumption|]].
  apply (sum_assoc_2 O E E' AB C D ABC CD S); assumption.
- intro HSum22.
  destruct (sum22_col O E E' A B C D S HSum22) as [HNC [_ [_ [HC _]]]].
  destruct HSum22 as [AB [CD [HSum1 [HSum2 HSum3]]]].
  destruct (sum_ar2 O E E' A B AB HSum1) as [_ [_ [_ HAB]]].
  destruct (sum_exists O E E' HNC AB C HAB HC) as [ABC HSum4].
  exists ABC; split; [exists AB; split; assumption|].
  apply (sum_assoc_1 O E E' AB C D ABC CD S); assumption.
Qed.

Lemma sum4_permut: forall O E E' A B C D S,
  Sum4 O E E' A B C D S -> Sum4 O E E' D A B C S.
Proof.
intros O E E' A B C D S HSum4.
destruct (sum4_col O E E' A B C D S HSum4) as [HNC [HA [HB [_ [HD _]]]]].
destruct HSum4 as [ABC [[AB [HSum1 HSum2]] HSum3]].
destruct (sum_exists O E E' HNC D A HD HA) as [DA HSum4].
destruct (sum_ar2 O E E' D A DA HSum4) as [_ [_ [_ HDA]]].
destruct (sum_exists O E E' HNC DA B HDA HB) as [DAB HSum5].
exists DAB; split; [exists DA; split; assumption|].
apply (sum_assoc_1 O E E' D AB C DAB ABC S);
  [apply (sum_assoc_2 O E E' D A B DA AB DAB)
  |assumption
  |apply (sum_comm O E E' HNC)]; assumption.
Qed.

Lemma sum22_permut : forall O E E' A B C D S,
  sum22 O E E' A B C D S -> sum22 O E E' D A B C S.
Proof.
intros O E E' A B C D S HSum22.
apply sum4_equiv, sum4_permut, sum4_equiv, HSum22.
Qed.

(* Unused in GeoCoq. *)
Lemma sum4_comm : forall O E E' A B C D S,
  Sum4 O E E' A B C D S -> Sum4 O E E' B A C D S.
Proof.
intros O E E' A B C D S [ABC [HSum3 HSum]].
exists ABC; split; [apply sum3_comm_1_2|]; assumption.
Qed.

Lemma sum22_comm : forall O E E' A B C D S,
  sum22 O E E' A B C D S -> sum22 O E E' B A C D S.
Proof.
intros O E E' A B C D S HSum22.
destruct (sum22_col O E E' A B C D S HSum22) as [HNC _].
destruct HSum22 as [AB [CD [HSum1 [HSum2 HSum3]]]].
exists AB, CD; split; [apply (sum_comm O E E' HNC)|split]; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_abcd : forall O E E' A B C D AB CD BC AD S,
  Sum O E E' A B AB -> Sum O E E' C D CD -> Sum O E E' B C BC ->
  Sum O E E' A D AD -> Sum O E E' AB CD S ->
  Sum O E E' BC AD S.
Proof.
intros O E E' A B C D AB CD BC AD S HSum1 HSum2 HSum3 HSum4 HSum5.
destruct (sum_ar2 O E E' A B AB HSum1) as [HNC _].
assert (HSum22 : sum22 O E E' B C D A S)
  by (apply sum22_permut, sum22_permut, sum22_permut;
      exists AB, CD; split; [|split]; assumption).
destruct HSum22 as [BC' [DA [HSum6 [HSum7 HSum8]]]].
assert (HBC : BC' = BC) by (apply (sum_uniqueness O E E' B C); assumption).
assert (HAD : DA = AD)
  by (apply (sum_uniqueness O E E' D A);
      [|apply (sum_comm O E E' HNC)]; assumption).
subst; assumption.
Qed.

Lemma sum_diff_diff_a : forall O E E' A B C dBA dCB dCA,
  Diff O E E' B A dBA -> Diff O E E' C B dCB -> Diff O E E' C A dCA ->
  Sum O E E' dCB dBA dCA.
Proof.
intros O E E' A B C dBA dCB dCA HDiff1 HDiff2 HDiff3.
destruct (diff_ar2 O E E' B A dBA HDiff1) as [HNC [_ [_ HdBA]]].
destruct (diff_ar2 O E E' C B dCB HDiff2) as [_ [_ [_ HdCB]]].
destruct (diff_ar2 O E E' C A dCA HDiff3) as [_ [_ [_ HdCA]]].
apply eqv__sum; [repeat split; assumption|].
apply eqv_trans with B C; [apply (diff__eqv O E E'), HDiff2|].
apply eqv_sym, eqv_permut, eqv_trans with O A; [apply eqv_sym|];
  apply eqv_permut, (diff__eqv O E E'); assumption.
Qed.

Lemma sum_diff_diff_b : forall O E E' A B C dBA dCB dCA,
  Diff O E E' B A dBA -> Diff O E E' C B dCB -> Sum O E E' dCB dBA dCA ->
  Diff O E E' C A dCA.
Proof.
intros O E E' A B C dBA dCB dCA HDiff1 HDiff2 HSum.
destruct (diff_ar2 O E E' B A dBA HDiff1) as [HNC [_ [HA _]]].
destruct (diff_ar2 O E E' C B dCB HDiff2) as [_ [HC _]].
destruct (diff_exists O E E' C A HNC HC HA) as [D HDiff3].
rewrite (sum_uniqueness O E E' dCB dBA dCA D);
  [assumption..|apply (sum_diff_diff_a O E E' A B C); assumption].
Qed.

Lemma sum_diff2_diff_sum2_a : forall O E E' A B C X Y Z dXA dYB dZC,
  Sum O E E' A B C -> Sum O E E' X Y Z -> Diff O E E' X A dXA ->
  Diff O E E' Y B dYB -> Sum O E E' dXA dYB dZC ->
  Diff O E E' Z C dZC.
Proof.
intros O E E' A B C X Y Z dXA dYB dZC HSum1 HSum2 HDiff1 HDiff2 HSum3.
destruct (sum_ar2 O E E' A B C HSum1) as [HNC [_ [_ HC]]].
destruct (sum_ar2 O E E' dXA dYB dZC HSum3) as [_ [_ [_ HdZC]]].
destruct (sum_exists O E E' HNC C dZC HC HdZC) as [Z' HSum4].
assert (HSum22 : sum22 O E E' B dYB A dXA Z')
  by (apply sum22_comm, sum22_permut, sum22_comm;
      exists C, dZC; split; [|split]; assumption).
destruct HSum22 as [Y' [X' [HSum5 [HSum6 HSum7]]]].
assert (HY : Y' = Y)
  by (apply (sum_uniqueness O E E' B dYB); [|apply diff_sum]; assumption).
assert (HX : X' = X)
  by (apply (sum_uniqueness O E E' A dXA); [|apply diff_sum]; assumption).
subst X' Y'.
assert (HZ : Z' = Z)
  by (apply (sum_uniqueness O E E' Y X);
      [|apply (sum_comm O E E' HNC)]; assumption).
subst Z'; apply sum_diff, HSum4.
Qed.

Lemma sum_diff2_diff_sum2_b : forall O E E' A B C X Y Z dXA dYB dZC,
  Sum O E E' A B C -> Sum O E E' X Y Z -> Diff O E E' X A dXA ->
  Diff O E E' Y B dYB -> Diff O E E' Z C dZC ->
  Sum O E E' dXA dYB dZC .
Proof.
intros O E E' A B C X Y Z dXA dYB dZC HSum1 HSum2 HDiff1 HDiff2 HDiff3.
destruct (diff_ar2 O E E' X A dXA HDiff1) as [HNC [_ [_ HdXA]]].
destruct (diff_ar2 O E E' Y B dYB HDiff2) as [_ [_ [_ HdYB]]].
destruct (sum_exists O E E' HNC dXA dYB HdXA HdYB) as [D HSum3].
rewrite (diff_uniqueness O E E' Z C dZC D);
  [assumption..|apply (sum_diff2_diff_sum2_a O E E' A B C X Y Z dXA dYB);
                assumption].
Qed.

Lemma sum_opp : forall O E E' X MX, Sum O E E' X MX O -> Opp O E E' X MX.
Proof.
intros O E E' X MX HSum.
apply diff_O_A_opp, sum_diff, HSum.
Qed.

(* Unused in GeoCoq. *)
Lemma sum_diff_diff : forall O E E' AX BX CX AXMBX AXMCX BXMCX,
  Diff O E E' AX BX AXMBX -> Diff O E E' AX CX AXMCX ->
  Diff O E E' BX CX BXMCX ->
  Sum O E E' AXMBX BXMCX AXMCX.
Proof.
intros O E E' AX BX CX AXMBX AXMCX BXMCX HDiff1 HDiff2 HDiff3.
apply (sum_diff_diff_a O E E' CX BX AX); assumption.
Qed.

End T14_sum.

(** Every point involved in a sum or a difference lies on the axis OE of a
    non degenerate grid OEE'; [Ar2] proves such facts. *)

Ltac Ar2 :=
  repeat match goal with
  | H : Sum _ _ _ _ _ _ |- _ => apply sum_ar2 in H
  | H : Diff _ _ _ _ _ _ |- _ => apply diff_ar2 in H
  | H : Ar2 _ _ _ _ _ _ |- _ => destruct H as [? [? [? ?]]]
  end; finish.