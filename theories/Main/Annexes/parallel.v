Require Export GeoCoq.Main.Tarski_dev.Ch12_parallel.

(** Results about parallelism that are not in chapter 12 of SST. *)

Section T12.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma not_par_strict_id : forall A B C,
  ~ parallelNonReflexive A B A C.
Proof. intros A B C [_ HNI]; apply HNI; exists A; split; Col. Qed.

Lemma par_id : forall A B C,
  parallel A B A C -> collinear A B C.
Proof.
intros A B C [HP|[_ [_ [_ HC]]]];
[exfalso; apply (not_par_strict_id A B C HP)|Col].
Qed.

Lemma Par_cases : forall A B C D,
  parallel A B C D \/ parallel B A C D \/ parallel A B D C \/
  parallel B A D C \/ parallel C D A B \/ parallel C D B A \/
  parallel D C A B \/ parallel D C B A ->
  parallel A B C D.
Proof. intros A B C D [HP|[HP|[HP|[HP|[HP|[HP|[HP|HP]]]]]]]; Par. Qed.

Lemma Par_perm : forall A B C D,
  parallel A B C D ->
  parallel A B C D /\ parallel B A C D /\ parallel A B D C /\
  parallel B A D C /\ parallel C D A B /\ parallel C D B A /\
  parallel D C A B /\ parallel D C B A.
Proof. intros A B C D HP; repeat split; Par. Qed.

Lemma Par_strict_cases : forall A B C D,
  parallelNonReflexive A B C D \/ parallelNonReflexive B A C D \/
  parallelNonReflexive A B D C \/ parallelNonReflexive B A D C \/
  parallelNonReflexive C D A B \/ parallelNonReflexive C D B A \/
  parallelNonReflexive D C A B \/ parallelNonReflexive D C B A ->
  parallelNonReflexive A B C D.
Proof. intros A B C D [HP|[HP|[HP|[HP|[HP|[HP|[HP|HP]]]]]]]; Par. Qed.

Lemma Par_strict_perm : forall A B C D,
  parallelNonReflexive A B C D ->
  parallelNonReflexive A B C D /\ parallelNonReflexive B A C D /\
  parallelNonReflexive A B D C /\ parallelNonReflexive B A D C /\
  parallelNonReflexive C D A B /\ parallelNonReflexive C D B A /\
  parallelNonReflexive D C A B /\ parallelNonReflexive D C B A.
Proof. intros A B C D HP; repeat (split; Par). Qed.

(* Unused in GeoCoq. *)
Lemma perp_dec : forall A B C D,
  perpendicular A B C D \/ ~ perpendicular A B C D.
Proof.
intros A B C D.
destruct (col_dec A B C) as [HC|HNC].
- destruct (perp_in_dec C A B C D) as [HP|HNP];
  [left; apply (l8_14_2_1a C), HP|right].
  intro HP; apply HNP, perp_in_right_comm, (l8_15_1 A B D C); [Col|Perp].
- destruct (l8_18_existence A B C HNC) as [P [HC1 HP1]].
  destruct (perp_distinct A B C P HP1) as [HAB HCP].
  destruct (eq_dec_points C D) as [|HCD].
  + subst D; right; intro HP.
    destruct (perp_distinct A B C C HP) as [_ HCC]; apply HCC; reflexivity.
  + destruct (col_dec P C D) as [HC2|HNC2].
    * left; apply (perp_col1 _ _ _ P); [exact HCD|exact HP1|Col].
    * right; intro HP; apply HNC2.
      apply col_permutation_2, (cop_perp2__col _ _ _ A B);
      [Cop|apply perp_sym, HP|apply perp_sym, HP1].
Qed.

Lemma col_perp2_ncol__col : forall X1 X2 Y1 Y2 A B,
  perpendicular X1 X2 A B -> perpendicular Y1 Y2 A B ->
  collinear X1 Y1 Y2 -> ~ collinear X1 A B ->
  collinear X2 Y1 Y2.
Proof.
intros X1 X2 Y1 Y2 A B HP1 HP2 HC HNC.
assert (HCop1 : Coplanar A B X2 Y1).
  {
  destruct (eq_dec_points X1 Y1) as [|HX1Y1]; [subst Y1; Cop|].
  assert (HP3 : perpendicular Y1 X1 A B)
    by (apply (perp_col _ Y2); [apply swap_diff, HX1Y1|exact HP2|Col]).
  apply (coplanar_trans_1 X1); Cop.
  }
assert (HCop2 : Coplanar A B X2 Y2).
  {
  destruct (eq_dec_points X1 Y2) as [|HX1Y2]; [subst Y2; Cop|].
  assert (HP3 : perpendicular Y2 X1 A B) by (apply (perp_col _ Y1); Col; Perp).
  apply (coplanar_trans_1 X1); Cop.
  }
apply (col_cop2_perp2__col X1 X2 Y1 Y2 A B); assumption.
Qed.

Lemma parallel_existence1 : forall A B P,
  A <> B -> exists Q, parallel A B P Q.
Proof.
intros A B P HAB.
destruct (parallel_existence A B P HAB) as [C [D [HCD [HP HC]]]].
destruct (eq_dec_points C P) as [|HCP]; [subst C; exists D; exact HP|].
exists C; apply par_right_comm, (par_col_par A B C D P); Col.
Qed.

Lemma par_not_col : forall A B C D X,
  parallelNonReflexive A B C D -> collinear X A B -> ~ collinear X C D.
Proof. intros A B C D X [_ HNI] HC1 HC2; apply HNI; exists X; split; Col. Qed.

Lemma not_strict_par1 : forall A B C D X,
  parallel A B C D -> collinear A B X -> collinear C D X -> collinear A B C.
Proof.
intros A B C D X [[_ HNI]|[HAB [HCD [HC1 HC2]]]] HC3 HC4.
- exfalso; apply HNI; exists X; split; Col.
- ColR.
Qed.

Lemma not_strict_par2 : forall A B C D X,
  parallel A B C D -> collinear A B X -> collinear C D X -> collinear A B D.
Proof.
intros A B C D X HP HC1 HC2.
apply (not_strict_par1 A B D C X); [apply par_right_comm, HP|exact HC1|Col].
Qed.

Lemma not_strict_par : forall A B C D X,
  parallel A B C D -> collinear A B X -> collinear C D X ->
  collinear A B C /\ collinear A B D.
Proof.
intros A B C D X HP HC1 HC2.
split; [apply (not_strict_par1 A B C D X)|apply (not_strict_par2 A B C D X)];
assumption.
Qed.

Lemma col2_par__col4 : forall A B C D X,
  parallel A B C D -> collinear A B X -> collinear C D X ->
  collinear A B C /\ collinear A B D /\ collinear A C D /\ collinear B C D.
Proof.
intros A B C D X HP HC1 HC2.
destruct (not_strict_par A B C D X HP HC1 HC2) as [HC3 HC4].
destruct (not_strict_par C D A B X) as [HC5 HC6];
[apply par_symmetry, HP|exact HC2|exact HC1|].
repeat split; Col.
Qed.

(* Unused in GeoCoq. *)
Lemma not_par_not_col : forall A B C,
  A <> B -> A <> C -> ~ parallel A B A C -> ~ collinear A B C.
Proof. intros A B C HAB HAC HNP HC; apply HNP; right; repeat split; Col. Qed.

(* Unused in GeoCoq. *)
Lemma not_par_inter_uniqueness : forall A B C D X Y,
  A <> B -> C <> D -> ~ parallel A B C D ->
  collinear A B X -> collinear C D X -> collinear A B Y -> collinear C D Y ->
  X = Y.
Proof.
intros A B C D X Y HAB HCD HNP HC1 HC2 HC3 HC4.
destruct (eq_dec_points C Y) as [|HCY].
- subst Y; destruct (eq_dec_points C X) as [|HCX]; [subst X; reflexivity|].
  apply (l6_21 C D A B); [|exact HAB|Col..].
  intro HC; apply HNP; right; repeat split; ColR.
- apply (l6_21 A B C D); [|exact HCD|Col..].
  intro HC; apply HNP; right; repeat split; ColR.
Qed.

Lemma inter_uniqueness_not_par : forall A B C D P,
  ~ collinear A B C -> collinear A B P -> collinear C D P ->
  ~ parallel A B C D.
Proof.
intros A B C D P HNC HC1 HC2 [[_ HNI]|[HAB [HCD [HC3 HC4]]]].
- apply HNI; exists P; split; Col.
- apply HNC; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma col_not_col_not_par : forall A B C D,
  (exists P, collinear A B P /\ collinear C D P) ->
  (exists Q, collinear C D Q /\ ~ collinear A B Q) -> ~ parallel A B C D.
Proof.
intros A B C D [P [HP1 HP2]] [Q [HQ1 HQ2]] [[_ HNI]|[HAB [HCD [HC1 HC2]]]].
- apply HNI; exists P; split; Col.
- apply HQ2, (col3 C D); Col.
Qed.

Lemma par_distincts : forall A B C D,
  parallel A B C D -> (parallel A B C D /\ A <> B /\ C <> D).
Proof. intros A B C D HP; split; [easy|assert_diffs; easy]. Qed.

Lemma par_not_col_strict : forall A B C D P,
  parallel A B C D -> collinear C D P -> ~ collinear A B P ->
  parallelNonReflexive A B C D.
Proof.
intros A B C D P [HP|[_ [HCD [HC1 HC2]]]] HC HNC; [exact HP|].
exfalso; apply HNC, (col3 C D); Col.
Qed.

Lemma col_cop_perp2__pars : forall P Q A B C D,
  ~ collinear A B P -> collinear C D P -> Coplanar A B C D ->
  perpendicular A B P Q -> perpendicular C D P Q ->
  parallelNonReflexive A B C D.
Proof.
intros P Q A B C D HNC HC HCop HP1 HP2.
apply (par_not_col_strict _ _ _ _ P); [|exact HC|exact HNC].
destruct (perp_distinct A B P Q HP1) as [HAB HPQ].
destruct (perp_distinct C D P Q HP2) as [HCD _].
assert (HCop1 : Coplanar A B C P) by (apply (col_cop__cop _ _ _ D); Col).
assert (HCop2 : Coplanar A B D P) by (apply (col_cop__cop _ _ _ C); Col; Cop).
apply (l12_9 _ _ _ _ P Q); [..|exact HP1|exact HP2]; apply coplanar_perm_2;
[apply (coplanar_trans_1 B)|apply (coplanar_trans_1 B)
|apply (coplanar_trans_1 A)|apply (coplanar_trans_1 A)]; Col; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma all_one_side_par_strict : forall A B C D,
  C <> D -> (forall P, collinear C D P -> sameSide A B C P) ->
  parallelNonReflexive A B C D.
Proof.
intros A B C D HCD HOS; split; [apply os__coplanar, HOS; Col|].
intros [X [HX1 HX2]].
destruct (HOS X) as [M [_ [HNC _]]]; [Col|].
apply HNC, HX1.
Qed.

Lemma par_col_par_2 : forall A B C D P,
  A <> P -> collinear A B P -> parallel A B C D -> parallel A P C D.
Proof.
intros A B C D P HAP HC HP.
apply par_symmetry, (par_col_par C D A B P);
[exact HAP|apply par_symmetry, HP|exact HC].
Qed.

Lemma par_col2_par : forall A B C D E F,
  E <> F -> parallel A B C D -> collinear C D E -> collinear C D F ->
  parallel A B E F.
Proof.
intros A B C D E F HEF HP HC1 HC2.
assert (HCD := par_neq2 A B C D HP).
destruct (eq_dec_points C E) as [|HCE].
- subst E; apply (par_col_par _ _ _ D); assumption.
- apply (par_col_par _ _ _ C); [exact HEF| |ColR].
  apply par_right_comm, (par_col_par _ _ _ D); assumption.
Qed.

Lemma par_col2_par_bis : forall A B C D E F,
  E <> F -> parallel A B C D -> collinear E F C -> collinear E F D ->
  parallel A B E F.
Proof.
intros A B C D E F HEF HP HC1 HC2.
apply (par_col2_par A B C D E F); [exact HEF|exact HP|ColR|ColR].
Qed.

Lemma par_strict_col_par_strict : forall A B C D E,
  C <> E -> parallelNonReflexive A B C D -> collinear C D E ->
  parallelNonReflexive A B C E.
Proof.
intros A B C D E HCE HP HC.
assert (HP' : parallel C E A B).
  {
  apply (par_col_par_2 _ D); [exact HCE|exact HC|].
  apply par_symmetry; left; exact HP.
  }
destruct HP' as [HP'|[_ [_ [HC1 _]]]]; [apply par_strict_symmetry, HP'|].
exfalso; apply (par_strict_not_col_1 A B C D HP); Col.
Qed.

Lemma par_strict_col2_par_strict : forall A B C D E F,
  E <> F -> parallelNonReflexive A B C D ->
  collinear C D E -> collinear C D F ->
  parallelNonReflexive A B E F.
Proof.
intros A B C D E F HEF HP HC1 HC2.
destruct (par_strict_distinct A B C D HP) as [_ [_ [_ [_ [_ HCD]]]]].
destruct HP as [HCop HNI].
split; [apply (col2_cop__cop _ _ C D); assumption|].
intros [X [HX1 HX2]]; apply HNI; exists X; split; [exact HX1|].
apply col_permutation_2, (colx E F); Col.
Qed.

Lemma line_dec : forall B1 B2 C1 C2,
  (collinear C1 B1 B2 /\ collinear C2 B1 B2) \/
  ~ (collinear C1 B1 B2 /\ collinear C2 B1 B2).
Proof.
intros B1 B2 C1 C2.
destruct (col_dec C1 B1 B2) as [|]; destruct (col_dec C2 B1 B2) as [|]; tauto.
Qed.

Lemma par_distinct : forall A B C D,
  parallel A B C D -> A <> B /\ C <> D.
Proof.
intros A B C D HP.
split; [apply (par_neq1 A B C D HP)|apply (par_neq2 A B C D HP)].
Qed.

Lemma par_col4__par : forall A B C D E F G H,
  E <> F -> G <> H -> parallel A B C D ->
  collinear A B E -> collinear A B F -> collinear C D G -> collinear C D H ->
  parallel E F G H.
Proof.
intros A B C D E F G H HEF HGH HP HC1 HC2 HC3 HC4.
apply (par_col2_par _ _ C D); [exact HGH| |exact HC3|exact HC4].
apply par_symmetry, (par_col2_par _ _ A B); Par.
Qed.

Lemma par_strict_col4__par_strict : forall A B C D E F G H,
  E <> F -> G <> H -> parallelNonReflexive A B C D ->
  collinear A B E -> collinear A B F -> collinear C D G -> collinear C D H ->
  parallelNonReflexive E F G H.
Proof.
intros A B C D E F G H HEF HGH HP HC1 HC2 HC3 HC4.
apply (par_strict_col2_par_strict _ _ C D); [exact HGH| |exact HC3|exact HC4].
apply par_strict_symmetry, (par_strict_col2_par_strict _ _ A B); Par.
Qed.

Lemma par_strict_one_side : forall A B C D P,
  parallelNonReflexive A B C D -> collinear C D P -> sameSide A B C P.
Proof.
intros A B C D P HP HC.
destruct (eq_dec_points C P) as [|HCP].
- subst P; apply one_side_reflexivity.
  intro HC'; apply (par_strict_not_col_1 A B C D HP); Col.
- apply l12_6, (par_strict_col_par_strict _ _ _ D); assumption.
Qed.

Lemma par_strict_all_one_side : forall A B C D,
  parallelNonReflexive A B C D ->
  (forall P, collinear C D P -> sameSide A B C P).
Proof. intros A B C D HP P HC; apply (par_strict_one_side A B C D P HP HC). Qed.

Lemma inter_distincts : forall A B C D X,
  Inter A B C D X -> A <> B /\ C <> D.
Proof.
intros A B C D X [HCD [[P [_ HNC]] _]].
split; [intro; subst B; apply HNC; Col|exact HCD].
Qed.

(* Unused in GeoCoq. *)
Lemma inter_trivial : forall A B X,
  ~ collinear A B X -> Inter A X B X X.
Proof.
intros A B X HNC.
split; [intro; subst X; apply HNC; Col|].
split; [exists B; split; [Col|intro; apply HNC; Col]|split; Col].
Qed.

(* Unused in GeoCoq. *)
Lemma inter_sym : forall A B C D X,
  Inter A B C D X -> Inter C D A B X.
Proof.
intros A B C D X [HCD [[P [HP1 HP2]] [HC1 HC2]]].
assert (HAB : A <> B) by (intro; subst B; apply HP2; Col).
split; [exact HAB|split; [|split; Col]].
destruct (eq_dec_points A X) as [|HAX].
- subst X; exists B; split; [Col|intro; apply HP2; ColR].
- exists A; split; [Col|intro; apply HP2; ColR].
Qed.

Lemma inter_left_comm : forall A B C D X,
  Inter A B C D X -> Inter B A C D X.
Proof.
intros A B C D X [HCD [[P [HP1 HP2]] [HC1 HC2]]].
split; [exact HCD|split; [exists P; split; Col|split; Col]].
Qed.

Lemma inter_right_comm : forall A B C D X,
  Inter A B C D X -> Inter A B D C X.
Proof.
intros A B C D X [HCD [[P [HP1 HP2]] [HC1 HC2]]].
split; [apply swap_diff, HCD|split; [exists P; split; Col|split; Col]].
Qed.

(* Unused in GeoCoq. *)
Lemma inter_comm : forall A B C D X,
  Inter A B C D X -> Inter B A D C X.
Proof. intros A B C D X HI; apply inter_left_comm, inter_right_comm, HI. Qed.

Lemma par_two_sides_two_sides : forall A B C D,
  parallel A B C D -> oppositeSides B D A C -> oppositeSides A C B D.
Proof.
intros A B C D [HP|[_ [_ [HC1 HC2]]]] HTS;
[|exfalso; destruct HTS as [_ [HNC _]]; apply HNC; Col].
destruct HTS as [_ [_ [T [HT HB]]]].
split; [intro; apply (par_strict_not_col_1 A B C D HP); Col|].
split; [intro; apply (par_strict_not_col_3 A B C D HP); Col|].
exists T; split; [apply bet_col in HB; Col|].
destruct HT as [HB'|[HB'|HB']]; [| |Between].
- destruct (outer_pasch C D T A B) as [X [HX1 HX2]]; [Between|Between|].
  exfalso; destruct HP as [_ HNI]; apply HNI; exists X; split; Col.
- destruct (outer_pasch A B T C D HB HB') as [X [HX1 HX2]].
  exfalso; destruct HP as [_ HNI]; apply HNI; exists X; split; Col.
Qed.

Lemma par_one_or_two_sides : forall A B C D,
  parallelNonReflexive A B C D ->
  oppositeSides A C B D /\ oppositeSides B D A C \/
  sameSide A C B D /\ sameSide B D A C.
Proof.
intros A B C D HP.
destruct (two_sides_dec A C B D) as [HTS|HNTS].
- left; split; [exact HTS|].
  apply par_two_sides_two_sides; [apply par_comm; left; exact HP|exact HTS].
- right; destruct (par_strict_not_cols A B C D HP) as [HNC1 [HNC2 [HNC3 HNC4]]].
  assert (HCop : Coplanar A B C D) by (destruct HP as [HCop _]; exact HCop).
  split.
  + apply cop_nts__os; [Cop|Col|Col|exact HNTS].
  + apply cop_nts__os; [Cop|Col|Col|].
    intro HTS; apply HNTS, par_two_sides_two_sides; [left; exact HP|exact HTS].
Qed.

Lemma acute_col_perp__out : forall A B C A',
  acute A B C -> collinear B C A' -> perpendicular B C A A' -> onRay B A' C.
Proof.
intros A B C A' HAcute HC HP.
destruct (perp_not_col2 B C A A' HP) as [HNC1|HNC1]; [|contradiction].
destruct (l10_15 B C B A) as [B' [HP' HOS]]; [Col|Col|].
destruct (perp_distinct B C B' B HP') as [HBC HB'B].
assert (HAB : A <> B) by (intro; subst A; apply HNC1; Col).
assert (HNC2 : ~ collinear B' B C) by (apply per_not_col; [auto|auto|Perp]).
assert (HNC3 : ~ collinear B B' A).
  {
  intro HC'; apply (nlta A B C), acute_per__lta; [exact HAcute|auto|auto|].
  apply (l8_3 B'); [Perp|auto|Col].
  }
assert (HPs : parallelNonReflexive B B' A A').
  {
  apply (par_not_col_strict _ _ _ _ A); [|Col|exact HNC3].
  apply (l12_9 _ _ _ _ B C); [Cop..|Perp|Perp].
  }
assert (HNC4 := par_strict_not_col_4 B B' A A' HPs).
apply (col_one_side_out _ B'); [Col|].
apply (one_side_transitivity _ _ _ A); [apply l12_6; Par|].
apply invert_one_side, in_angle_one_side; [Col|Col|].
apply l11_24, lea_in_angle; [|Side].
apply lta_comm, acute_per__lta; [exact HAcute|auto|auto|Perp].
Qed.

Lemma acute_col_perp__out_1 : forall A B C A',
  acute A B C -> collinear B C A' -> perpendicular B A A A' -> onRay B A' C.
Proof.
intros A B C A' HAcute HC HP.
destruct (acute_distincts A B C HAcute) as [HAB HCB].
destruct (perp_distinct B A A A' HP) as [_ HAA'].
destruct (segment_construction A B A B) as [A0 [HA1 HA2]].
destruct (segment_construction C B C B) as [C0 [HC1 HC2]].
assert (HA0B : A0 <> B) by (intro; treat_equalities; auto).
assert (HC0B : C0 <> B) by (intro; treat_equalities; auto).
assert (HNC : ~ collinear B A A') by (apply per_not_col; [auto|auto|Perp]).
assert (HA'B : A' <> B) by (intro; subst A'; apply HNC; Col).
apply (l6_2 _ _ C0); [auto|auto|auto| |exact HC1].
apply not_out_bet; [ColR|].
intro HO; apply (not_bet_and_out A B A0); split; [exact HA1|].
apply (acute_col_perp__out A').
- apply acute_sym, (acute_conga__acute A B C); [exact HAcute|].
  apply l11_14; [exact HA1|auto|auto| |auto|auto].
  apply between_symmetry, (bet_out__bet C0); [Between|apply l6_6, HO].
- Col.
- apply perp_right_comm, (perp_col _ A); [auto|exact HP|Col].
Qed.

Lemma conga_cop_inangle_per2__inangle : forall A B C P T,
  rightAngle A B C -> insideAngle T A B C -> congruentAngles P B A P B C ->
  rightAngle B P T -> Coplanar A B C P ->
  insideAngle P A B C.
Proof.
intros A B C P T HPer HIn HConga HPerP HCop.
destruct (eq_dec_points P T) as [|HPT]; [subst T; exact HIn|].
destruct (conga_distinct P B A P B C HConga) as [_ [HPB [HAB [_ HCB]]]].
destruct (inangle_distincts A B C T HIn) as [_ [_ HTB]].
destruct (angle_bisector A B C) as [P' [HIn' HConga']]; [auto|auto|].
destruct (inangle_distincts A B C P' HIn') as [_ [_ HP'B]].
assert (HAcute : acute P' B A)
  by (apply acute_sym, (conga_inangle_per__acute _ _ C); assumption).
assert (HNCol1 : ~ collinear A B C) by (apply per_not_col; auto).
assert (HCol : collinear B P P').
  {
  apply (conga2_cop2__col A B C);
  [intro; apply HNCol1; Col|exact HConga|exact HConga'
  |apply (coplanar_trans_1 C); Cop; Col|apply (coplanar_trans_1 A); Cop].
  }
apply (l11_25 P' A B C A C P); [exact HIn'|apply out_trivial; auto
                               |apply out_trivial; auto|].
apply (acute_col_perp__out T); [|Col|].
- apply (acute_lea_acute _ _ _ P' B A); [exact HAcute|].
  assert (HNCol2 : ~ collinear P' B A).
    {
    intro HC; apply HNCol1.
    assert (HC' : collinear P' B C)
      by (apply (col_conga_col P' B A); assumption).
    ColR.
    }
  assert (HCop' : Coplanar A B T P')
    by (apply (coplanar_trans_1 C); Cop; Col).
  destruct (col_dec T B P') as [HC|HNC].
  + apply l11_31_1; [|auto|auto].
    apply (col_one_side_out _ A); [Col|].
    apply invert_one_side, (inangle_one_side _ _ C);
    [Col| |Col|exact HIn|exact HIn'].
    assert (HNC3 : ~ collinear B P T) by (apply per_not_col; auto).
    intro HC'; apply HNCol2; ColR.
  + destruct (cop__one_or_two_sides B P' A T) as [HTS|HOS];
    [Cop|Col|Col| |].
    * apply (l11_30 P' B T P' B C); [|CongA|CongA].
      apply inangle__lea, (in_angle_trans2 A); [|exact HIn].
      apply os_ts__inangle; [exact HTS|].
      apply invert_one_side, (inangle_one_side _ _ C);
      [Col| |Col|exact HIn|exact HIn'].
      intro HC; apply HNCol1, bet_col, (bet_in_angle_bet _ _ _ T);
      [|exact HIn].
      apply (col_two_sides_bet _ P'); Col.
    * apply lea_left_comm, inangle__lea.
      destruct (col_dec B A T) as [HC|HNC'].
      -- apply out341__inangle; [auto|].
         apply (col_one_side_out _ P'); assumption.
      -- apply os2__inangle; [exact HOS|].
         apply invert_one_side, (inangle_one_side _ _ C); Col.
- apply (perp_col _ P); [auto| |exact HCol].
  apply perp_right_comm, per_perp; auto.
Qed.

Lemma perp_not_par : forall A B X Y,
  perpendicular A B X Y -> ~ parallel A B X Y.
Proof.
intros A B X Y HP HPar.
assert (HP' := HP); destruct HP' as [P HPin].
assert (HPin' := HPin); destruct HPin' as [_ [_ [HC1 [HC2 _]]]].
destruct HPar as [[_ HNI]|[HAB [HXY [HC3 HC4]]]].
- apply HNI; exists P; split; Col.
- destruct (eq_dec_points A Y) as [|HAY].
  + subst Y.
    assert (HPA : P = A) by (apply (l8_14_2_1b P A B X A A HPin); Col).
    subst P.
    assert (HPer : rightAngle B A X)
      by (apply perp_in_per, perp_in_comm, HPin).
    apply (per_not_col B A X); [auto|auto|exact HPer|Col].
  + apply (l8_16_1 A B X A Y); [ColR|Col|exact HP|ColR].
Qed.

Lemma cong_conga_perp : forall A B C P,
  oppositeSides B P A C -> congruent A B C B -> congruentAngles A B P C B P ->
  perpendicular A C B P.
Proof.
intros A B C P HTS HC HCA.
assert (HTS' := HTS); destruct HTS' as [HNC1 [HNC2 [T [HT HB]]]].
assert (HBP : B <> P) by (intro; subst P; apply HNC1; Col).
assert (HAB : A <> B) by (intro; subst B; apply HNC1; Col).
assert (HCB : C <> B) by (intro; subst C; apply HNC2; Col).
assert (HAC : A <> C) by (intro; treat_equalities; apply HNC1; Col).
destruct (bet_dec A B C) as [HB'|HNB].
- assert (HPer : rightAngle P B A)
    by (apply (l11_18_2 P B A C); [exact HB'|CongA]).
  apply perp_right_comm, (col_per_perp P B A C);
  [auto|auto|auto|Col|exact HPer].
- assert (HBT : B <> T) by (intro; subst T; contradiction).
  assert (HCA' : congruentAngles T B A T B C).
    {
    destruct HT as [HT|[HT|HT]].
    - apply (l11_13 P B A P B C T T); [apply conga_comm, HCA|Between|auto
                                      |Between|auto].
    - apply conga_comm, (l11_10 A B P C B P);
      [exact HCA|apply out_trivial; auto|apply l6_6, bet_out; auto
      |apply out_trivial; auto|apply l6_6, bet_out; auto].
    - apply conga_comm, (l11_10 A B P C B P);
      [exact HCA|apply out_trivial; auto|apply bet_out_1; auto
      |apply out_trivial; auto|apply bet_out_1; auto].
    }
  assert (HC' : congruent T A T C)
    by (apply (cong2_conga_cong T B A T B C); [exact HCA'|Cong|Cong]).
  assert (HM : midpoint T A C) by (split; [exact HB|Cong]).
  assert (HTA : T <> A) by (intro; treat_equalities; auto).
  assert (HPer : rightAngle B T A) by (exists C; split; [exact HM|Cong]).
  apply perp_sym, (perp_col B T A C P); [exact HBP| |Col].
  apply perp_sym, (col_per_perp B T A C); [exact HBT|auto|auto|Col|exact HPer].
Qed.

Lemma perp_inter_exists : forall A B C D,
  perpendicular A B C D -> exists P, collinear A B P /\ collinear C D P.
Proof.
intros A B C D [P [_ [_ [HC1 [HC2 _]]]]].
exists P; split; Col.
Qed.

Lemma perp_inter_perp_in : forall A B C D,
  perpendicular A B C D ->
  exists P, collinear A B P /\ collinear C D P /\ perpendicularAt P A B C D.
Proof.
intros A B C D HP.
destruct (perp_inter_exists A B C D HP) as [P [HC1 HC2]].
exists P; split; [Col|split; [Col|apply l8_14_2_1b_bis; Col]].
Qed.

End T12.

Section T12_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Lemma l12_9_2D : forall A1 A2 B1 B2 C1 C2,
  perpendicular A1 A2 C1 C2 -> perpendicular B1 B2 C1 C2 ->
  parallel A1 A2 B1 B2.
Proof.
intros A1 A2 B1 B2 C1 C2; apply l12_9; apply all_coplanar.
Qed.

End T12_2D.