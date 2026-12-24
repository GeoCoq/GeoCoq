From Stdlib Require Import Setoid.
From Stdlib Require Import Classes.Morphisms.
From Stdlib Require Import Classes.Morphisms_Prop.
Require Import GeoCoq.Axioms.gupta_inspired_variant_axioms.
Require Import GeoCoq.Main.Meta_theory.Models.gupta_inspired_to_tarski.
Require Import GeoCoq.Coinc.tactics_axioms.
Require Import GeoCoq.Coinc.ColR.
Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_3.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.
Require Import GeoCoq.Axioms.hilbert_axioms.

Section Hilbert_2D_to_Tarski_2D.

Context {Hi : Hilbert_neutral_dimensionless}.

(** Tarski's betweenness is not strict: *)

Definition betweenNonStrict A B C := BetH A B C \/ A = B \/ B = C.

Lemma betH_distincts : forall A B C,
  BetH A B C -> A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C HBet.
assert (HNBet := between_only_one A B C HBet).
assert (HNBet' := between_only_one C B A (between_comm A B C HBet)).
repeat split.
- intro; subst B; apply HNBet', HBet.
- intro; subst C; apply HNBet, between_comm, HBet.
- apply (between_diff A B C HBet).
Qed.

(** Hilbert's congruence is 'defined' only for non degenerated segments,
    while Tarski's segment congruence allows the null segment. *)

Lemma congH_perm : forall A B, A <> B -> CongH A B B A.
Proof.
intros A B HAB.
destruct (line_existence A B HAB) as [l [HAl HBl]].
destruct (cong_existence A B A B l HAB HAB HAl HBl) as [B' [_ [_ HCong]]].
apply cong_pseudo_transitivity with A B'; [assumption|apply cong_permr, HCong].
Qed.

Lemma congH_refl : forall A B, A <> B -> CongH A B A B.
Proof.
intros A B HAB.
apply cong_pseudo_transitivity with B A; apply congH_perm; auto.
Qed.

Lemma congH_sym : forall A B C D, A <> B -> CongH A B C D -> CongH C D A B.
Proof.
intros A B C D HAB HCong.
apply (cong_pseudo_transitivity A B C D A B HCong), congH_refl, HAB.
Qed.

Global Instance IncidL_morphism' : Proper (eq ==> EqL ==> iff) IncidL.
Proof.
apply proper_sym_impl_iff_2;
[apply eq_Symmetric|apply (Equivalence.equiv_symmetric EqL_Equiv)|].
intros A B HAB l m Hlm HAl; subst B; apply IncidL_morphism with l; assumption.
Defined.

Global Instance IncidP_morphism' : Proper (eq ==> EqP ==> iff) IncidP.
Proof.
apply proper_sym_impl_iff_2;
[apply eq_Symmetric|apply (Equivalence.equiv_symmetric EqP_Equiv)|].
intros A B HAB p q Hpq HAp; subst B; apply IncidP_morphism with p; assumption.
Defined.

Lemma colH_permut_231 : forall A B C, ColH A B C -> ColH B C A.
Proof.
intros A B C [l [HAl [HBl HCl]]]; exists l; repeat split; assumption.
Qed.

Lemma colH_permut_312 : forall A B C, ColH A B C -> ColH C A B.
Proof.
intros A B C HCol; apply colH_permut_231, colH_permut_231, HCol.
Qed.

Lemma colH_permut_213 : forall A B C, ColH A B C -> ColH B A C.
Proof.
intros A B C [l [HAl [HBl HCl]]]; exists l; repeat split; assumption.
Qed.

Lemma colH_permut_132 : forall A B C, ColH A B C -> ColH A C B.
Proof.
intros A B C HCol; apply colH_permut_213, colH_permut_312, HCol.
Qed.

Lemma colH_permut_321 : forall A B C, ColH A B C -> ColH C B A.
Proof.
intros A B C HCol; apply colH_permut_132, colH_permut_312, HCol.
Qed.

Lemma other_point_exists : forall A : Point, exists B, A <> B.
Proof.
intros A.
destruct lower_dim_2 as [HPQ _].
destruct (eq_dec_pointsH A PP) as [|HAP]; [subst; exists PQ|exists PP];
assumption.
Qed.

Lemma colH_trivial111 : forall A, ColH A A A.
Proof.
intros A.
destruct (other_point_exists A) as [B HAB].
destruct (line_existence A B HAB) as [l [HAl HBl]].
exists l; repeat split; assumption.
Qed.

Lemma colH_trivial112 : forall A B, ColH A A B.
Proof.
intros A B.
destruct (eq_dec_pointsH A B) as [|HAB]; [subst; apply colH_trivial111|].
destruct (line_existence A B HAB) as [l [HAl HBl]].
exists l; repeat split; assumption.
Qed.

Lemma colH_trivial122 : forall A B, ColH A B B.
Proof.
intros A B.
destruct (eq_dec_pointsH A B) as [|HAB]; [subst; apply colH_trivial111|].
destruct (line_existence A B HAB) as [l [HAl HBl]].
exists l; repeat split; assumption.
Qed.

Lemma colH_trivial121 : forall A B, ColH A B A.
Proof.
intros A B.
destruct (eq_dec_pointsH A B) as [|HAB]; [subst; apply colH_trivial111|].
destruct (line_existence A B HAB) as [l [HAl HBl]].
exists l; repeat split; assumption.
Qed.

Hint Resolve colH_trivial121 colH_trivial122 colH_trivial112 colH_trivial111
             colH_permut_231 colH_permut_312 colH_permut_321 colH_permut_213
             colH_permut_132 colH_permut_231 : colH.

Ltac ColH := auto 3 with colH.

Ltac line_col A B C :=
  match goal with
  | H1 : IncidL A ?l, H2 : IncidL B ?l, H3 : IncidL C ?l |- _ =>
      let HH := fresh in
      assert (ColH A B C) by (unfold ColH; exists l; repeat split; auto); auto
  end.

Ltac col_line H l :=
  assert (HH := H); unfold ColH in HH; destruct HH as [l HH]; spliter.

Ltac lines_eq l m :=
  match goal with
  | H0 : ?X1 <> ?X2, H1 : IncidL ?X1 l, H2 : IncidL ?X1 m,
    H3 : IncidL ?X2 l, H4 : IncidL ?X2 m |- _ =>
      let HH := fresh in
      assert (HH : EqL l m) by (apply (line_uniqueness X1 X2 l m); auto);
      rewrite <- HH in *; clean_duplicated_hyps
  end.

Lemma colH_dec : forall A B C, ColH A B C \/ ~ ColH A B C.
Proof.
intros A B C.
destruct (eq_dec_pointsH A B) as [|HAB]; [subst; left; apply colH_trivial112|].
destruct (line_existence A B HAB) as [l [HAl HBl]].
destruct (IncidL_dec C l) as [HCl|HNCl];
[left; exists l; repeat split; assumption|right].
intros [m [HAm [HBm HCm]]]; apply HNCl.
rewrite (line_uniqueness A B l m HAB); assumption.
Qed.

Lemma colH_trans : forall X Y A B C,
  X <> Y -> ColH X Y A -> ColH X Y B -> ColH X Y C -> ColH A B C.
Proof.
intros X Y A B C HXY [l [HXl [HYl HAl]]] [m [HXm [HYm HBm]]]
       [o [HXo [HYo HCo]]].
exists l; repeat split; [assumption| |].
- rewrite (line_uniqueness X Y l m); assumption.
- rewrite (line_uniqueness X Y l o); assumption.
Qed.

Global Instance Hilbert_is_a_Col_theory : (Col_theory Point ColH).
Proof.
exact (Build_Col_theory Point ColH colH_trivial112 colH_permut_231
                        colH_permut_132 colH_trans).
Defined.

Lemma bet_colH : forall A B C, betweenNonStrict A B C -> ColH A B C.
Proof.
intros A B C [HBet|[|]]; subst;
[apply between_col, HBet|apply colH_trivial112|apply colH_trivial122].
Qed.

End Hilbert_2D_to_Tarski_2D.

#[global]
Hint Resolve colH_trivial121 colH_trivial122 colH_trivial112 colH_trivial111
             colH_permut_231 colH_permut_312 colH_permut_321 colH_permut_213
             colH_permut_132 colH_permut_231 between_col bet_colH : col.

Ltac Col := auto 3 with col.

Ltac line A B l Hdiff :=
  let H := fresh in
  (assert (H := line_existence A B Hdiff); destruct H as [l]; spliter).

Ltac line_col A B C :=
  match goal with
  | H1 : IncidL A ?l, H2 : IncidL B ?l, H3 : IncidL C ?l |- _ =>
      let HH := fresh in
      assert (ColH A B C) by (unfold ColH; exists l; repeat split; auto); auto
  end.

Ltac col_line H l :=
  assert (HH := H); unfold ColH in HH; destruct HH as [l HH]; spliter.

Ltac lines_eq l m :=
  match goal with
  | H0 : ?X1 <> ?X2, H1 : IncidL ?X1 l, H2 : IncidL ?X1 m,
    H3 : IncidL ?X2 l, H4 : IncidL ?X2 m |- _ =>
      let HH := fresh in
      assert (HH : EqL l m) by (apply (line_uniqueness X1 X2 l m); auto);
      rewrite <- HH in *; clean_duplicated_hyps
  end.

Ltac ColHR :=
 let tpoint := constr:(Point) in
 let col := constr:(ColH) in
   Col_refl tpoint col.

#[global]
Hint Resolve between_comm : bet.

Ltac Bet := auto 3 with bet.

Ltac two_points l X Y :=
  assert (_H := two_points_on_line l); destruct _H as [X _H];
  destruct _H as [Y _H]; spliter.

Section HilbertContext_2.

Context {Hi : Hilbert_neutral_dimensionless}.

Lemma ncolH_exists : forall A B, A <> B -> exists C, ~ColH A B C.
Proof.
intros A B HAB.
destruct lower_dim_2 as [_ [_ [_ HNCol]]].
destruct (colH_dec A B PP) as [HP|HP]; [|exists PP; assumption].
destruct (colH_dec A B PQ) as [HQ|HQ]; [|exists PQ; assumption].
destruct (colH_dec A B PR) as [HR|HR]; [|exists PR; assumption].
exfalso; apply HNCol, (colH_trans A B); assumption.
Qed.

Lemma ncolH_distincts : forall A B C, ~ColH A B C -> A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C HNCol; repeat split; intro; subst; apply HNCol; Col.
Qed.

Lemma betH_expand : forall A B C,
  BetH A B C -> BetH A B C /\ A <> B /\ B <> C /\ A <> C /\ ColH A B C.
Proof.
intros A B C HBet.
destruct (betH_distincts A B C HBet) as [HAB [HBC HAC]].
repeat split; [assumption..|apply between_col, HBet].
Qed.

Lemma inter_uniquenessH : forall A B A' B' X Y,
  A' <> B' -> ~ ColH A B A' -> ColH A B X -> ColH A B Y ->
  ColH A' B' X -> ColH A' B' Y ->
  X = Y.
Proof.
intros A B A' B' X Y HA'B' HNCol HCol1 HCol2 HCol3 HCol4.
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
destruct (eq_dec_pointsH X Y) as [|HXY]; [assumption|].
exfalso; apply HNCol; ColHR.
Qed.

Lemma inter_incid_uniquenessH : forall P X Y l m,
  ~IncidL P l ->
  IncidL P m -> IncidL X l -> IncidL Y l -> IncidL X m -> IncidL Y m ->
  X = Y.
Proof.
intros P X Y l m HPl HPm HXl HYl HXm HYm.
destruct (eq_dec_pointsH X Y) as [|HXY]; [assumption|exfalso].
apply HPl; rewrite (line_uniqueness X Y l m); assumption.
Qed.

Lemma between_only_one' : forall A B C,
  BetH A B C -> ~ BetH B C A /\ ~ BetH B A C.
Proof.
intros A B C HBet1; assert (HBet2 := between_comm _ _ _ HBet1).
split; apply between_only_one; auto.
Qed.

Lemma betH_colH : forall A B C,
  BetH A B C -> ColH A B C /\ A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C HBet.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol]]]].
repeat split; assumption.
Qed.

Lemma cut_comm : forall A B l, cut l A B -> cut l B A.
Proof.
intros A B l [HAl [HBl [I [HIl HBet]]]].
repeat split; [assumption|assumption|].
exists I; split; [assumption|apply between_comm, HBet].
Qed.

Lemma line_on_plane' : forall A B C p, A <> B ->
  IncidP A p -> IncidP B p -> ColH A B C -> IncidP C p.
Proof.
intros A B C p HAB HAp HBp [l [HAl [HBl HCl]]].
apply (line_on_plane A B l); assumption.
Qed.

(** Pasch's axiom for the triangle BCP and the line through Q and A,
    where Q is between B and C and P between A and C. *)
Lemma inner_pasch_aux_1 : forall A B C P Q,
  ~ ColH B C P -> BetH A P C -> BetH B Q C ->
  exists X, BetH B X P /\ ColH Q A X.
Proof.
intros A B C P Q HNC HAPC HBQC.
destruct (betH_expand A P C HAPC) as [_ [HAP [HPC [HAC HCol1]]]].
destruct (betH_expand B Q C HBQC) as [_ [HBQ [HQC [HBC HCol2]]]].
assert (HQA : Q <> A) by (intro; subst; apply HNC; ColHR).
line Q A l HQA.
assert (HBl : ~ IncidL B l) by (intro; apply HNC; line_col B Q A; ColHR).
assert (HCl : ~ IncidL C l) by (intro; apply HNC; line_col C Q A; ColHR).
assert (HPl : ~ IncidL P l) by (intro; apply HNC; line_col P Q A; ColHR).
assert (Hcut : cut l B C) by (repeat split; auto; exists Q; split; auto).
destruct (plane_existence B C P HNC) as [p [HB [HC HP]]].
assert (HlP : IncidLP l p).
  {
  apply (line_on_plane Q A); auto;
  [apply (line_on_plane' B C)|apply (line_on_plane' P C)]; auto; Col.
  }
destruct (pasch B C P l p HNC HB HC HP HlP HPl Hcut)
  as [[_ [_ [X [HX1 HX2]]]]|[_ [_ [I [HI1 HI2]]]]];
[exists X; split; auto; exists l; repeat split; auto|exfalso].
assert (HIA : I = A).
  {
  apply inter_uniquenessH with A C Q A; auto;
  [intro; apply HNC; ColHR| |Col| |Col].
  - assert (HCol : ColH C I P) by (apply between_col; auto); ColHR.
  - exists l; repeat split; auto.
  }
subst I; apply (between_only_one' A P C); auto; apply between_comm; auto.
Qed.

Lemma inner_pasch_aux : forall A B C P Q,
  ~ ColH B C P -> betweenNonStrict A P C -> betweenNonStrict B Q C ->
  exists X, betweenNonStrict P X B /\ betweenNonStrict Q X A.
Proof.
unfold betweenNonStrict.
intros A B C P Q HNC [HAPC|[HAP|HPC]] [HBQC|[HBQ|HQC]]; subst;
try (exfalso; apply HNC; Col; fail);
try (let t := split; solve [right; left; auto|right; right; auto|
                            left; apply between_comm; auto] in
     first [exists A; t|exists B; t|exists P; t|exists Q; t|exists C; t]).
destruct (betH_expand A P C HAPC) as [_ [HAP [HPC [HAC HCol1]]]].
destruct (betH_expand B Q C HBQC) as [_ [HBQ [HQC [HBC HCol2]]]].
destruct (inner_pasch_aux_1 A B C P Q HNC HAPC HBQC) as [X [HX1 HX2]].
assert (HNC' : ~ ColH A C Q) by (intro; apply HNC; ColHR).
destruct (inner_pasch_aux_1 B A C Q P HNC' HBQC HAPC) as [Y [HY1 HY2]].
assert (HXY : X = Y);
[|subst Y; exists X; split; left; apply between_comm; auto].
destruct (ncolH_distincts B C P HNC) as [_ [_ HBP]].
apply inter_uniquenessH with Q A P B; auto.
- intro; apply HNC; ColHR.
- apply between_col in HY1; Col.
- apply between_col in HX1; Col.
Qed.

Lemma betH_trans1 : forall A B C D, BetH A B C -> BetH B C D -> BetH A C D.
Proof.
intros A B C D HABC HBCD.
destruct (betH_expand A B C HABC) as [_ [HAB [HBC [HAC HC1]]]].
destruct (betH_expand B C D HBCD) as [_ [_ [HCD [HBD HC2]]]].
destruct (ncolH_exists A C HAC) as [E HE].
assert (HCE : C <> E) by (intro; subst; apply HE; Col).
destruct (between_out C E HCE) as [F HF].
destruct (betH_expand C E F HF) as [_ [_ [HEF [HCF HC3]]]].
assert (HAE : A <> E) by (intro; subst; apply HE; Col).
assert (HNC1 : ~ ColH F C B) by (intro; apply HE; ColHR).
destruct (inner_pasch_aux A F C B E HNC1) as [G [HG1 HG2]];
  [left; auto|left; apply between_comm; auto|].
assert (HBG : BetH B G F)
  by (destruct HG1 as [|[|]]; auto; exfalso; subst G;
      apply bet_colH in HG2; apply HE; ColHR).
destruct (betH_expand B G F HBG) as [_ [HBG' [HGF [HBF HC4]]]].
assert (HEGA : BetH E G A)
  by (destruct HG2 as [|[|]]; auto; exfalso; subst G;
      apply between_col in HBG; apply HE; ColHR).
destruct (betH_expand E G A HEGA) as [_ [HEG [HGA [_ HC5]]]].
line C E m HCE.
destruct (plane_existence A C E HE) as [p [HAp [HCp HEp]]].
assert (HmP : IncidLP m p) by (apply (line_on_plane C E); auto).
assert (HBp : IncidP B p) by (apply (line_on_plane' A C); Col).
assert (HDp : IncidP D p) by (apply (line_on_plane' B C); Col).
assert (HGp : IncidP G p) by (apply (line_on_plane' E A); Col).
assert (HAm : ~ IncidL A m) by (intro; apply HE; line_col C E A; Col).
assert (HDm : ~ IncidL D m) by (intro; apply HE; line_col C E D; ColHR).
assert (HGm : ~ IncidL G m) by (intro; apply HE; line_col C E G; ColHR).
assert (HBm : ~ IncidL B m) by (intro; apply HE; line_col C E B; ColHR).
assert (HNcut1 : ~ cut m G A).
  {
  intros [_ [_ [I [HI1 HI2]]]].
  assert (I = E) by (apply inter_uniquenessH with E A C E; Col;
    first [solve [exists m; repeat split; auto]|intro; apply HE; Col|
           apply between_col in HI2; ColHR]).
  subst; destruct (between_only_one' E G A HEGA); tauto.
  }
assert (HNcut2 : ~ cut m B G).
  {
  intros [_ [_ [I [HI1 HI2]]]].
  assert (HFm : IncidL F m) by (col_line HC3 m'; lines_eq m m'; auto).
  assert (I = F) by (apply inter_uniquenessH with F B C E; Col;
    first [solve [exists m; repeat split; auto]|intro; apply HNC1; Col|
           apply between_col in HI2; ColHR]).
  subst; destruct (between_only_one' B G F HBG) as [HN _].
  apply HN, between_comm; auto.
  }
assert (HNC2 : ~ ColH D B G) by (intro; apply HNC1; ColHR).
assert (Hcut1 : cut m D B)
  by (repeat split; auto; exists C; split; auto; apply between_comm; auto).
destruct (pasch D B G m p HNC2 HDp HBp HGp HmP HGm Hcut1) as [Hcut2|];
[|exfalso; auto].
assert (HAD : A <> D) by (intro; subst; apply (between_only_one D B C); auto).
assert (HACD : ColH A C D) by ColHR.
assert (HNC3 : ~ ColH G D A) by (intro; apply HE; ColHR).
destruct (pasch G D A m p HNC3 HGp HDp HAp HmP HAm (cut_comm _ _ _ Hcut2))
  as [|[_ [_ [I [HI1 HI2]]]]]; [exfalso; auto|].
assert (I = C); [|subst; apply between_comm; auto].
apply inter_uniquenessH with A C E C; Col;
first [solve [exists m; repeat split; auto]|intro; apply HE; Col
      |apply between_col in HI2; ColHR].
Qed.

Lemma betH_trans2 : forall A B C D, BetH A B C -> BetH B C D -> BetH A B D.
Proof.
intros A B C D HABC HBCD.
apply between_comm, (betH_trans1 D C B A); apply between_comm; assumption.
Qed.

Lemma betH_trans : forall A B C D,
  BetH A B C -> BetH B C D -> BetH A B D /\ BetH A C D.
Proof.
intros A B C D HABC HBCD.
split; [apply (betH_trans2 A B C D)|apply (betH_trans1 A B C D)]; assumption.
Qed.

Lemma not_cut3 : forall A B C l p,
  IncidP A p -> IncidP B p -> IncidP C p -> IncidLP l p ->
  ~ IncidL A l -> ~ ColH A B C -> ~ cut l A B -> ~ cut l A C ->
  ~ cut l B C.
Proof.
intros A B C l p HAp HBp HCp Hlp HAl HNCol HNcut1 HNcut2 Hcut.
assert (HNCol' : ~ ColH B C A) by (intro; apply HNCol; Col).
destruct (pasch B C A l p HNCol' HBp HCp HAp Hlp HAl Hcut) as [Hcut'|Hcut'];
apply cut_comm in Hcut'; contradiction.
Qed.

Lemma betH_trans0 : forall A B C D,
  BetH A B C -> BetH A C D -> BetH B C D /\ BetH A B D.
Proof.
intros A B C D HABC HACD.
destruct (betH_expand A B C HABC) as [_ [HAB [HBC [HAC HC1]]]].
destruct (betH_expand A C D HACD) as [_ [_ [HCD [HAD HC2]]]].
assert (HBD : B <> D).
  {
  intro; subst D; destruct (between_only_one' A B C HABC) as [HN _].
  apply HN, between_comm; assumption.
  }
destruct (ncolH_exists A B HAB) as [G HG].
assert (HBG : B <> G) by (intro; subst; apply HG; Col).
destruct (between_out B G HBG) as [F HF].
destruct (betH_expand B G F HF) as [_ [_ [HGF [HBF HC3]]]].
assert (HNC1 : ~ ColH A B F) by (intro; apply HG; ColHR).
assert (HCF : C <> F) by (intro; subst; apply HNC1; Col).
line C F l HCF.
assert (HAl : ~ IncidL A l) by (intro; apply HG; line_col A C F; ColHR).
assert (HBl : ~ IncidL B l) by (intro; apply HG; line_col B C F; ColHR).
assert (HGl : ~ IncidL G l) by (intro; apply HG; line_col G C F; ColHR).
assert (HDl : ~ IncidL D l) by (intro; apply HG; line_col D C F; ColHR).
assert (HNcut1 : ~ cut l A B).
  {
  intros [_ [_ [I [HI1 HI2]]]].
  assert (I = C)
    by (apply (inter_uniquenessH A B F C); Col; line_col F C I; Col).
  subst; destruct (between_only_one' A B C HABC) as [HN _].
  apply HN, between_comm; assumption.
  }
assert (HNcut2 : ~ cut l B G).
  {
  intros [_ [_ [I [HI1 HI2]]]].
  assert (I = F)
    by (apply (inter_uniquenessH B G C F); Col;
        [intro; apply HG; ColHR|line_col C F I; Col]).
  subst; destruct (between_only_one' B G F HF) as [HN _].
  apply HN, between_comm; assumption.
  }
destruct (plane_existence A B G HG) as [p [HAp [HBp HGp]]].
assert (HCp : IncidP C p) by (apply (line_on_plane' A B); Col).
assert (HDp : IncidP D p) by (apply (line_on_plane' A C); Col).
assert (HFp : IncidP F p) by (apply (line_on_plane' B G); Col).
assert (HlP : IncidLP l p) by (apply (line_on_plane C F); auto).
assert (HNcut3 : ~ cut l A G).
  {
  apply (not_cut3 B A G l p); auto;
  [intro; apply HG; Col|intro; apply HNcut1, cut_comm; assumption].
  }
assert (HNC2 : ~ ColH A D G) by (intro; apply HG; ColHR).
destruct (pasch A D G l p HNC2 HAp HDp HGp HlP HGl) as [|Hcut1];
[repeat split; auto; exists C; split; auto|contradiction|].
assert (HNC3 : ~ ColH D G B) by (intro; apply HG; ColHR).
destruct (pasch D G B l p HNC3 HDp HGp HBp HlP HBl Hcut1)
  as [[_ [_ [I [HI1 HI2]]]]|Hcut2];
[|exfalso; apply HNcut2, cut_comm; assumption].
assert (HBCD : BetH B C D).
  {
  assert (I = C); [|subst; apply between_comm; assumption].
  apply (inter_uniquenessH A B F C); Col; [|line_col F C I; Col].
  apply between_col in HI2; ColHR.
  }
destruct (betH_trans A B C D HABC HBCD); split; assumption.
Qed.

Lemma betH_outH2__betH : forall A B C A' C',
  BetH A B C -> outH B C C' -> outH B A A' -> BetH A' B C'.
Proof.
intros A B C A' C' HBet HOut1 HOut2.
assert (Haux : forall X Y Y', BetH X B Y -> outH B Y Y' -> BetH X B Y').
  {
  intros X Y Y' HXBY [HBet'|[HBet'|[_ HEq]]]; [| |subst; assumption].
  - destruct (betH_trans X B Y Y' HXBY HBet') as [HBet'' _]; exact HBet''.
  - destruct (betH_trans0 Y Y' B X) as [HBet'' _];
    [apply between_comm..|apply between_comm]; assumption.
  }
apply between_comm, (Haux C' A A'); [apply between_comm, (Haux A C C')|];
assumption.
Qed.

Lemma cong_existence' : forall A B l M,
  A <> B -> IncidL M l ->
  exists A' B', IncidL A' l /\ IncidL B' l /\ BetH A' M B' /\
                CongH M A' A B /\ CongH M B' A B.
Proof.
intros A B l M HAB HM.
assert (HP : exists P, IncidL P l /\ M <> P).
  {
  destruct (two_points_on_line l) as [P1 [P2 [HP2 [HP1 HP1P2]]]].
  destruct (eq_dec_pointsH M P1); [subst; exists P2|exists P1]; auto.
  }
destruct HP as [P [HP HMP]].
destruct (between_out P M) as [P' HP']; [auto|].
destruct (betH_expand P M P' HP') as [_ [_ [HMP' [_ HCol]]]].
destruct (cong_existence A B M P l) as [A' [HA' [HOutA' HCongA']]];
[assumption..|].
destruct (cong_existence A B M P' l) as [B' [HB' [HOutB' HCongB']]];
[assumption..| |].
  {
  destruct HCol as [m [HPm [HMm HP'm]]].
  apply IncidL_morphism with m; [|apply line_uniqueness with M P]; assumption.
  }
exists A', B'; repeat split; [assumption|assumption| |assumption|assumption].
apply betH_outH2__betH with P P'; assumption.
Qed.

Definition congruent A B C D :=
  (CongH A B C D /\ A <> B /\ C <> D) \/ (A = B /\ C = D).

Lemma betH_to_bet : forall A B C,
  BetH A B C -> betweenNonStrict A B C /\ A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C HBet.
destruct (betH_distincts A B C HBet) as [HAB [HBC HAC]].
repeat split; [left|..]; assumption.
Qed.

Lemma betH_line : forall A B C, BetH A B C ->
  exists l, IncidL A l /\ IncidL B l /\ IncidL C l.
Proof.
intros A B C HBet; apply between_col, HBet.
Qed.


(****************** between_identity ************************)

Lemma bet_identity : forall A B, betweenNonStrict A B A -> A = B.
Proof.
intros A B [HBet|[|]]; [exfalso|assumption|symmetry; assumption].
destruct (betH_distincts A B A HBet) as [_ [_ HAA]]; apply HAA; reflexivity.
Qed.

(************************************************************)

Lemma morph : forall l m, EqL l m -> (forall A, IncidL A l <-> IncidL A m).
Proof.
intros l m Heq A; split; intro HA; [rewrite <- Heq|rewrite Heq]; assumption.
Qed.


Lemma point3_online_exists : forall A B l,
  IncidL A l -> IncidL B l -> exists C, IncidL C l /\ C <> A /\ C <> B.
Proof.
intros A B l HAl HBl.
destruct (eq_dec_pointsH A B) as [|HAB].
- subst B.
  destruct (two_points_on_line l) as [X [Y [HYl [HXl HXY]]]].
  destruct (eq_dec_pointsH A X) as [|HAX];
  [subst; exists Y|exists X]; repeat split; auto.
- destruct (between_out A B HAB) as [C HC].
  destruct (betH_expand A B C HC) as [_ [_ [HBC [HAC [m [HAm [HBm HCm]]]]]]].
  exists C; repeat split; [|auto|auto].
  rewrite (line_uniqueness A B l m); assumption.
Qed.

Lemma not_betH121 : forall A B, ~BetH A B A.
Proof.
intros A B HBet.
destruct (betH_distincts A B A HBet) as [_ [_ HAA]]; apply HAA; reflexivity.
Qed.

(***************************** cong_identity ***********************)

Lemma cong_identity : forall A B C , congruent A B C C -> A = B.
Proof.
intros A B C [[_ [_ HCC]]|[HAB _]]; [exfalso; apply HCC; reflexivity|].
assumption.
Qed.

(************************ cong_inner_transitivity ****************************)

Lemma cong_inner_transitivity : forall A B C D E F,
  congruent A B C D -> congruent A B E F -> congruent C D E F.
Proof.
intros A B C D E F [[HCong1 [HAB HCD]]|[HAB HCD]]
       [[HCong2 [HAB' HEF]]|[HAB' HEF]];
[left; repeat split; [apply (cong_pseudo_transitivity A B)|..]; assumption
|contradiction|contradiction|right; split; assumption].
Qed.

Lemma other_point_on_line : forall A l,
  IncidL A l -> exists B, A <> B /\ IncidL B l.
Proof.
intros A l HAl.
destruct (two_points_on_line l) as [X [Y [HYl [HXl HXY]]]].
destruct (eq_dec_pointsH A X) as [|HAX];
[subst; exists Y|exists X]; split; assumption.
Qed.

Lemma bet_disjoint : forall A B C, BetH A B C -> disjoint A B B C.
Proof.
intros A B C HBet [P [HAPB HBPC]].
destruct (betH_trans0 A P B C HAPB HBet) as [HPBC _].
destruct (between_only_one' P B C HPBC) as [_ HN]; contradiction.
Qed.

Lemma addition_betH : forall A B C A' B' C',
  BetH A B C -> BetH A' B' C' ->
  CongH A B A' B' -> CongH B C B' C' ->
  CongH A C A' C'.
Proof.
intros A B C A' B' C' HBet HBet' HCong1 HCong2.
apply addition with B B'; auto using bet_disjoint, between_col.
Qed.

Lemma outH_trivial : forall A B, A <> B -> outH A B B.
Proof.
intros A B HAB; right; right; split; [assumption|reflexivity].
Qed.

Lemma same_side_refl : forall l A, ~ IncidL A l -> same_side A A l.
Proof.
intros l A HAl.
destruct (two_points_on_line l) as [X [Y [HYl [HXl HXY]]]].
assert (HAX : A <> X) by (intro; subst; contradiction).
destruct (between_out A X HAX) as [P HP].
assert (HPl : ~ IncidL P l).
  {
  intro HPl; apply HAl.
  destruct (betH_expand A X P HP) as [_ [_ [HXP [_ [m [HAm [HXm HPm]]]]]]].
  rewrite (line_uniqueness X P l m); assumption.
  }
exists P; split; repeat split; try assumption; exists X; split; assumption.
Qed.

Lemma same_side_prime_refl : forall A B C,
  ~ ColH A B C -> same_side' C C A B.
Proof.
intros A B C HNCol.
split; [destruct (ncolH_distincts A B C HNCol) as [HAB _]; assumption|].
intros l HAl HBl; apply same_side_refl.
intro HCl; apply HNCol; exists l; repeat split; assumption.
Qed.

Lemma outH_expand : forall A B C,
  outH A B C -> outH A B C /\ ColH A B C /\ A <> C /\ A <> B.
Proof.
intros A B C HOut; split; [assumption|].
destruct HOut as [HBet|[HBet|[HAB HEq]]].
- destruct (betH_expand A B C HBet) as [_ [HAB [_ [HAC HCol]]]].
  repeat split; assumption.
- destruct (betH_expand A C B HBet) as [_ [HAC [_ [HAB HCol]]]].
  repeat split; Col.
- subst; repeat split; [Col|assumption|assumption].
Qed.

Lemma construction_uniqueness : forall A B D E,
  BetH A B D -> BetH A B E -> CongH B D B E -> D = E.
Proof.
intros A B D E HBet1 HBet2 HCong.
destruct (betH_expand A B D HBet1) as [_ [HAB [HBD [HAD HCol1]]]].
destruct (betH_expand A B E HBet2) as [_ [_ [HBE [HAE HCol2]]]].
destruct (ncolH_exists A B HAB) as [C HNC].
assert (HConga : CongaH A C D A C E).
  {
  apply cong_5; try apply congH_refl; try apply addition_betH with B B;
  try apply congH_refl; auto; try (intro; subst; Col); try (apply HNC; ColHR).
  apply conga_out_conga with C B C B; try apply outH_trivial; try left; auto;
  try apply conga_refl; try intro; subst; apply HNC; Col.
  }
assert (HOut : outH C D E).
  {
  apply (cong_4_uniqueness A C D C D A D E); try apply conga_refl;
  try apply same_side_prime_refl; auto; try (intro; apply HNC; ColHR).
  destruct (between_out B A) as [F HBet3]; [auto|].
  destruct (betH_expand B A F HBet3) as [_ [_ [HAF [HBF HCol3]]]].
  assert (HF : forall X l, ColH A B X -> X <> A -> IncidL C l -> IncidL A l ->
                  ~ IncidL X l)
    by (intros X l HX HXA HCl HAl HXl; apply HNC;
        assert (ColH A C X) by (exists l; auto); ColHR).
  split; [intro; subst; Col|intros l HI1 HI2; exists F].
  split; repeat split; try (apply HF; auto; Col);
  exists A; split; try assumption; apply betH_trans1 with B; Bet.
  }
destruct (outH_expand C D E HOut) as [_ [HCol3 [_ HCD]]].
apply inter_uniquenessH with A B C D; Col.
Qed.

Lemma out_distinct : forall A B C, outH A B C -> A <> B /\ A <> C.
Proof.
intros A B C HOut.
destruct (outH_expand A B C HOut) as [_ [_ [HAC HAB]]]; split; assumption.
Qed.

Lemma out_same_side : forall A B C l,
  IncidL A l -> ~ IncidL B l -> outH A B C -> same_side B C l.
Proof.
intros A B C l HAl HBl HOut.
destruct (outH_expand A B C HOut) as [_ [HCol [HAC HAB]]].
destruct (between_out B A) as [P HP]; [auto|].
destruct (betH_expand B A P HP) as [_ [_ [HAP [HBP HCol']]]].
assert (HNIncid : forall X, ColH A B X -> A <> X -> ~ IncidL X l).
  {
  intros X [m [HAm [HBm HXm]]] HAX HXl; apply HBl.
  rewrite (line_uniqueness A X l m); assumption.
  }
assert (HCl : ~ IncidL C l) by (apply HNIncid; assumption).
assert (HPl : ~ IncidL P l) by (apply HNIncid; [ColHR|assumption]).
exists P; split.
- repeat split; [assumption..|exists A; split; assumption].
- repeat split; [assumption..|exists A; split; [assumption|]].
  destruct HOut as [HBet|[HBet|[_ HEq]]]; [| |subst; assumption].
  + destruct (betH_trans P A B C) as [HBet' _]; [apply between_comm, HP|..];
    [assumption|apply between_comm, HBet'].
  + destruct (betH_trans0 B C A P) as [HBet' _];
    [apply between_comm, HBet|assumption|exact HBet'].
Qed.

Lemma between_one : forall A B C,
  A <> B -> A <> C -> B <> C -> ColH A B C ->
  BetH A B C \/ BetH B C A \/ BetH B A C.
Proof.
intros A B C HAB HAC HBC HCol.
destruct (ncolH_exists A C HAC) as [D HNC1].
assert (HBD : B <> D) by (intro; subst; apply HNC1; Col).
destruct (between_out B D HBD) as [G HBDG].
destruct (betH_expand B D G HBDG) as [_ [_ [HDG [HBG HC1]]]].
assert (HAD : A <> D) by (intro; subst; apply HNC1; Col).
assert (HCD : C <> D) by (intro; subst; apply HNC1; Col).
line A D lAD HAD.
line C D lCD HCD.
assert (HCl1 : ~ IncidL C lAD) by (intro; apply HNC1; line_col A D C; Col).
assert (HBl1 : ~ IncidL B lAD) by (intro; apply HNC1; line_col A D B; ColHR).
assert (HGl1 : ~ IncidL G lAD) by (intro; apply HNC1; line_col A D G; ColHR).
assert (HAl2 : ~ IncidL A lCD) by (intro; apply HNC1; line_col C D A; Col).
assert (HBl2 : ~ IncidL B lCD) by (intro; apply HNC1; line_col C D B; ColHR).
assert (HGl2 : ~ IncidL G lCD) by (intro; apply HNC1; line_col C D G; ColHR).
assert (HNC2 : ~ ColH B G C) by (intro; apply HNC1; ColHR).
destruct (plane_existence B G C HNC2) as [p [HBp [HGp HCp]]].
assert (HLp : IncidLP lAD p)
  by (apply (line_on_plane A D); auto;
      [apply (line_on_plane' B C)|apply (line_on_plane' B G)]; Col).
destruct (pasch B G C lAD p HNC2 HBp HGp HCp HLp HCl1)
  as [[_ [_ [I [HI HBIC]]]]|[_ [_ [E [HE HGEC]]]]];
[repeat split; auto; exists D; split; auto| |].
- assert (I = A)
    by (apply (inter_uniquenessH B C D A); Col;
        [intro; apply HNC1; ColHR|line_col D A I; Col]).
  subst; right; right; assumption.
- assert (HNC3 : ~ ColH B G A) by (intro; apply HNC1; ColHR).
  destruct (plane_existence B G A HNC3) as [q [HBq [HGq HAq]]].
  assert (HLq : IncidLP lCD q)
    by (apply (line_on_plane C D); auto;
        [apply (line_on_plane' B A)|apply (line_on_plane' B G)]; Col).
  destruct (pasch B G A lCD q HNC3 HBq HGq HAq HLq HAl2)
    as [[_ [_ [I [HI HBIA]]]]|[_ [_ [F [HF HGFA]]]]];
  [repeat split; auto; exists D; split; auto| |].
  + assert (I = C)
      by (apply (inter_uniquenessH B A D C); Col;
          [intro; apply HNC1; ColHR|line_col D C I; Col]).
    subst; right; left; assumption.
  + destruct (betH_expand G E C HGEC) as [_ [HGE [HEC [HGC HC2]]]].
    destruct (betH_expand G F A HGFA) as [_ [HGF [HFA [HGA HC3]]]].
    assert (HADE : ColH A D E) by (line_col A D E; Col).
    assert (HCDF : ColH C D F) by (line_col C D F; Col).
    assert (HDE : D <> E) by (intro; subst; apply HNC1; ColHR).
    assert (HAE : A <> E) by (intro; subst; apply HNC1; ColHR).
    assert (HCF : C <> F) by (intro; subst; apply HNC1; ColHR).
    assert (HEl2 : ~ IncidL E lCD)
      by (intro; apply HNC1; line_col C D E; ColHR).
    assert (HNC4 : ~ ColH A G E) by (intro; apply HNC1; ColHR).
    destruct (plane_existence A G E HNC4) as [r [HAr [HGr HEr]]].
    assert (HLr : IncidLP lCD r)
      by (apply (line_on_plane C F); auto;
          [apply (line_on_plane' G E)|apply (line_on_plane' G A)]; Col).
    destruct (pasch A G E lCD r HNC4 HAr HGr HEr HLr HEl2)
      as [[_ [_ [I [HI HAIE]]]]|[_ [_ [I [HI HGIE]]]]];
    [repeat split; auto; exists F; split; auto; apply between_comm; auto| |].
    * assert (I = D)
        by (apply (inter_uniquenessH A E C D); Col;
            [intro; apply HNC1; ColHR|line_col C D I; Col]).
      subst I.
      line B D lBD HBD.
      assert (HCl3 : ~ IncidL C lBD)
        by (intro; apply HNC1; line_col B D C; ColHR).
      assert (HEl3 : ~ IncidL E lBD)
        by (intro; apply HNC1; line_col B D E; ColHR).
      assert (HNC5 : ~ ColH A E C) by (intro; apply HNC1; ColHR).
      destruct (plane_existence A E C HNC5) as [s [HAs [HEs HCs]]].
      assert (HLs : IncidLP lBD s)
        by (apply (line_on_plane B D); auto;
            [apply (line_on_plane' A C)|apply (line_on_plane' A E)]; Col).
      destruct (pasch A E C lBD s HNC5 HAs HEs HCs HLs HCl3)
        as [[_ [_ [I [HI' HAIC]]]]|[_ [_ [I [HI' HEIC]]]]];
      [repeat split; auto;
       [intro; apply HNC1; line_col B D A; ColHR|exists D; split; auto]| |].
      -- assert (I = B)
           by (apply (inter_uniquenessH A C D B); Col; line_col D B I; Col).
         subst; left; assumption.
      -- assert (I = G)
           by (apply (inter_uniquenessH E C D B); Col;
               [intro; apply HNC1; ColHR|line_col D B I; Col]).
         subst; exfalso; destruct (between_only_one' G E C HGEC) as [_ HN].
         apply HN; assumption.
    * assert (I = C)
        by (apply (inter_uniquenessH G E D C); Col;
            [intro; apply HNC1; ColHR|line_col D C I; Col]).
      subst; exfalso; destruct (between_only_one' G E C HGEC) as [HN _].
      apply HN, between_comm; assumption.
Qed.

Lemma betH_dec : forall A B C,
  A <> B -> B <> C -> A <> C -> BetH A B C \/ ~ BetH A B C.
Proof.
intros A B C HAB HBC HAC.
destruct (colH_dec A B C) as [HCol|HNCol];
[|right; intro HBet; apply HNCol, between_col, HBet].
destruct (between_one A B C HAB HAC HBC HCol) as [HBet|[HBet|HBet]];
[left; assumption|right..].
- destruct (between_only_one' B C A HBet) as [_ HN].
  intro HBet'; apply HN, between_comm, HBet'.
- destruct (between_only_one' B A C HBet) as [_ HN]; assumption.
Qed.

(** If P, Q and R are on the sides AB, AC and BC of a triangle, Q is not
    between P and R: otherwise, by Pasch's axiom for PRB, the line AC would
    meet PB or RB, i.e. at A or C. *)
Lemma cut2_not_cut_aux : forall A B C P Q R, ~ ColH A B C ->
  BetH A P B -> BetH A Q C -> BetH B R C -> ~ BetH P Q R.
Proof.
intros A B C P Q R HNC HAPB HAQC HBRC HPQR.
destruct (betH_expand A P B HAPB) as [_ [HAP [HPB [HAB HC1]]]].
destruct (betH_expand A Q C HAQC) as [_ [HAQ [HQC [HAC HC2]]]].
destruct (betH_expand B R C HBRC) as [_ [HBR [HRC [HBC HC3]]]].
line A C m HAC.
assert (HQm : IncidL Q m) by (col_line HC2 m'; lines_eq m m'; assumption).
assert (HPm : ~ IncidL P m) by (intro; apply HNC; line_col A C P; ColHR).
assert (HRm : ~ IncidL R m) by (intro; apply HNC; line_col A C R; ColHR).
assert (HBm : ~ IncidL B m) by (intro; apply HNC; line_col A C B; Col).
assert (HNC' : ~ ColH P R B) by (intro; apply HNC; ColHR).
assert (Hcut : cut m P R) by (repeat split; auto; exists Q; split; auto).
destruct (plane_existence P R B HNC') as [p [HP [HR HB]]].
assert (HPR : P <> R) by (apply between_diff with Q; auto).
assert (HmP : IncidLP m p).
  {
  apply (line_on_plane A Q); auto;
  [apply (line_on_plane' B P)|apply (line_on_plane' P R)]; auto; Col.
  }
destruct (pasch P R B m p HNC' HP HR HB HmP HBm Hcut)
  as [[_ [_ [I [HI1 HI2]]]]|[_ [_ [I [HI1 HI2]]]]];
assert (HCol := between_col _ _ _ HI2).
- assert (I = A); [|subst; destruct (between_only_one' A P B HAPB); tauto].
  apply inter_uniquenessH with A B C A; Col;
  first [solve [exists m; repeat split; auto]|ColHR].
- assert (I = C); [|subst; destruct (between_only_one' B R C HBRC); tauto].
  apply inter_uniquenessH with C B A C; Col;
  first [solve [exists m; repeat split; auto]|intro; apply HNC; Col|ColHR].
Qed.

Lemma cut2_not_cut : forall A B C l,
  ~ ColH A B C -> cut l A B -> cut l A C -> ~ cut l B C.
Proof.
intros A B C l HNC [HAl [HBl [P [HPl HAPB]]]] [_ [HCl [Q [HQl HAQC]]]]
       [_ [_ [R [HRl HBRC]]]].
destruct (betH_expand A P B HAPB) as [_ [HAP [HPB [HAB HC1]]]].
destruct (betH_expand A Q C HAQC) as [_ [HAQ [HQC [HAC HC2]]]].
destruct (betH_expand B R C HBRC) as [_ [HBR [HRC [HBC HC3]]]].
assert (HPQ : P <> Q) by (intro; subst; apply HNC; ColHR).
assert (HPR : P <> R) by (intro; subst; apply HNC; ColHR).
assert (HQR : Q <> R) by (intro; subst; apply HNC; ColHR).
assert (HCol : ColH P Q R) by (exists l; repeat split; auto).
destruct (between_one P Q R HPQ HPR HQR HCol) as [HBet|[HBet|HBet]].
- apply (cut2_not_cut_aux A B C P Q R); auto.
- apply (cut2_not_cut_aux B A C P R Q); auto; [intro; apply HNC; Col|..];
  apply between_comm; auto.
- apply (cut2_not_cut_aux A C B Q P R); auto; [intro; apply HNC; Col|];
  apply between_comm; auto.
Qed.

Lemma strong_pasch : forall A B C l p,
  ~ ColH A B C -> IncidP A p -> IncidP B p -> IncidP C p -> IncidLP l p ->
  ~ IncidL C l -> cut l A B ->
  cut l A C /\ ~ cut l B C \/ cut l B C /\ ~ cut l A C.
Proof.
intros A B C l p HNCol HAp HBp HCp Hlp HCl Hcut.
destruct (pasch A B C l p HNCol HAp HBp HCp Hlp HCl Hcut) as [Hcut'|Hcut'];
[left|right]; split; [assumption| |assumption| ].
- apply (cut2_not_cut A B C l); assumption.
- apply (cut2_not_cut B A C l); [intro; apply HNCol; Col|apply cut_comm|];
  assumption.
Qed.

Lemma out2_out : forall A B C D,
  C <> D -> BetH A B C -> BetH A B D -> BetH B C D \/ BetH B D C.
Proof.
intros A B C D HCD HABC HABD.
destruct (betH_expand A B C HABC) as [_ [HAB [HBC [HAC HCol1]]]].
destruct (betH_expand A B D HABD) as [_ [_ [HBD [HAD HCol2]]]].
assert (HCol : ColH A C D) by (apply (colH_trans A B); Col).
destruct (between_one A C D HAC HAD HCD HCol) as [HBet|[HBet|HBet]].
- left; destruct (betH_trans0 A B C D HABC HBet) as [HBet' _]; exact HBet'.
- right; destruct (betH_trans0 A B D C HABD) as [HBet' _]; [Bet|exact HBet'].
- exfalso; destruct (betH_trans0 C B A D) as [HBet' _]; [Bet|assumption|].
  destruct (between_only_one' A B D HABD) as [_ HN]; apply HN, HBet'.
Qed.

Lemma out2_out1 : forall A B C D,
  C <> D -> BetH A B C -> BetH A B D -> BetH A C D \/ BetH A D C.
Proof.
intros A B C D HCD HABC HABD.
destruct (betH_expand A B C HABC) as [_ [HAB [HBC [HAC HCol1]]]].
destruct (betH_expand A B D HABD) as [_ [_ [HBD [HAD HCol2]]]].
assert (HCol : ColH A C D) by (apply (colH_trans A B); Col).
destruct (between_one A C D HAC HAD HCD HCol) as [HBet|[HBet|HBet]];
[left; assumption|right; Bet|exfalso].
destruct (betH_trans0 C B A D) as [HBet' _]; [Bet|assumption|].
destruct (between_only_one' A B D HABD) as [_ HN]; apply HN, HBet'.
Qed.

Lemma betH2_out : forall A B C D,
  B <> C -> BetH A B D -> BetH A C D -> BetH A B C \/ BetH A C B.
Proof.
intros A B C D HBC HABD HACD.
destruct (betH_expand A B D HABD) as [_ [HAB [HBD [HAD HCol1]]]].
destruct (betH_expand A C D HACD) as [_ [HAC [HCD [_ HCol2]]]].
assert (HCol : ColH A B C) by (apply (colH_trans A D); Col).
destruct (between_one A B C HAB HAC HBC HCol) as [HBet|[HBet|HBet]];
[left; assumption|right; Bet|exfalso].
destruct (betH_trans C A B D) as [HBet' _]; [Bet|assumption|].
destruct (between_only_one' A C D HACD) as [_ HN]; apply HN, HBet'.
Qed.

Lemma segment_construction : forall A B C D,
  exists E, betweenNonStrict A B E /\ congruent B E C D.
Proof.
intros A B C D.
destruct (eq_dec_pointsH C D) as [|HCD];
[subst; exists B; split; [right; right|right; split]; reflexivity|].
destruct (eq_dec_pointsH A B) as [|HAB].
- subst; destruct (other_point_exists B) as [P HBP].
  destruct (line_existence B P HBP) as [l [HBl HPl]].
  destruct (cong_existence C D B P l HCD HBP HBl HPl) as [E [_ [HOut HCong]]].
  destruct (outH_expand B P E HOut) as [_ [_ [HBE _]]].
  exists E; split; [right; left; reflexivity|left; repeat split; assumption].
- destruct (between_out A B HAB) as [P HP].
  destruct (betH_expand A B P HP) as [_ [_ [HBP _]]].
  destruct (line_existence B P HBP) as [l [HBl HPl]].
  destruct (cong_existence C D B P l HCD HBP HBl HPl) as [E [_ [HOut HCong]]].
  destruct (outH_expand B P E HOut) as [_ [_ [HBE _]]].
  exists E; split; [left|left; repeat split; assumption].
  apply (betH_outH2__betH A B P A E); [assumption..|apply outH_trivial; auto].
Qed.

Lemma lower_dim_e : exists A B C,
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B).
Proof.
destruct lower_dim_2 as [HPQ [HQR [HPR HNCol]]].
exists PP, PQ, PR; intro HBets; apply HNCol.
destruct HBets as [HBet|[HBet|HBet]]; apply bet_colH in HBet; Col.
Qed.

Lemma outH_dec : forall A B C, outH A B C \/ ~ outH A B C.
Proof.
intros A B C.
destruct (colH_dec A B C) as [HCol|HNCol];
[|right; intro HOut; destruct (outH_expand A B C HOut) as [_ [HCol _]];
  contradiction].
destruct (eq_dec_pointsH A B) as [|HAB];
[subst; right; intro HOut; destruct (out_distinct B B C HOut) as [HBB _];
 apply HBB; reflexivity|].
destruct (eq_dec_pointsH A C) as [|HAC];
[subst; right; intro HOut; destruct (out_distinct C B C HOut) as [_ HCC];
 apply HCC; reflexivity|].
destruct (eq_dec_pointsH B C) as [|HBC];
[subst; left; apply outH_trivial, HAB|].
destruct (between_one A B C HAB HAC HBC HCol) as [HBet|[HBet|HBet]];
[left; left; assumption|left; right; left; Bet|right].
destruct (between_only_one' B A C HBet) as [HN1 HN2].
intros [HBet'|[HBet'|[_ HEq]]];
[apply HN2, HBet'|apply HN1, HBet'|contradiction].
Qed.

Lemma out_construction : forall A B X Y,
  X <> Y -> A <> B -> exists C, CongH A C X Y /\ outH A B C.
Proof.
intros A B X Y HXY HAB.
destruct (line_existence A B HAB) as [l [HAl HBl]].
destruct (cong_existence X Y A B l HXY HAB HAl HBl) as [C [_ [HOut HCong]]].
exists C; split; assumption.
Qed.

Definition Para := fun l m =>
  (~ exists X, IncidL X l /\ IncidL X m) /\
  exists p, IncidLP l p /\ IncidLP m p.

Definition ParaP := fun A B C D =>
  forall l m,
    IncidL A l -> IncidL B l -> IncidL C m -> IncidL D m -> Para l m.

Lemma segment_constructionH : forall A B C D,
  A <> B -> C <> D -> exists E, BetH A B E /\ CongH B E C D.
Proof.
intros A B C D HAB HCD.
destruct (segment_construction A B C D)
  as [E [HBet [[HCong [HBE _]]|[HBE HCD']]]]; [|contradiction].
exists E; split; [|assumption].
destruct HBet as [HBet|[|]]; [assumption|contradiction..].
Qed.

Lemma EqL_dec : forall l m, EqL l m \/ ~ EqL l m.
Proof.
intros l m.
destruct (two_points_on_line l) as [A [B [HBl [HAl HAB]]]].
destruct (IncidL_dec A m) as [HAm|HAm];
[destruct (IncidL_dec B m) as [HBm|HBm]|].
- left; apply (line_uniqueness A B); assumption.
- right; intro Heq; apply HBm; rewrite <- Heq; assumption.
- right; intro Heq; apply HAm; rewrite <- Heq; assumption.
Qed.

Definition is_line A B l := A <> B /\ IncidL A l /\ IncidL B l.

Lemma cut_exists : forall A l, ~ IncidL A l -> exists B, cut l A B.
Proof.
intros A l HAl.
destruct (two_points_on_line l) as [X [Y [HYl [HXl HXY]]]].
assert (HAX : A <> X) by (intro; subst; contradiction).
destruct (between_out A X HAX) as [P HP].
exists P; repeat split; [assumption| |exists X; split; assumption].
intro HPl; apply HAl.
destruct (betH_expand A X P HP) as [_ [_ [HXP [_ [m [HAm [HXm HPm]]]]]]].
rewrite (line_uniqueness X P l m); assumption.
Qed.

Lemma outH_col : forall A B C, outH A B C -> ColH A B C.
Proof.
intros A B C HOut.
destruct (outH_expand A B C HOut) as [_ [HCol _]]; exact HCol.
Qed.

Lemma cut_distinct : forall A B l, cut l A B -> A <> B.
Proof.
intros A B l [_ [_ [M [_ HBet]]]].
destruct (betH_distincts A M B HBet) as [_ [_ HAB]]; exact HAB.
Qed.

Lemma same_side_not_cut : forall A B l, same_side A B l -> ~ cut l A B.
Proof.
intros A B l [P [HcutA HcutB]] Hcut.
destruct (colH_dec P A B) as [HCol|HNCol].
- destruct HcutA as [HAl [HPl [M [HMl HAMP]]]].
  destruct HcutB as [HBl [_ [N [HNl HBNP]]]].
  destruct Hcut as [_ [_ [R [HRl HARB]]]].
  destruct (betH_expand A R B HARB) as [_ [_ [_ [HAB [m [HAm [HRm HBm]]]]]]].
  destruct (betH_expand A M P HAMP) as [_ [_ [_ [HAP HCol1]]]].
  destruct (betH_expand B N P HBNP) as [_ [_ [_ [HBP HCol2]]]].
  assert (HIncid : forall X, ColH A B X -> IncidL X m)
    by (intros X [m' [HAm' [HBm' HXm']]];
        rewrite (line_uniqueness A B m m'); assumption).
  assert (HMR : M = R)
    by (apply (inter_incid_uniquenessH A M R l m HAl HAm HMl HRl);
        [apply HIncid; ColHR|assumption]).
  assert (HNR : N = R)
    by (apply (inter_incid_uniquenessH A N R l m HAl HAm HNl HRl);
        [apply HIncid; ColHR|assumption]).
  subst M N.
  destruct (between_only_one' A R B HARB) as [HN1 HN2].
  destruct (out2_out P R A B HAB) as [HBet|HBet]; [Bet|Bet| |];
  [apply HN2|apply HN1]; assumption.
- apply (cut2_not_cut P A B l HNCol); [apply cut_comm..|]; assumption.
Qed.

Lemma IncidLP_morphism : forall l m p q,
  IncidLP l p -> EqL l m -> EqP p q -> IncidLP m q.
Proof.
intros l m p q Hlp Hlm Hpq A HAm.
apply IncidP_morphism with p; [apply Hlp|assumption].
rewrite Hlm; assumption.
Qed.

Global Instance IncidLP_morphisml : Proper (EqL ==> eq ==> iff) IncidLP.
Proof.
apply proper_sym_impl_iff_2;
[apply (Equivalence.equiv_symmetric EqL_Equiv)|apply eq_Symmetric|].
intros l m Hlm p q Hpq Hlp; subst q.
apply IncidLP_morphism with l p; [assumption|assumption|].
apply Equivalence.equiv_reflexive_obligation_1, EqP_Equiv.
Defined.

Global Instance IncidLP_morphismr : Proper (eq ==> EqP ==> iff) IncidLP.
Proof.
apply proper_sym_impl_iff_2;
[apply eq_Symmetric|apply (Equivalence.equiv_symmetric EqP_Equiv)|].
intros l m Hlm p q Hpq Hlp; subst m.
apply IncidLP_morphism with l p; [assumption| |assumption].
apply Equivalence.equiv_reflexive_obligation_1, EqL_Equiv.
Defined.

Lemma same_side__plane : forall A B l,
  same_side A B l -> exists p, IncidP A p /\ IncidP B p /\ IncidLP l p.
Proof.
intros A B l [P [[HAl [HPl [X [HXl HAXP]]]] [HBl [_ [Y [HYl HBYP]]]]]].
destruct (betH_colH A X P HAXP) as [HCol1 [HAX [HXP HAP]]].
destruct (betH_colH B Y P HBYP) as [HCol2 [HBY [HYP HBP]]].
destruct (colH_dec A B P) as [HCol|HNCol].
- destruct (other_point_on_line X l HXl) as [Z [HXZ HZl]].
  assert (HNCol' : ~ ColH X Z A)
    by (intros [m [HXm [HZm HAm]]];
        apply HXZ, (inter_incid_uniquenessH A X Z l m); assumption).
  destruct (plane_existence X Z A HNCol') as [p [HXp [HZp HAp]]].
  exists p; repeat split; [assumption| |apply (line_on_plane X Z); assumption].
  apply (line_on_plane' A P); [assumption|assumption| |Col].
  apply (line_on_plane' A X); Col.
- destruct (plane_existence A B P HNCol) as [p [HAp [HBp HPp]]].
  exists p; repeat split; [assumption|assumption|].
  apply (line_on_plane X Y); trivial.
  + intro; subst Y; apply HNCol, (colH_trans X P); Col.
  + apply (line_on_plane' A P); Col.
  + apply (line_on_plane' B P); Col.
Qed.

Lemma same_side_prime__plane : forall A B C D,
  same_side' A B C D ->
  exists p, IncidP A p /\ IncidP B p /\ IncidP C p /\ IncidP D p.
Proof.
intros A B C D [HCD Hss].
destruct (line_existence C D HCD) as [l [HCl HDl]].
destruct (same_side__plane A B l (Hss l HCl HDl)) as [p [HAp [HBp Hlp]]].
exists p; repeat split; [assumption|assumption|apply Hlp, HCl|apply Hlp, HDl].
Qed.

Lemma cut_same_side_cut : forall P X Y l,
  cut l P X -> same_side X Y l -> cut l P Y.
Proof.
intros P X Y l Hcut Hss.
assert (HNcut := same_side_not_cut X Y l Hss).
destruct (eq_dec_pointsH X Y) as [|HXY]; [subst; assumption|].
assert (HYl : ~ IncidL Y l) by (destruct Hss as [T [_ [HYl _]]]; assumption).
assert (Hdup := Hcut); destruct Hdup as [HPl [HXl [A [HAl HPAX]]]].
destruct (betH_expand P A X HPAX) as [_ [HPA [HAX [HPX HCol1]]]].
destruct (colH_dec P X Y) as [HCol|HNCol].
- assert (HAY : A <> Y) by (intro; subst; contradiction).
  assert (HCol' : ColH A X Y) by ColHR.
  repeat split; [assumption|assumption|exists A; split; [assumption|]].
  destruct (between_one A X Y HAX HAY HXY HCol') as [HBet|[HBet|HBet]].
  + destruct (betH_trans P A X Y HPAX HBet) as [HBet' _]; exact HBet'.
  + destruct (betH_trans0 X Y A P HBet) as [HBet' _]; Bet.
  + exfalso; apply HNcut.
    repeat split; [assumption|assumption|exists A; split; assumption].
- destruct (plane_existence P X Y HNCol) as [p [HPp [HXp HYp]]].
  destruct (same_side__plane X Y l Hss) as [q [HXq [HYq Hlq]]].
  assert (Hlp : IncidLP l p).
    {
    assert (Heq : EqP p q); [|rewrite Heq; assumption].
    apply (plane_uniqueness P X Y); trivial.
    apply (line_on_plane' A X); [assumption|apply Hlq, HAl|assumption|Col].
    }
  destruct (pasch P X Y l p HNCol HPp HXp HYp Hlp HYl Hcut) as [Hcut'|Hcut'];
  [assumption|contradiction].
Qed.

(** Theorem 11 of Hilbert: the angles at the base of an isosceles triangle are
    congruent *)

Lemma isosceles_congaH : forall A B C,
  ~ ColH A B C -> CongH A B A C -> CongaH A B C A C B.
Proof.
intros A B C HNCol HCong.
destruct (ncolH_distincts A B C HNCol) as [HAB [HBC HAC]].
apply (cong_5 A B C A C B); [assumption|intro; apply HNCol; Col|assumption
                           |apply congH_sym; assumption|].
apply conga_comm; intro; apply HNCol; Col.
Qed.

Lemma cong_distincts : forall A B C D, A <> B -> congruent A B C D -> C <> D.
Proof.
intros A B C D HAB [[_ [_ HCD]]|[HAB' _]]; [assumption|contradiction].
Qed.

Lemma cong_sym : forall A B C D, congruent A B C D -> congruent C D A B.
Proof.
intros A B C D [[HCong [HAB HCD]]|[HAB HCD]];
[left; repeat split; [apply congH_sym|..]; assumption|right; split; assumption].
Qed.

Lemma cong_trans : forall A B C D E F,
  congruent A B C D -> congruent C D E F -> congruent A B E F.
Proof.
intros A B C D E F [[HCong1 [HAB HCD]]|[HAB HCD]]
       [[HCong2 [HCD' HEF]]|[HCD' HEF]];
[left; repeat split; [apply (cong_pseudo_transitivity C D A B E F);
                      [apply congH_sym|]|..]; assumption
|contradiction|contradiction|right; split; assumption].
Qed.

Lemma betH_not_congH : forall A B C, BetH A B C -> ~ CongH A B A C.
Proof.
intros A B C HBet HCong.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC _]]]].
apply HBC.
destruct (between_out B A) as [P HP]; [auto|].
apply (construction_uniqueness P A B C);
[Bet|apply (betH_trans2 P A B C); [Bet|assumption]|assumption].
Qed.

Lemma congH_permlr : forall A B C D,
  A <> B -> C <> D -> CongH A B C D -> CongH B A D C.
Proof.
intros A B C D HAB HCD HCong.
apply cong_pseudo_transitivity with A B; [apply congH_perm, HAB|].
apply cong_pseudo_transitivity with C D;
[apply congH_sym|apply congH_perm]; assumption.
Qed.

Lemma congH_perms : forall A B C D,
  A <> B -> C <> D -> CongH A B C D ->
  CongH B A C D /\ CongH A B D C /\ CongH C D A B /\
  CongH D C A B /\ CongH C D B A /\ CongH D C B A /\ CongH B A D C.
Proof.
intros A B C D HAB HCD HCong.
repeat split; eauto using congH_permlr, congH_perm, cong_pseudo_transitivity.
Qed.

Lemma congH_perml : forall A B C D,
  A <> B -> C <> D -> CongH A B C D -> CongH B A C D.
Proof.
intros A B C D HAB HCD HCong.
destruct (congH_perms A B C D HAB HCD HCong) as [HCong' _]; exact HCong'.
Qed.

Lemma bet_cong3_bet : forall A B C A' B' C',
  A' <> B' -> B' <> C' -> A' <> C' -> BetH A B C -> ColH A' B' C' ->
  CongH A B A' B' -> CongH B C B' C' -> CongH A C A' C' ->
  BetH A' B' C'.
Proof.
intros A B C A' B' C' HA'B' HB'C' HA'C' HBet HCol HCong1 HCong2 HCong3.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol']]]].
destruct (between_one A' B' C' HA'B' HA'C' HB'C' HCol) as [|[HBet'|HBet']];
[assumption|exfalso..].
- apply between_comm in HBet'.
  destruct (segment_constructionH B C B C HBC HBC) as [B'' [HBCB'' HCong]].
  destruct (betH_trans A B C B'' HBet HBCB'') as [HABB'' HACB''].
  destruct (betH_expand A B B'' HABB'') as [_ [_ [_ [HAB'' _]]]].
  destruct (betH_expand B C B'' HBCB'') as [_ [_ [HCB'' _]]].
  assert (HCong' : CongH A B'' A' B').
    {
    apply (addition A C B'' A' C' B');
    [apply between_col, HACB''|apply between_col, HBet'
    |apply bet_disjoint, HACB''|apply bet_disjoint, HBet'|assumption|].
    apply (cong_pseudo_transitivity C B);
    auto using congH_sym, congH_perml, cong_permr.
    }
  apply (betH_not_congH A B B'' HABB''), congH_sym; [assumption|].
  apply (cong_pseudo_transitivity A' B');
  [apply (congH_sym A B'')|apply (congH_sym A B)]; assumption.
- apply between_comm in HBet'.
  destruct (segment_constructionH C A A B) as [B'' [HCAB'' HCong]];
  [auto|auto|].
  destruct (betH_expand C A B'' HCAB'') as [_ [_ [HAB'' [HCB'' _]]]].
  destruct (betH_trans0 C B A B'') as [_ HCBB'']; [Bet|assumption|].
  assert (HCong' : CongH C B'' C' B').
    {
    apply (addition C A B'' C' A' B');
    [apply between_col, HCAB''|apply between_col, HBet'
    |apply bet_disjoint, HCAB''|apply bet_disjoint, HBet'| |].
    - apply cong_permr, congH_perml; auto.
    - apply (cong_pseudo_transitivity A B); [apply congH_sym|]; auto.
    }
  apply (betH_not_congH C B B'' HCBB'').
  apply (cong_pseudo_transitivity C' B');
  [apply cong_permr, congH_perml, (congH_sym B C); auto
  |apply (congH_sym C B'')]; auto.
Qed.

Lemma betH_congH3_outH_betH : forall A B C A' B' C',
  BetH A B C -> outH A' B' C' -> CongH A C A' C' -> CongH A B A' B' ->
  BetH A' B' C'.
Proof.
intros A B C A' B' C' HBet [HBet'|[HBet'|[HA'B' HEq]]] HCong1 HCong2;
[assumption|exfalso..].
- destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol]]]].
  destruct (betH_expand A' C' B' HBet') as [_ [HA'C' [HC'B' [HA'B' HCol']]]].
  destruct (segment_constructionH A' B' B C HA'B' HBC) as [C'' [HBet'' HCong]].
  destruct (betH_expand A' B' C'' HBet'') as [_ [_ [HB'C'' [HA'C'' HCol'']]]].
  assert (HCong' : CongH A' C'' A C)
    by (apply (addition A' B' C'' A B C); auto using bet_disjoint, congH_sym).
  destruct (betH_trans0 A' C' B' C'' HBet' HBet'') as [_ HA'C'C''].
  apply (betH_not_congH A' C' C'' HA'C'C'').
  apply (cong_pseudo_transitivity A C); [assumption|apply congH_sym; auto].
- subst C'.
  apply (betH_not_congH A B C HBet).
  destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol]]]].
  apply (cong_pseudo_transitivity A' B'); apply congH_sym; auto.
Qed.

Lemma outH_sym : forall A B C, A <> C -> outH A B C -> outH A C B.
Proof.
intros A B C HAC [HBet|[HBet|[HAB HEq]]];
[right; left; assumption|left; assumption|subst; right; right; auto].
Qed.

Lemma soustraction_betH : forall A B C A' B' C',
  BetH A B C -> BetH A' B' C' -> CongH A B A' B' -> CongH A C A' C' ->
  CongH B C B' C'.
Proof.
intros A B C A' B' C' HBet HBet' HCong1 HCong2.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC _]]]].
destruct (betH_expand A' B' C' HBet') as [_ [HA'B' [HB'C' [HA'C' _]]]].
destruct (segment_constructionH A' B' B C HA'B' HBC) as [C1 [HC1 HCong]].
destruct (betH_distincts A' B' C1 HC1) as [_ [HB'C1 _]].
assert (HCong' : CongH A C A' C1)
  by (apply addition_betH with B B'; auto using congH_sym).
destruct (between_out B A) as [X HX]; [auto|].
destruct (between_out B' A') as [X' HX']; [auto|].
assert (HC'C1 : C' = C1).
  {
  apply construction_uniqueness with X' A'.
  - apply (betH_trans2 X' A' B' C'); auto using between_comm.
  - apply (betH_trans2 X' A' B' C1); auto using between_comm.
  - apply cong_pseudo_transitivity with A C; auto using congH_sym.
  }
subst; auto using congH_sym.
Qed.

Lemma ncolH_expand : forall A B C,
  ~ ColH A B C -> ~ ColH A B C /\ A <> B /\ B <> C /\ A <> C.
Proof.
intros A B C HNCol.
destruct (ncolH_distincts A B C HNCol) as [HAB [HBC HAC]].
repeat split; assumption.
Qed.

Lemma betH_outH__outH : forall A B C D,
  BetH A B C -> outH B C D -> outH A C D.
Proof.
intros A B C D HBet [HBet'|[HBet'|[HCD HEq]]].
- left; destruct (betH_trans A B C D HBet HBet') as [_ HBet'']; exact HBet''.
- right; left; apply between_comm.
  destruct (betH_trans0 C D B A) as [_ HBet'']; [Bet|Bet|exact HBet''].
- subst; apply outH_trivial.
  destruct (betH_expand A B D HBet) as [_ [_ [_ [HAD _]]]]; exact HAD.
Qed.

(** First case of congruence of triangles *)

Lemma th12 : forall A B C A' B' C',
  ~ ColH A B C -> ~ ColH A' B' C' ->
  CongH A B A' B' -> CongH A C A' C' -> CongaH B A C B' A' C' ->
  CongaH A B C A' B' C' /\ CongaH A C B A' C' B' /\ CongH B C B' C'.
Proof.
intros A B C A' B' C' HNC HNC' HAB HAC HBAC.
destruct (ncolH_distincts A B C HNC) as [HAB' [HBC HAC']].
destruct (ncolH_distincts A' B' C' HNC') as [HA'B' [HB'C' HA'C']].
assert (HABC : CongaH A B C A' B' C') by (apply cong_5; assumption).
split; [assumption|].
split.
  {
  apply cong_5; [intro; apply HNC; Col|intro; apply HNC'; Col|..];
  [assumption|assumption|apply conga_permlr, HBAC].
  }
destruct (out_construction B' C' B C HBC HB'C') as [D' [HCong HOut]].
destruct (outH_expand B' C' D' HOut) as [_ [HCol [HB'D' _]]].
assert (HNC'' : ~ ColH A' B' D') by (intro; apply HNC'; ColHR).
assert (HBAD : CongaH B A C B' A' D').
  {
  apply (cong_5 B A C B' A' D');
  [intro; apply HNC; Col|intro; apply HNC''; Col
  |apply congH_permlr; assumption|apply congH_sym; assumption|].
  apply (conga_out_conga A B C A' B' C' A C A' D'); auto using outH_trivial.
  }
assert (HOut' : outH A' C' D').
  {
  apply (cong_4_uniqueness B A C A' C' B' C' D');
  [intro; apply HNC'; Col|intro; apply HNC; Col|assumption|assumption
  |apply same_side_prime_refl; assumption|].
  split; [assumption|intros l HA'l HB'l].
  apply (out_same_side B' C' D' l); [assumption| |assumption].
  intro; apply HNC'; line_col A' B' C'; Col.
  }
assert (C' = D'); [|subst; apply congH_sym; assumption].
apply (inter_uniquenessH B' C' A' C'); Col; [intro; apply HNC'; Col|].
apply outH_col; assumption.
Qed.

Lemma th14 : forall A B C D A' B' C' D',
  ~ ColH A B C -> ~ ColH A' B' C' -> CongaH A B C A' B' C' ->
  BetH A B D -> BetH A' B' D' ->
  CongaH C B D C' B' D'.
Proof.
intros A B C D A' B' C' D' HNC HNC' HABC HABD HABD'.
destruct (betH_expand A B D HABD) as [_ [HAB [HBD [HAD HC1]]]].
destruct (betH_expand A' B' D' HABD') as [_ [HAB' [HBD' [HAD' HC2]]]].
destruct (ncolH_distincts A B C HNC) as [_ [HBC HAC]].
destruct (ncolH_distincts A' B' C' HNC') as [_ [HBC' HAC']].
destruct (out_construction B' A' A B) as [A'' [HCA HOA]]; auto.
destruct (out_construction B' C' B C) as [C'' [HCC HOC]]; auto.
destruct (out_construction B' D' B D) as [D'' [HCD HOD]]; auto.
destruct (outH_expand B' A' A'' HOA) as [_ [HCA' [HBA'' _]]].
destruct (outH_expand B' C' C'' HOC) as [_ [HCC' [HBC'' _]]].
destruct (outH_expand B' D' D'' HOD) as [_ [HCD' [HBD'' _]]].
destruct (congH_perms B' A'' A B HBA'' HAB HCA)
  as [_ [_ [_ [HBA [HAB'' _]]]]].
destruct (congH_perms B' D'' B D HBD'' HBD HCD) as [_ [_ [HCD2 _]]].
assert (HBet : BetH A'' B' D'')
  by (apply (betH_outH2__betH A' B' D'); assumption).
destruct (betH_expand A'' B' D'' HBet) as [_ [_ [_ [HAD3 HC3]]]].
assert (HNC'' : ~ ColH A'' B' C'') by (intro; apply HNC'; ColHR).
destruct (ncolH_distincts A'' B' C'' HNC'') as [_ [_ HAC3]].
destruct (th12 B A C B' A'' C'') as [HBAC [_ HAC'']];
[intro; apply HNC; Col|intro; apply HNC''; Col|assumption
|apply congH_sym; assumption
|apply (conga_out_conga A B C A' B' C'); auto using outH_trivial|].
assert (HAD'' : CongH A D A'' D'')
  by (apply (addition_betH A B D A'' B' D''); assumption).
assert (HNC1 : ~ ColH A C D) by (intro; apply HNC; ColHR).
assert (HNC1' : ~ ColH A'' C'' D'') by (intro; apply HNC''; ColHR).
destruct (ncolH_distincts A C D HNC1) as [_ [HCD1 _]].
destruct (ncolH_distincts A'' C'' D'' HNC1') as [_ [HCD1' _]].
destruct (th12 A C D A'' C'' D'') as [_ [HADC HCD'']];
[assumption|assumption|assumption|assumption
|apply (conga_out_conga C A B C'' A'' B');
 [apply conga_permlr; assumption|apply outH_trivial; auto|left; assumption
 |apply outH_trivial; auto|left; assumption]|].
assert (HNC2 : ~ ColH D B C) by (intro; apply HNC; ColHR).
assert (HNC2' : ~ ColH D'' B' C'') by (intro; apply HNC''; ColHR).
assert (HDBC : CongaH D B C D'' B' C'').
  {
  apply (cong_5 D B C D'' B' C''); [assumption|assumption|..].
  - apply congH_permlr; assumption.
  - apply congH_permlr; assumption.
  - apply (conga_out_conga A D C A'' D'' C''); [assumption|..];
    [right; left; apply between_comm; assumption|apply outH_trivial; auto
    |right; left; apply between_comm; assumption|apply outH_trivial; auto].
  }
apply conga_permlr, (conga_out_conga D B C D'' B' C'');
auto using outH_trivial, outH_sym.
Qed.

Lemma congH_colH_betH : forall A B I,
  A <> B -> A <> I -> B <> I -> CongH I A I B -> ColH I A B -> BetH A I B.
Proof.
intros A B I HAB HAI HBI HCong HCol.
destruct (between_one I A B) as [HBet|[HBet|HBet]]; auto;
[exfalso; apply (betH_not_congH I A B); assumption
|exfalso; apply (betH_not_congH I B A); auto using between_comm, congH_sym].
Qed.

Definition cut' A B X Y :=
  X <> Y /\ forall l, IncidL X l -> IncidL Y l -> cut l A B.

Global Instance cut_morphism : Proper (EqL ==> eq ==> eq ==> iff) cut.
Proof.
intros l m Hlm A A' HA B B' HB; subst A' B'.
unfold cut; rewrite Hlm; split; intros [HAm [HBm [I [HIl HBet]]]];
repeat split; try assumption; exists I; split; [rewrite <- Hlm|
                                              |rewrite Hlm|]; assumption.
Defined.

Global Instance same_side_morphism :
  Proper (eq ==> eq ==> EqL ==> iff) same_side.
Proof.
intros A A' HA B B' HB l m Hlm; subst A' B'.
unfold same_side; split; intros [P [HcutA HcutB]]; exists P;
[rewrite <- Hlm|rewrite Hlm]; split; assumption.
Defined.

Lemma plane_separation : forall A B X Y p,
  ~ ColH A X Y -> ~ ColH B X Y ->
  IncidP A p -> IncidP B p -> IncidP X p -> IncidP Y p ->
  cut' A B X Y \/ same_side' A B X Y.
Proof.
intros A B X Y p HNC1 HNC2 HAp HBp HXp HYp.
assert (HD1 : X <> Y) by (intro; subst; Col).
line X Y l HD1.
destruct (cut_exists A l) as [C HC1]; [intro; apply HNC1; exists l; auto|].
destruct (eq_dec_pointsH A B) as [|HD2];
[subst; right; apply same_side_prime_refl; intro; apply HNC1; Col|].
assert (HD3 : A <> C) by (apply cut_distinct with l; auto).
destruct (eq_dec_pointsH B C) as [|HD4].
- subst; left; split; auto; intros m HXm HYm.
  destruct HC1 as [HNI1 [HNI2 [I [HI HBet]]]].
  apply (line_uniqueness _ Y m l) in HXm; [|assumption..].
  rewrite HXm; repeat split; auto; exists I; split; auto.
- destruct (colH_dec A C B) as [HCol1|HNC3].
  + destruct HC1 as [HNI [HNIC [I [HInc HCol2]]]].
    apply between_col in HCol2; assert (HE : ColH A I B) by ColHR.
    apply between_one in HE; auto;
    [|intro; subst; apply HNC1|intro; subst; apply HNC2]; try exists l; auto.
    destruct HE as [HE|[HE|HE]];
    [left|right; split; auto; intros m HXm HYm;
          apply (line_uniqueness _ Y m l) in HXm;
          try rewrite HXm in *; auto;
          apply out_same_side with I; unfold outH; auto..].
    split; [intro; subst; Col|intros m HXm HYm].
    split; [intro; apply HNC1; exists m; auto|].
    split; [intro; apply HNC2; exists m; auto|].
    exists I; split; auto.
    apply (line_uniqueness _ Y m l) in HXm; try rewrite HXm; auto.
  + assert (Hlp : IncidLP l p) by (apply (line_on_plane X Y); trivial).
    assert (HCp : IncidP C p).
      {
      destruct HC1 as [_ [_ [I [HI1 HI2]]]].
      destruct (betH_colH A I C HI2) as [HCol [HAI _]].
      apply (line_on_plane' A I); trivial.
      apply (line_on_plane X Y l); assumption.
      }
    elim (pasch A C B l p); auto; intro HC2;
    try (apply HNC2; exists l; auto); [left|right];
    split; auto; intros m HXm HYm;
    apply (line_uniqueness _ Y m l) in HXm; try rewrite HXm;
    try (exists C; split); auto; apply cut_comm; auto.
Qed.

Lemma same_side_comm : forall A B l,
  same_side A B l -> same_side B A l.
Proof.
intros A B l [P [HcutA HcutB]]; exists P; split; assumption.
Qed.

Lemma same_side_not_incid : forall A B l,
  same_side A B l -> ~ IncidL A l /\ ~ IncidL B l.
Proof.
intros A B l [P [[HAl _] [HBl _]]]; split; assumption.
Qed.

Lemma out_same_side' : forall X Y A B C l,
  X <> Y -> IncidL X l -> IncidL Y l -> IncidL A l -> ~ IncidL B l ->
  outH A B C ->
  same_side' B C X Y.
Proof.
intros X Y A B C l HXY HXl HYl HAl HBl HOut.
split; [assumption|].
intros m HXm HYm.
rewrite <- (line_uniqueness X Y l m); [|assumption..].
apply out_same_side with A; assumption.
Qed.

Lemma same_side_trans : forall A B C l,
  same_side A B l -> same_side B C l -> same_side A C l.
Proof.
intros A B C l [X [HcutA HcutB]] HBC.
exists X; split; [assumption|].
apply cut_comm, (cut_same_side_cut X B C l); [apply cut_comm|]; assumption.
Qed.

Lemma colH_IncidL__IncidL : forall A B C l,
  A <> B -> IncidL A l -> IncidL B l -> ColH A B C -> IncidL C l.
Proof.
intros A B C l HAB HAl HBl [m [HAm [HBm HCm]]].
rewrite (line_uniqueness A B l m); assumption.
Qed.

Lemma IncidL_not_IncidL__not_colH : forall A B C l,
  A <> B -> IncidL A l -> IncidL B l -> ~ IncidL C l -> ~ ColH A B C.
Proof.
intros A B C l HAB HAl HBl HCl HCol.
apply HCl, (colH_IncidL__IncidL A B); assumption.
Qed.

Lemma same_side_prime_not_colH : forall A B C D,
  same_side' A B C D -> ~ ColH A C D /\ ~ ColH B C D.
Proof.
intros A B C D [HCD Hss].
destruct (line_existence C D HCD) as [l [HCl HDl]].
destruct (same_side_not_incid A B l (Hss l HCl HDl)) as [HAl HBl].
split; intro HCol; [apply HAl|apply HBl];
apply colH_IncidL__IncidL with C D; Col.
Qed.

Lemma OS2__TS : forall O X Y Z,
  same_side' Y Z O X -> same_side' X Y O Z -> cut' X Z O Y.
Proof.
intros O X Y Z HOS1 HOS2.
assert (Hdup := HOS1); destruct Hdup as [HOX HOS1'].
assert (Hdup := HOS2); destruct Hdup as [HOZ HOS2'].
destruct (same_side_prime_not_colH Y Z O X HOS1) as [HNCYOX HNCZOX].
destruct (same_side_prime_not_colH X Y O Z HOS2) as [HNCXOZ HNCYOZ].
destruct (between_out Z O) as [Z' HZ']; [auto|].
destruct (betH_expand Z O Z' HZ') as [_ [HZO [HOZ' [HZZ' HColZ]]]].
assert (HTS : cut' Y Z' O X).
  {
  split; [assumption|intros l HOl HXl].
  destruct (same_side_not_incid Y Z l (HOS1' l HOl HXl)) as [HYl HZl].
  apply cut_comm, cut_same_side_cut with Z;
  [|apply same_side_comm, HOS1'; assumption].
  repeat split; [|assumption|exists O; split; [assumption|Bet]].
  intro HZ'l; apply HZl, colH_IncidL__IncidL with O Z'; Col.
  }
split; [intro; subst; apply HNCYOX; Col|intros l HOl HYl].
assert (HZ'l : ~ IncidL Z' l)
  by (intro; apply HNCYOZ; exists l; repeat split;
      [assumption|assumption|apply colH_IncidL__IncidL with O Z'; Col]).
apply cut_comm, cut_same_side_cut with Z'.
- repeat split; [|assumption|exists O; split; assumption].
  intro HZl; apply HNCYOZ; exists l; repeat split; assumption.
- destruct HTS as [_ HTS].
  destruct (line_existence O X HOX) as [m [HOm HXm]].
  destruct (HTS m HOm HXm) as [HYm [HZ'm [X' [HX'm HBet]]]].
  destruct (betH_expand Y X' Z' HBet) as [_ [HYX' [HX'Z' [HYZ' HColY]]]].
  apply same_side_trans with X'.
  + apply out_same_side with Y; [assumption|assumption|right; left; assumption].
  + apply same_side_comm, out_same_side with O;
    [assumption|intro HXl; apply HNCYOX; exists l; repeat split; assumption|].
    destruct (eq_dec_pointsH X X') as [|HXX'];
    [subst; apply outH_trivial; assumption|].
    assert (HColX' : ColH O X X') by (exists m; auto).
    destruct (eq_dec_pointsH O X') as [|HOX'];
    [subst; exfalso; apply HNCYOZ; ColHR|].
    destruct (between_one O X X' HOX HOX' HXX' HColX') as [HB|[HB|HB]];
    [left; assumption|right; left; Bet|exfalso].
    destruct (line_existence O Z HOZ) as [o [HOo HZo]].
    assert (HX'o : ~ IncidL X' o).
      {
      intro HX'o; assert (HCol' : ColH X' O Z) by (exists o; auto).
      apply HNCZOX; ColHR.
      }
    apply (same_side_not_cut X Y o (HOS2' o HOo HZo)).
    apply cut_same_side_cut with X'.
    * repeat split; [intro; apply HNCXOZ; exists o; auto|assumption|].
      exists O; split; assumption.
    * apply out_same_side with Z'; [|assumption|left; Bet].
      apply colH_IncidL__IncidL with Z O; Col.
Qed.

Lemma th15_aux_1 : forall H K O L H' K' O' L',
  ~ ColH H O L -> ~ ColH H' O' L' -> ~ ColH K O L -> ~ ColH K' O' L' ->
  same_side' H K O L -> same_side' H' K' O' L' -> cut' K L O H ->
  CongaH H O L H' O' L' -> CongaH K O L K' O' L' ->
  CongaH H O K H' O' K'.
Proof.
intros H K O L H' K' O' L' HNC1 HNC2 HNC3 HNC4 HOS1 HOS2 HCut HConga1 HConga2.
destruct (ncolH_distincts H O L HNC1) as [HHO [HOL _]].
destruct (ncolH_distincts H' O' L' HNC2) as [HHO' [HOL' _]].
destruct (ncolH_distincts K O L HNC3) as [HKO [_ HKL]].
destruct (ncolH_distincts K' O' L' HNC4) as [HKO' _].
assert (HP : forall A B C D, A <> B -> C <> D -> CongH A B C D ->
               CongH D C B A)
  by (intros A B C D HAB HCD HC; apply congH_permlr;
      [assumption|assumption|apply congH_sym; assumption]).
destruct (out_construction O' K' O K) as [K'' [HCong1 Hout1]]; auto.
destruct (out_construction O' L' O L) as [L'' [HCong2 Hout2]]; auto.
destruct (outH_expand O' K' K'' Hout1) as [_ [HC1 [HOK'' _]]].
destruct (outH_expand O' L' L'' Hout2) as [_ [HC2 [HOL'' _]]].
assert (HConga2' : CongaH K O L K'' O' L'')
  by (apply (conga_out_conga K O L K' O' L'); auto using outH_trivial).
line H O l HHO.
destruct HCut as [_ HCut]; destruct (HCut l) as [HKl [HLl [I [HIl HKIL]]]];
auto; clear HCut.
destruct (betH_expand K I L HKIL) as [_ [HKI [HIL [_ HC3]]]].
assert (HOI : O <> I) by (intro; subst; apply HNC3; Col).
assert (HOIH : outH O I H).
  {
  destruct (eq_dec_pointsH H I) as [|HHI]; [subst; apply outH_trivial; auto|].
  destruct (between_one O I H) as [HB|[HB|HB]]; auto;
  [line_col O I H; Col|left; assumption
  |right; left; apply between_comm; assumption|exfalso].
  line O L m HOL.
  assert (HIm : ~ IncidL I m) by (intro; apply HNC3; line_col O L I; ColHR).
  destruct HOS1 as [_ HOS1].
  apply (same_side_not_cut H K m); [apply HOS1; assumption|].
  apply cut_same_side_cut with I.
  - split; [intro; apply HNC1; line_col O L H; Col|].
    split; [assumption|exists O; split; [assumption|apply between_comm, HB]].
  - apply (out_same_side L I K m); [assumption|assumption|].
    left; apply between_comm; assumption.
  }
assert (HC5 : ColH O I H) by (apply outH_col; assumption).
destruct (out_construction O' H' O I) as [I' [HCong3 Hout3]]; auto.
destruct (outH_expand O' H' I' Hout3) as [_ [HC4 [HOI' _]]].
assert (HConga1' : CongaH I O L I' O' L'')
  by (apply (conga_out_conga H O L H' O' L');
      auto using outH_trivial, outH_sym).
assert (HIL' : I' <> L'') by (intro; subst; apply HNC2; ColHR).
assert (HNC5 : ~ ColH O I L) by (intro; apply HNC1; ColHR).
assert (HNC6 : ~ ColH O' I' L'') by (intro; apply HNC2; ColHR).
destruct (th12 O I L O' I' L'') as [_ [HConga3 HCong4]];
[assumption|assumption|apply congH_sym; assumption
|apply congH_sym; assumption|assumption|].
assert (HNC7 : ~ ColH O' K'' L'') by (intro; apply HNC4; ColHR).
destruct (ncolH_distincts O' K'' L'' HNC7) as [_ [HKL'' _]].
destruct (th12 O K L O' K'' L'') as [HConga4 [HConga5 HCong5]];
[intro; apply HNC3; Col|assumption|apply congH_sym; assumption
|apply congH_sym; assumption|assumption|].
assert (HBet : BetH K'' I' L'').
  {
  assert (Hout4 : outH L'' I' K'').
    {
    line O' L'' m HOL''.
    assert (HL'm : IncidL L' m)
      by (apply (colH_IncidL__IncidL O' L''); Col).
    apply (cong_4_uniqueness O L K L'' H' O' I' K'');
    [intro; apply HNC2; ColHR|intro; apply HNC3; Col| |assumption| |].
    - apply (conga_out_conga O L I O' L'' I'); [assumption|..];
      [apply outH_trivial; auto|left; apply between_comm; assumption
      |apply outH_trivial; auto|apply outH_trivial; auto].
    - apply (out_same_side' L'' O' O' H' I' m); auto.
      intro; apply HNC2; line_col O' L' H'; Col.
    - split; [auto|intros m' HL''m' HO'm'].
      assert (HL'm' : IncidL L' m')
        by (apply (colH_IncidL__IncidL O' L''); Col).
      destruct HOS2 as [_ HOS2].
      apply (same_side_trans H' K' K'' m'); [apply HOS2; assumption|].
      apply (out_same_side O' K' K'' m'); [assumption| |assumption].
      intro; apply HNC4; line_col O' L' K'; Col.
    }
  apply between_comm, (betH_congH3_outH_betH L I K L'' I' K'');
  [apply between_comm; assumption|assumption| |];
  apply congH_permlr; auto.
  }
destruct (betH_expand K'' I' L'' HBet) as [_ [HKI' [_ [_ HC6]]]].
assert (HCong6 : CongH I' K'' I K)
  by (apply (soustraction_betH L'' I' K'' L I K);
      [apply between_comm; assumption|apply between_comm; assumption
      |apply HP; auto|apply HP; auto]).
destruct (th12 K O I K'' O' I') as [HConga6 _];
[intro; apply HNC3; ColHR|intro; apply HNC7; ColHR
|apply HP; auto|apply HP; auto| |].
- apply (conga_out_conga O K L O' K'' L''); [assumption|..];
  [apply outH_trivial; auto|right; left; assumption
  |apply outH_trivial; auto|right; left; assumption].
- apply (conga_out_conga I O K I' O' K''); [apply conga_permlr, HConga6|..];
  [assumption|apply outH_trivial; auto
  |apply outH_sym; auto|apply outH_sym; auto].
Qed.

Lemma th15_aux : forall H K O L H' K' O' L',
  ~ ColH H O L -> ~ ColH H' O' L' -> ~ ColH K O L -> ~ ColH K' O' L' ->
  ~ ColH H O K ->
  same_side' H K O L -> same_side' H' K' O' L' ->
  CongaH H O L H' O' L' -> CongaH K O L K' O' L' ->
  CongaH H O K H' O' K'.
Proof.
intros H K O L H' K' O' L' HNC1 HNC2 HNC3 HNC4 HNC5 HOS1 HOS2 HConga1 HConga2.
destruct (same_side_prime__plane H K O L HOS1) as [p [HHp [HKp [HOp HLp]]]].
destruct (plane_separation K L O H p) as [HCut|HOS];
[intro; apply HNC5; Col|intro; apply HNC1; Col|assumption..| |].
- apply (th15_aux_1 H K O L H' K' O' L'); assumption.
- assert (HSS : forall A B X Y, same_side' A B X Y -> same_side' B A X Y)
    by (intros A B X Y [HXY HS]; split; [assumption|];
        intros m HXm HYm; apply same_side_comm, HS; assumption).
  apply conga_permlr, (th15_aux_1 K H O L K' H' O' L'); auto.
  apply (OS2__TS O H K L); assumption.
Qed.

Lemma th15 : forall H K O L H' K' O' L',
  ~ ColH H O L -> ~ ColH H' O' L' -> ~ ColH K O L -> ~ ColH K' O' L' ->
  ~ ColH H O K -> ~ ColH H' O' K' ->
  (cut' H K O L /\ cut' H' K' O' L') \/
  (same_side' H K O L /\ same_side' H' K' O' L') ->
  CongaH H O L H' O' L' -> CongaH K O L K' O' L' ->
  CongaH H O K H' O' K'.
Proof.
intros H K O L H' K' O' L' HNC1 HNC2 HNC3 HNC4 HNC5 HNC6 HE HConga1 HConga2.
destruct HE as [[HTS1 HTS2]|[HOS1 HOS2]];
[|apply (th15_aux H K O L H' K' O' L'); assumption].
assert (HSS : forall A B X Y S, ~ ColH A X Y -> BetH A X S -> cut' A B X Y ->
                same_side' S B X Y).
  {
  intros A B X Y S HNC HBet [HXY HCut]; split; [assumption|].
  intros m HXm HYm; exists A; split; [|apply cut_comm, HCut; assumption].
  destruct (betH_expand A X S HBet) as [_ [_ [HXS [_ HC]]]].
  split; [intro; apply HNC; line_col X Y S; ColHR|].
  split; [intro; apply HNC; line_col X Y A; Col|].
  exists X; split; [assumption|apply between_comm; assumption].
  }
destruct (between_out H O) as [S HS]; [intro; subst; apply HNC1; Col|].
destruct (between_out H' O') as [S' HS']; [intro; subst; apply HNC2; Col|].
destruct (betH_expand H O S HS) as [_ [_ [HOS [_ HC1]]]].
destruct (betH_expand H' O' S' HS') as [_ [_ [HOS' [_ HC2]]]].
assert (HConga3 : CongaH S O L S' O' L')
  by (apply conga_permlr, (th14 H O L S H' O' L' S'); assumption).
assert (HConga4 : CongaH S O K S' O' K').
  {
  apply (th15_aux S K O L S' K' O' L');
  [intro; apply HNC1; ColHR|intro; apply HNC2; ColHR|assumption|assumption
  |intro; apply HNC5; ColHR|apply (HSS H)|apply (HSS H')|assumption
  |assumption]; assumption.
  }
apply conga_permlr, (th14 S O K H S' O' K' H');
[intro; apply HNC5; ColHR|intro; apply HNC6; ColHR|assumption
|apply between_comm; assumption|apply between_comm; assumption].
Qed.

Lemma th17 : forall X Y Z1 Z2 I,
  ~ ColH X Y Z1 -> ~ ColH X Y Z2 -> ColH X I Y -> BetH Z1 I Z2 ->
  CongH X Z1 X Z2 -> CongH Y Z1 Y Z2 ->
  CongaH X Y Z1 X Y Z2.
Proof.
intros X Y Z1 Z2 I HNC1 HNC2 HCol HBet HCong1 HCong2.
destruct (ncolH_distincts X Y Z1 HNC1) as [HXY [HYZ1 HXZ1]].
destruct (ncolH_distincts X Y Z2 HNC2) as [_ [HYZ2 HXZ2]].
destruct (betH_expand Z1 I Z2 HBet) as [_ [HZ1I [HIZ2 [HZ1Z2 HCol']]]].
destruct (congH_perms X Z1 X Z2 HXZ1 HXZ2 HCong1)
  as [_ [_ [_ [_ [_ [_ HCong1']]]]]].
destruct (congH_perms Y Z1 Y Z2 HYZ1 HYZ2 HCong2)
  as [_ [_ [_ [_ [_ [_ HCong2']]]]]].
apply conga_permlr, (cong_5 Z1 Y X Z2 Y X);
[intro; apply HNC1; Col|intro; apply HNC2; Col|assumption|assumption|].
destruct (colH_dec Y Z1 Z2) as [HColY|HNColY];
destruct (colH_dec X Z1 Z2) as [HColX|HNColX].
- exfalso; apply HNC2; ColHR.
- assert (HBet' : BetH Z1 Y Z2) by (apply congH_colH_betH; auto).
  assert (HCongA := isosceles_congaH X Z1 Z2 HNColX HCong1).
  apply conga_permlr, conga_out_conga with X Z2 X Z1;
  auto using outH_trivial; right; left; Bet.
- assert (HBet' : BetH Z1 X Z2) by (apply congH_colH_betH; auto).
  assert (HCongA := isosceles_congaH Y Z1 Z2 HNColY HCong2).
  apply conga_out_conga with Y Z2 Y Z1; auto using outH_trivial;
  right; left; Bet.
- assert (HCongA1 := isosceles_congaH X Z1 Z2 HNColX HCong1).
  assert (HCongA2 := isosceles_congaH Y Z1 Z2 HNColY HCong2).
  apply conga_permlr, th15 with Z2 Z1; auto;
  try solve [intro; apply HNColX; Col|intro; apply HNColY; Col
            |intro; apply HNC1; Col|intro; apply HNC2; Col].
  destruct (plane_existence X Y Z1 HNC1) as [p [HXp [HYp HZ1p]]].
  assert (HZ2p : IncidP Z2 p).
    {
    apply (line_on_plane' Z1 I); trivial.
    apply (line_on_plane' X Y); Col.
    }
  destruct (plane_separation X Y Z1 Z2 p) as [HS|HS]; Col; [left|right];
  split; auto; destruct HS; split; auto.
Qed.

Lemma congaH_existence_congH : forall A B C O X P U V,
  U <> V -> ~ ColH P O X -> ~ ColH A B C ->
  exists Y, CongaH A B C X O Y /\ same_side' P Y O X /\ CongH O Y U V.
Proof.
intros A B C O X P U V HUV HNC1 HNC2.
destruct (ncolH_distincts A B C HNC2) as [HAB [HBC HAC]].
destruct (ncolH_distincts P O X HNC1) as [HPO [HOX HPX]].
destruct (cong_4_existence A B C O X P) as [Y' [HCongA HOS]]; auto.
destruct (same_side_prime_not_colH P Y' O X HOS) as [_ HNCol].
assert (HOY' : O <> Y') by (intro; subst; apply HNCol; Col).
destruct (out_construction O Y' U V) as [Y [HCong HOut]]; auto.
exists Y; split;
[apply conga_out_conga with A C X Y'; auto using outH_trivial|].
split; [|assumption].
split; [assumption|].
intros l HOl HXl.
destruct HOS as [_ HOS].
apply same_side_trans with Y'; [apply HOS; assumption|].
apply (out_same_side O Y' Y l); [assumption| |assumption].
intro HY'l; apply HNCol; exists l; repeat split; assumption.
Qed.

Lemma th18_aux : forall A B C A' B' C',
  ~ ColH A B C -> ~ ColH A' B' C' ->
  CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' ->
  CongaH B A C B' A' C'.
Proof.
intros A B C A' B' C' HNC1 HNC2 HCong1 HCong2 HCong3.
destruct (ncolH_distincts A B C HNC1) as [HAB [HBC HAC]].
destruct (ncolH_distincts A' B' C' HNC2) as [HA'B' [HB'C' HA'C']].
destruct (between_out B' C' HB'C') as [P HP].
destruct (betH_expand B' C' P HP) as [_ [_ [HC'P [HB'P HColP]]]].
destruct (congaH_existence_congH C A B A' C' B' A B)
  as [B0 [HCongA0 [HOS0 HCong0]]];
[assumption|intro; apply HNC2; Col|intro; apply HNC1; Col|].
destruct (congaH_existence_congH C A B A' C' P A B)
  as [B'' [HCongA'' [HOS'' HCong'']]];
[assumption|intro; apply HNC2; ColHR|intro; apply HNC1; Col|].
destruct (same_side_prime_not_colH B' B0 A' C' HOS0) as [_ HNC0].
destruct (same_side_prime_not_colH P B'' A' C' HOS'') as [_ HNC''].
destruct (ncolH_distincts B0 A' C' HNC0) as [HA'B0 [_ HC'B0]].
destruct (ncolH_distincts B'' A' C' HNC'') as [HA'B'' [_ HC'B'']].
assert (HCongB0 : CongH B C B0 C')
  by (apply (th12 A B C A' B0 C'); [assumption|intro; apply HNC0; Col
                                   |apply congH_sym; auto|assumption
                                   |apply conga_permlr; assumption]).
assert (HCongB'' : CongH B C B'' C')
  by (apply (th12 A B C A' B'' C'); [assumption|intro; apply HNC''; Col
                                    |apply congH_sym; auto|assumption
                                    |apply conga_permlr; assumption]).
assert (HCong4 : CongH A' B'' A' B0)
  by (apply cong_pseudo_transitivity with A B; auto using congH_sym).
assert (HCong5 : CongH B'' C' B0 C')
  by (apply cong_pseudo_transitivity with B C; auto using congH_sym).
assert (HCong6 : CongH A' B'' A' B')
  by (apply cong_pseudo_transitivity with A B; auto using congH_sym).
assert (HCong7 : CongH B'' C' B' C')
  by (apply cong_pseudo_transitivity with B C; auto using congH_sym).
destruct (line_existence A' C' HA'C') as [l [HA'l HC'l]].
assert (Hcut1 : cut l B' P).
  {
  repeat split; [intro; apply HNC2; exists l; auto| |].
  - intro HPl; apply HNC2.
    assert (HCol' : ColH A' C' P) by (exists l; auto); ColHR.
  - exists C'; split; assumption.
  }
assert (Hcut2 : cut l B' B'')
  by (apply (cut_same_side_cut B' P B'' l);
      [|destruct HOS'' as [_ HOS'']]; auto).
assert (Hcut3 : cut l B'' B0)
  by (apply (cut_same_side_cut B'' B' B0 l);
      [apply cut_comm|destruct HOS0 as [_ HOS0]; apply HOS0]; auto).
destruct Hcut2 as [_ [_ [I' [HI'l HI'2]]]].
destruct Hcut3 as [_ [_ [I [HIl HI2]]]].
destruct (congH_perms B'' C' B0 C') as [_ [_ [_ [_ [_ [_ HCong5']]]]]]; auto.
destruct (congH_perms B'' C' B' C') as [_ [_ [_ [_ [_ [_ HCong7']]]]]]; auto.
assert (HCongA1 : CongaH C' A' B'' C' A' B0)
  by (apply (th17 C' A' B'' B0 I);
      [intro; apply HNC''; Col|intro; apply HNC0; Col|exists l; auto
      |assumption..]).
assert (HCongA2 : CongaH C' A' B'' C' A' B')
  by (apply (th17 C' A' B'' B' I');
      [intro; apply HNC''; Col|intro; apply HNC2; Col|exists l; auto
      |Bet|assumption..]).
assert (HOut : outH A' B0 B').
  {
  apply (cong_4_uniqueness C' A' B'' A' B' C' B0 B'); try solve [intuition Col].
  apply same_side_prime_refl; intuition Col.
  }
apply conga_permlr, conga_out_conga with C B C' B0; auto using outH_trivial.
Qed.

Lemma th19 : forall O A B O1 A1 B1 O2 A2 B2,
  ~ ColH O A B -> ~ ColH O1 A1 B1 -> ~ ColH O2 A2 B2 ->
  CongaH A O B A1 O1 B1 -> CongaH A O B A2 O2 B2 ->
  CongaH A1 O1 B1 A2 O2 B2.
Proof.
intros O A B O1 A1 B1 O2 A2 B2 HNC HNC1 HNC2 HCongA1 HCongA2.
destruct (ncolH_distincts O A B HNC) as [HOA [HAB HOB]].
destruct (ncolH_distincts O1 A1 B1 HNC1) as [HO1A1 [HA1B1 HO1B1]].
destruct (ncolH_distincts O2 A2 B2 HNC2) as [HO2A2 [HA2B2 HO2B2]].
destruct (out_construction O1 A1 O A) as [A1' [HCong1 HOut1]]; auto.
destruct (out_construction O2 A2 O A) as [A2' [HCong2 HOut2]]; auto.
destruct (out_construction O1 B1 O B) as [B1' [HCong3 HOut3]]; auto.
destruct (out_construction O2 B2 O B) as [B2' [HCong4 HOut4]]; auto.
destruct (outH_expand O1 A1 A1' HOut1) as [_ [HColA1 [HO1A1' _]]].
destruct (outH_expand O2 A2 A2' HOut2) as [_ [HColA2 [HO2A2' _]]].
destruct (outH_expand O1 B1 B1' HOut3) as [_ [HColB1 [HO1B1' _]]].
destruct (outH_expand O2 B2 B2' HOut4) as [_ [HColB2 [HO2B2' _]]].
destruct (congH_perms O1 A1' O A) as [_ [_ [HCong1' _]]]; auto.
destruct (congH_perms O2 A2' O A) as [_ [_ [HCong2' _]]]; auto.
destruct (congH_perms O1 B1' O B) as [_ [_ [HCong3' _]]]; auto.
destruct (congH_perms O2 B2' O B) as [_ [_ [HCong4' _]]]; auto.
assert (HCong5 : CongH A B A1' B1')
  by (apply (th12 O A B O1 A1' B1');
      [assumption|intro; apply HNC1; ColHR|assumption|assumption|];
      apply conga_out_conga with A B A1 B1; auto using outH_trivial).
assert (HCong6 : CongH A B A2' B2')
  by (apply (th12 O A B O2 A2' B2');
      [assumption|intro; apply HNC2; ColHR|assumption|assumption|];
      apply conga_out_conga with A B A2 B2; auto using outH_trivial).
assert (HCongA : CongaH A1' O1 B1' A2' O2 B2')
  by (apply (th18_aux O1 A1' B1' O2 A2' B2');
      [intro; apply HNC1; ColHR|intro; apply HNC2; ColHR
      |apply cong_pseudo_transitivity with O A
      |apply cong_pseudo_transitivity with O B
      |apply cong_pseudo_transitivity with A B]; assumption).
apply conga_out_conga with A1' B1' A2' B2'; auto using outH_trivial, outH_sym.
Qed.

Lemma congaH_sym : forall A B C D E F,
  ~ ColH A B C -> ~ ColH D E F -> CongaH A B C D E F -> CongaH D E F A B C.
Proof.
intros A B C D E F HNC1 HNC2 HCongA.
apply (th19 B A C); [intro; apply HNC1; Col|intro; apply HNC2; Col
                    |intro; apply HNC1; Col|assumption|].
apply conga_refl; intro; apply HNC1; Col.
Qed.

Lemma congaH_commr : forall A B C D E F,
  ~ ColH A B C -> ~ ColH D E F -> CongaH A B C D E F -> CongaH A B C F E D.
Proof.
intros A B C D E F HNC1 HNC2 HCongA.
apply (th19 E D F B A C);
try solve [intro; apply HNC1; Col|intro; apply HNC2; Col];
[apply congaH_sym; assumption|apply conga_comm; intro; apply HNC2; Col].
Qed.

Lemma cong_preserves_col : forall A B C A' B' C',
  BetH A B C -> CongH A B A' B' -> CongH B C B' C' -> CongH A C A' C' ->
  ColH A' B' C'.
Proof.
intros A B C A' B' C' HBet HCong1 HCong2 HCong3.
destruct (colH_dec A' B' C') as [|HNCol]; [assumption|exfalso].
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol]]]].
destruct (ncolH_distincts A' B' C' HNCol) as [HA'B' [HB'C' HA'C']].
destruct (out_construction A' C' A B HAB HA'C') as [B'' [HCongB'' HOut]].
destruct (outH_expand A' C' B'' HOut) as [_ [HColB'' [HA'B'' _]]].
assert (HBet' : BetH A' B'' C')
  by (apply (betH_congH3_outH_betH A B C A' B'' C');
      auto using congH_sym, outH_sym).
destruct (segment_constructionH A' B' B C HA'B' HBC)
  as [C'' [HBet'' HCong'']].
destruct (betH_expand A' B'' C' HBet') as [_ [_ [HB''C' _]]].
destruct (betH_expand A' B' C'' HBet'')
  as [_ [_ [HB'C'' [HA'C'' HColC'']]]].
assert (HCong4 : CongH B C B'' C')
  by (apply (soustraction_betH A B C A' B'' C'); auto using congH_sym).
assert (HCong5 : CongH A' C'' A' C').
  {
  apply (addition A' B' C'' A' B'' C'); auto using bet_disjoint, between_col;
  [apply (cong_pseudo_transitivity A B)|apply (cong_pseudo_transitivity B C)];
  auto using congH_sym.
  }
assert (HNC1 : ~ ColH A' C'' C')
  by (intro; apply HNCol, (colH_trans A' C''); Col).
assert (HCongA1 := isosceles_congaH A' C'' C' HNC1 HCong5).
assert (HNC2 : ~ ColH B' C'' C') by (intro; apply HNCol; ColHR).
assert (HCongA2 : CongaH B' C'' C' B' C' C'')
  by (apply (isosceles_congaH B' C'' C'); [assumption|];
      apply (cong_pseudo_transitivity B C); auto using congH_sym).
destruct (ncolH_distincts B' C'' C' HNC2) as [_ [HC''C' _]].
assert (HCongA3 : CongaH A' C' C'' B' C' C'').
  {
  apply (th19 C'' A' C' C' A' C'' C' B' C'');
  [intro; apply HNC1; Col|intro; apply HNC1; Col|intro; apply HNC2; Col
  |assumption|].
  apply (conga_out_conga B' C'' C' B' C' C'' A' C' B' C'');
  [assumption|left; Bet|apply outH_trivial; auto..].
  }
assert (HOut' : outH C' A' B').
  {
  apply (cong_4_uniqueness A' C' C'' C' B' C'' A' B').
  - intro; apply HNC2; Col.
  - intro; apply HNC1; Col.
  - apply congaH_commr; [intro; apply HNC1; Col..|].
    apply conga_refl; intro; apply HNC1; Col.
  - apply congaH_commr;
    [intro; apply HNC1; Col|intro; apply HNC2; Col|assumption].
  - destruct (line_existence C' C'' (sym_not_eq HC''C')) as [l [HC'l HC''l]].
    apply (out_same_side' C' C'' C'' B' A' l); auto.
    + intro HB'l; apply HNC2; exists l; repeat split; assumption.
    + left; Bet.
  - apply same_side_prime_refl; intro; apply HNC2; Col.
  }
apply outH_col in HOut'; apply HNCol; Col.
Qed.

Lemma cong_preserves_col_stronger : forall A B C A' B' C',
  A <> B -> A <> C -> B <> C ->
  ColH A B C -> CongH A B A' B' -> CongH B C B' C' -> CongH A C A' C' ->
  ColH A' B' C'.
Proof.
intros A B C A' B' C' HAB HAC HBC HCol HCong1 HCong2 HCong3.
destruct (eq_dec_pointsH A' B'); [subst; Col|].
destruct (eq_dec_pointsH A' C'); [subst; Col|].
destruct (eq_dec_pointsH B' C'); [subst; Col|].
destruct (between_one A B C) as [HBet|[HBet|HBet]]; [assumption..| | |].
- apply cong_preserves_col with A B C; assumption.
- cut (ColH B' C' A'); [Col|].
  apply cong_preserves_col with B C A; [assumption|assumption|
                                       apply congH_permlr; auto..].
- cut (ColH B' A' C'); [Col|].
  apply cong_preserves_col with B A C; [assumption|apply congH_permlr; auto
                                       |assumption..].
Qed.

Lemma betH_congH2__False : forall A B C A' B' C',
  BetH A B C -> BetH A' C' B' -> CongH A B A' B' -> CongH A C A' C' ->
  False.
Proof.
intros A B C A' B' C' HBet HBet' HCong1 HCong2.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC _]]]].
destruct (betH_expand A' C' B' HBet') as [_ [HA'C' [HC'B' [HA'B' _]]]].
destruct (segment_constructionH A' B' B C HA'B' HBC) as [C0 [HBet0 HCong0]].
assert (HCong3 : CongH A' C0 A C)
  by (apply addition_betH with B' B; auto using congH_sym).
destruct (betH_trans0 A' C' B' C0 HBet' HBet0) as [_ HBet''].
destruct (betH_expand A' C' C0 HBet'') as [_ [_ [_ [HA'C0 _]]]].
apply (betH_not_congH A' C' C0 HBet'').
apply cong_pseudo_transitivity with A C; auto using congH_sym.
Qed.

Lemma cong_preserves_bet : forall A B C A' B' C',
  A' <> B' -> B' <> C' -> A' <> C' ->
  BetH A B C -> CongH A B A' B' -> CongH B C B' C' -> CongH A C A' C' ->
  BetH A' B' C'.
Proof.
intros A B C A' B' C' HA'B' HB'C' HA'C' HBet HCong1 HCong2 HCong3.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol]]]].
assert (HCol' : ColH A' B' C')
  by (apply cong_preserves_col_stronger with A B C; Col).
destruct (between_one A' B' C' HA'B' HA'C' HB'C' HCol') as [HB|[HB|HB]].
- assumption.
- apply betH_congH3_outH_betH with A B C; [assumption|right; left; Bet
                                           |assumption|assumption].
- exfalso; apply betH_congH2__False with C B A C' B' A';
  [Bet|Bet|..]; auto using cong_permr, congH_perml.
Qed.

Lemma axiom_five_segmentsH : forall A A' B B' C C' D D',
  A <> D -> A' <> D' -> B <> D -> B' <> D' -> C <> D -> C' <> D' ->
  CongH A B A' B' -> CongH B C B' C' -> CongH A D A' D' -> CongH B D B' D' ->
  BetH A B C -> BetH A' B' C' -> A' <> D' ->
  CongH C D C' D'.
Proof.
intros A A' B B' C C' D D' HAD HA'D' HBD HB'D' HCD HC'D'
       HCong1 HCong2 HCong3 HCong4 HBet HBet' _.
destruct (betH_expand A B C HBet) as [_ [HAB [HBC [HAC HCol1]]]].
destruct (betH_expand A' B' C' HBet') as [_ [HA'B' [HB'C' [HA'C' HCol2]]]].
assert (HCong5 : CongH A C A' C')
  by (apply addition_betH with B B'; assumption).
destruct (colH_dec A B D) as [HCol|HNCol].
- destruct (between_one A B D HAB HAD HBD HCol) as [HB|[HB|HB]].
  + assert (HB' : BetH A' B' D')
      by (apply cong_preserves_bet with A B D; assumption).
    destruct (out2_out1 A' B' D' C') as [HB''|HB''];
    [auto|assumption..| |].
    * assert (HB3 : BetH A D C).
        {
        destruct (out2_out A B D C) as [HB3|HB3]; [auto|assumption..| |].
        - destruct (betH_trans A B D C HB HB3) as [_ HB4]; exact HB4.
        - exfalso; apply betH_congH2__False with B C D B' C' D';
          try assumption.
          destruct (betH_trans0 A' B' D' C' HB' HB'') as [HB4 _]; exact HB4.
        }
      apply congH_permlr; [auto|auto|].
      apply (soustraction_betH A D C A' D' C'); assumption.
    * assert (HB3 : BetH A C D).
        {
        destruct (out2_out1 A B D C) as [HB3|HB3]; [auto|assumption..| |];
        [exfalso; apply betH_congH2__False with A D C A' D' C'|];
        assumption.
        }
      apply (soustraction_betH A C D A' C' D'); assumption.
  + assert (HB' : BetH B' D' A')
      by (apply cong_preserves_bet with B D A; auto;
          apply congH_permlr; auto).
    destruct (betH_trans0 A D B C) as [_ HB3]; [Bet|assumption|].
    destruct (betH_trans0 A' D' B' C') as [_ HB4]; [Bet|assumption|].
    apply congH_permlr; [auto|auto|].
    apply (soustraction_betH A D C A' D' C'); assumption.
  + assert (HB' : BetH B' A' D')
      by (apply cong_preserves_bet with B A D; auto;
          apply congH_permlr; auto).
    apply congH_permlr; [auto|auto|].
    apply congH_permlr; [auto|auto|].
    apply addition_betH with B B';
    [apply (betH_trans2 C B A D); Bet|apply (betH_trans2 C' B' A' D'); Bet
    |apply congH_permlr; auto|assumption].
- assert (HNCol' : ~ ColH A' B' D')
    by (intro; apply HNCol, cong_preserves_col_stronger with A' B' D';
        auto using congH_sym).
  assert (HCongA : CongaH B A D B' A' D') by (apply th18_aux; assumption).
  apply (th12 A C D A' C' D'); [| |assumption|assumption|].
  + intro; apply HNCol; apply colH_trans with A C; Col.
  + intro; apply HNCol'; ColHR.
  + apply conga_out_conga with B D B' D'; [assumption|left; assumption
    |apply outH_trivial; auto|left; assumption|apply outH_trivial; auto].
Qed.

Lemma five_segment : forall A A' B B' C C' D D',
  congruent A B A' B' -> congruent B C B' C' -> congruent A D A' D' ->
  congruent B D B' D' -> betweenNonStrict A B C ->
  betweenNonStrict A' B' C' -> A <> B ->
  congruent C D C' D'.
Proof.
intros A A' B B' C C' D D' HCong1 HCong2 HCong3 HCong4 HBet HBet' HAB.
destruct HBet as [HBet|[|]]; [|contradiction|].
- assert (HA'B' : A' <> B') by (apply cong_distincts with A B; assumption).
  destruct (betH_expand A B C HBet) as [_ [_ [HBC [HAC _]]]].
  assert (HB'C' : B' <> C') by (apply cong_distincts with B C; assumption).
  destruct HBet' as [HBet'|[|]]; [|contradiction..].
  destruct (betH_expand A' B' C' HBet') as [_ [_ [_ [HA'C' _]]]].
  destruct HCong1 as [[HCong1 _]|[HF _]]; [|contradiction].
  destruct HCong2 as [[HCong2 _]|[HF _]]; [|contradiction].
  destruct HCong3 as [[HCong3 [HAD HA'D']]|[HAD HA'D']];
  destruct HCong4 as [[HCong4 [HBD HB'D']]|[HBD HB'D']].
  + destruct (eq_dec_pointsH C D) as [|HCD];
    [subst; right; split; [reflexivity|]|].
    * assert (HCong5 : CongH B' C' B' D')
        by (apply cong_pseudo_transitivity with B D; assumption).
      assert (HBet'' : BetH A' B' D').
        {
        apply cong_preserves_bet with A' B' C'; auto using congH_refl.
        apply cong_pseudo_transitivity with A D; [|assumption].
        apply addition with B B'; auto using bet_disjoint, between_col.
        }
      apply construction_uniqueness with A' B'; assumption.
    * assert (HC'D' : C' <> D').
        {
        intro; subst D'.
        assert (HCong5 : CongH B D B C)
          by (apply cong_pseudo_transitivity with B' C'; apply congH_sym;
              auto).
        assert (HBet'' : BetH A B D)
          by (apply cong_preserves_bet with A' B' C';
              auto using congH_refl, congH_sym).
        apply HCD, construction_uniqueness with A B;
        auto using congH_sym, congH_refl.
        }
      left; repeat split; [|assumption..].
      apply axiom_five_segmentsH with A A' B B'; auto.
  + subst D D'; left; repeat split; [apply congH_permlr|..]; auto.
  + subst D D'; left; repeat split; [|auto..].
    apply addition with B B';
    auto using bet_disjoint, between_col, between_comm;
    apply congH_permlr; auto.
  + subst; contradiction.
- subst C.
  assert (HB'C' : B' = C')
    by (apply cong_identity with B; apply cong_sym; assumption).
  subst; assumption.
Qed.

Lemma bet_comm:
  forall (A B C : Point), betweenNonStrict A B C -> betweenNonStrict C B A.
Proof.
unfold betweenNonStrict.
intros A B C H.
destruct H as [|[|]]; Bet.
Qed.

Lemma bet_trans : forall A B C D,
  betweenNonStrict A B D -> betweenNonStrict B C D -> betweenNonStrict A B C.
Proof.
unfold betweenNonStrict.
intros A B C D [HABD|[|]] [HBCD|[|]]; subst; auto.
- left; apply between_comm, (betH_trans0 D C B A); Bet.
- exfalso; apply (between_diff D C D HBCD); reflexivity.
Qed.

Lemma cong_transitivity : forall A B C D E F,
  congruent A B E F -> congruent C D E F -> congruent A B C D.
Proof.
intros A B C D E F HCong1 HCong2.
apply cong_inner_transitivity with E F; auto using cong_sym.
Qed.

Lemma cong_permT : forall A B, congruent A B B A.
Proof.
intros A B.
destruct (eq_dec_pointsH A B) as [|HAB];
[subst; right; split; reflexivity|left; repeat split; auto using congH_perm].
Qed.

Lemma pasch_general_case : forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  A <> P -> P <> C -> B <> Q -> Q <> C ->
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B) ->
  exists X, betweenNonStrict P X B /\ betweenNonStrict Q X A.
Proof.
intros A B C P Q HBet1 HBet2 HAP HPC HBQ HQC HNBets.
destruct (eq_dec_pointsH A B) as [|HAB];
[subst; exfalso; apply HNBets; left; right; left; reflexivity|].
destruct (eq_dec_pointsH B C) as [|HBC];
[subst; exfalso; apply HNBets; left; right; right; reflexivity|].
destruct (eq_dec_pointsH A C) as [|HAC];
[subst; exfalso; apply HNBets; right; left; right; right; reflexivity|].
apply inner_pasch_aux with C; auto.
apply bet_colH in HBet1.
intro HCol; apply HNBets.
assert (HCol' : ColH A B C) by (apply colH_trans with P C; Col).
destruct (between_one A B C HAB HAC HBC HCol') as [HB|[HB|HB]];
[left; left|right; left; left|right; right; left; Bet]; assumption.
Qed.

Lemma lower_dim_l :
  ~ (betweenNonStrict PP PQ PR \/ betweenNonStrict PQ PR PP \/
     betweenNonStrict PR PP PQ).
Proof.
intro HBets; destruct lower_dim_2 as [_ [_ [_ HNCol]]]; apply HNCol.
destruct HBets as [HBet|[HBet|HBet]]; apply bet_colH in HBet; Col.
Qed.

Lemma ColH_bets : forall A B C,
  ColH A B C ->
  betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B.
Proof.
intros A B C HCol.
destruct (eq_dec_pointsH A B); [left; right; left; assumption|].
destruct (eq_dec_pointsH B C); [left; right; right; assumption|].
destruct (eq_dec_pointsH A C); [subst; right; left; right; right; auto|].
destruct (between_one A B C) as [HBet|[HBet|HBet]]; [assumption..| | |];
unfold betweenNonStrict; auto using between_comm.
Qed.

Global Instance
  Gupta_inspired_variant_neutral_dimensionless_follows_from_Hilbert :
  Gupta_neutral_dec.
Proof.
exact (Build_Gupta_neutral_dec
       Point betweenNonStrict congruent eq_dec_pointsH
       cong_permT cong_transitivity cong_identity
       segment_construction five_segment
       bet_comm bet_trans pasch_general_case PP PQ PR lower_dim_l).
Defined.

Global Instance H_to_T : Tarski_neutral.
Proof.
apply GI_to_T.
Defined.

Global Instance H_to_T_PED :
  Tarski_neutral_dec H_to_T.
Proof.
split.
apply eq_dec_pointsH.
Defined.

Global Instance H_to_T_L2D : Tarski_lower_2D H_to_T.
Proof. apply GI_to_T_L2D. Defined.


Lemma col_colh : forall A B C, collinear A B C <-> ColH A B C.
Proof.
unfold collinear.
intros A B C; split; intro HCol; [|apply ColH_bets, HCol].
destruct HCol as [HBet|[HBet|HBet]]; apply bet_colH in HBet; Col.
Qed.

Lemma line_col : forall A B C l,
  IncidL A l -> IncidL B l -> IncidL C l -> collinear A B C.
Proof.
intros A B C l HA HB HC; apply col_colh; exists l; repeat split; assumption.
Qed.

Lemma bet__beth : forall A B C,
  A <> B -> B <> C -> betweenNonStrict A B C -> BetH A B C.
Proof.
intros A B C HAB HBC [|[|]]; try (subst B; exfalso); auto.
Qed.

Lemma coplanar_plane0 : forall A B C D X,
  ColH A B X -> ColH C D X ->
  exists p, IncidP A p /\ IncidP B p /\ IncidP C p /\ IncidP D p.
Proof.
intros A B C D X [l [HAl [HBl HXl]]] [m [HCm [HDm HXm]]].
destruct (other_point_on_line X l HXl) as [Y [HXY HYl]].
destruct (EqL_dec l m) as [Heq|Hneq].
- rewrite <- Heq in *.
  destruct (ncolH_exists X Y HXY) as [Z HNCol].
  destruct (plane_existence X Y Z HNCol) as [p [HXp [HYp HZp]]].
  assert (Hlp : IncidLP l p) by (apply (line_on_plane X Y); assumption).
  exists p; repeat split; auto.
- destruct (other_point_on_line X m HXm) as [Z [HXZ HZm]].
  assert (HNCol : ~ ColH X Y Z).
    {
    apply IncidL_not_IncidL__not_colH with l; [assumption..|].
    intro HZl; apply Hneq, (line_uniqueness X Z); assumption.
    }
  destruct (plane_existence X Y Z HNCol) as [p [HXp [HYp HZp]]].
  assert (Hlp : IncidLP l p) by (apply (line_on_plane X Y); assumption).
  assert (Hmp : IncidLP m p) by (apply (line_on_plane X Z); assumption).
  exists p; repeat split; auto.
Qed.

Lemma coplanar_plane1 : forall A B C D X,
  (betweenNonStrict A B X \/ betweenNonStrict B X A \/
   betweenNonStrict X A B) ->
  (betweenNonStrict C D X \/ betweenNonStrict D X C \/
   betweenNonStrict X C D) ->
  exists p, IncidP A p /\ IncidP B p /\ IncidP C p /\ IncidP D p.
Proof.
intros A B C D X HBets1 HBets2.
apply coplanar_plane0 with X;
[destruct HBets1 as [|[|]]|destruct HBets2 as [|[|]]]; Col.
Qed.

Lemma coplanar_plane : forall A B C D,
  Coplanar A B C D ->
  exists p, IncidP A p /\ IncidP B p /\ IncidP C p /\ IncidP D p.
Proof.
intros A B C D [X [[HCol1 HCol2]|[[HCol1 HCol2]|[HCol1 HCol2]]]].
- apply coplanar_plane1 with X; assumption.
- destruct (coplanar_plane1 A C B D X) as [p [HAp [HCp [HBp HDp]]]];
  [assumption..|exists p; repeat split; assumption].
- destruct (coplanar_plane1 A D B C X) as [p [HAp [HDp [HBp HCp]]]];
  [assumption..|exists p; repeat split; assumption].
Qed.

Lemma plane_coplanar : forall A B C D p,
  IncidP A p -> IncidP B p -> IncidP C p -> IncidP D p ->
  Coplanar A B C D.
Proof.
intros A B C D p HA HB HC HD.
destruct (colH_dec A B C) as [HCol|HNCol];
[apply col__coplanar, col_colh, HCol|].
assert (HAB : A <> B) by (intro; subst; apply HNCol; Col).
assert (HM : exists M, midpoint M A B) by (apply midpoint_existence).
destruct HM as [M HM].
destruct (midpoint_distinct_1 M A B HAB HM) as [HAM HBM].
destruct HM as [HBet HCong].
assert (HColM : ColH A B M) by Col.
destruct (eq_dec_pointsH D M) as [|HDM]; [exists D; subst; left; split; Col|].
destruct (line_existence D M HDM) as [l [HDl HMl]].
destruct (IncidL_dec A l) as [HAl|HAl].
- destruct HColM as [m [HAm [HBm HMm]]].
  assert (Heq : hilbert_axioms.EqL m l) by (apply (line_uniqueness M A); auto).
  rewrite Heq in *.
  exists A; right; left; split; [|apply line_col with l]; Col.
- assert (HBl : ~ IncidL B l).
    {
    intro HBl; destruct HColM as [m [HAm [HBm HMm]]].
    assert (Heq : hilbert_axioms.EqL m l)
      by (apply (line_uniqueness M B); auto).
    rewrite Heq in *; auto.
    }
  destruct (IncidL_dec C l) as [HCl|HCl];
  [exists M; left; split; [Col|apply line_col with l; assumption]|].
  assert (HMp : IncidP M p) by (apply (line_on_plane' A B); Col).
  destruct (pasch A B C l p) as [HI|HI]; trivial.
  + apply (line_on_plane D M); trivial.
  + repeat split; trivial; exists M; split; [|apply bet__beth]; auto.
  + destruct HI as [_ [_ [I [HIl HAIC]]]].
    apply coplanar_trans_1 with I.
    * rewrite col_colh; intro HCol; apply HNCol, (colH_trans A I); Col.
      intro; subst; auto.
    * exists I; right; left; split; apply col_colh; Col.
    * exists M; right; right; split; apply col_colh; [exists l|]; Col.
  + destruct HI as [_ [_ [I [HIl HBIC]]]].
    apply coplanar_perm_6, coplanar_trans_1 with I.
    * rewrite col_colh; intro HCol; apply HNCol, (colH_trans B I); Col.
      intro; subst; auto.
    * exists I; right; left; split; apply col_colh; Col.
    * exists M; right; right; split; apply col_colh; [exists l|]; Col.
Qed.

Lemma pars__para : forall A B C D l m,
  IncidL A l -> IncidL B l -> IncidL C m -> IncidL D m ->
  parallelNonReflexive A B C D -> Para l m.
Proof.
intros A B C D l m HA HB HC HD [HCop HNI].
assert (HAB : A <> B) by (intro; subst; apply HNI; exists C; split; Col).
assert (HCD : C <> D) by (intro; subst; apply HNI; exists A; split; Col).
split.
- intros [X [HXl HXm]]; apply HNI; exists X.
  rewrite 2 col_colh; split; [exists l|exists m]; repeat split; assumption.
- destruct (coplanar_plane A B C D HCop) as [p [HAp [HBp [HCp HDp]]]].
  exists p; split; [apply (line_on_plane A B)|apply (line_on_plane C D)];
  assumption.
Qed.

Lemma par__or_eq_para : forall A B C D l m,
  IncidL A l -> IncidL B l -> IncidL C m -> IncidL D m ->
  parallel A B C D -> Para l m \/ EqL l m.
Proof.
intros A B C D l m HA HB HC HD [HPars|[HAB [HCD [HCol1 HCol2]]]];
[left; apply (pars__para A B C D); assumption|right].
rewrite col_colh in *.
apply (line_uniqueness A B); trivial; apply (colH_IncidL__IncidL C D); Col.
Qed.

End HilbertContext_2.

#[global]
Hint Resolve betH_trans0 betH_trans1 betH2_out out2_out : bet.

#[global]
Hint Resolve congH_sym congH_perm congH_perml cong_permr congH_refl
     cong_pseudo_transitivity congH_perms: cong.

Ltac Cong := eauto 3 with cong.

Section HilbertContext_2D.

Context {Hi  : Hilbert_neutral_dimensionless}
        {H2D : Hilbert_neutral_2D Hi}.

Lemma plane_separation_2D : forall A B X Y,
  ~ ColH A X Y -> ~ ColH B X Y ->
  cut' A B X Y \/ same_side' A B X Y.
Proof.
intros A B X Y HNC1 HNC2.
assert (HD1 : X <> Y) by (intro; subst; Col).
line X Y l HD1.
destruct (cut_exists A l) as [C HC1]; [intro; apply HNC1; exists l; auto|].
destruct (eq_dec_pointsH A B) as [|HD2];
[subst; right; apply same_side_prime_refl; intro; apply HNC1; Col|].
assert (HD3 : A <> C) by (apply cut_distinct with l; auto).
destruct (eq_dec_pointsH B C) as [|HD4].
- subst; left; split; auto; intros m HXm HYm.
  destruct HC1 as [HNI1 [HNI2 [I [HI HBet]]]].
  apply (line_uniqueness _ Y m l) in HXm; [|assumption..].
  rewrite HXm; repeat split; auto; exists I; split; auto.
- destruct (colH_dec A C B) as [HCol1|HNC3].
  + destruct HC1 as [HNI [HNIC [I [HInc HCol2]]]].
    apply between_col in HCol2; assert (HE : ColH A I B) by ColHR.
    apply between_one in HE; auto;
    [|intro; subst; apply HNC1|intro; subst; apply HNC2]; try exists l; auto.
    destruct HE as [HE|[HE|HE]];
    [left|right; split; auto; intros m HXm HYm;
          apply (line_uniqueness _ Y m l) in HXm;
          try rewrite HXm in *; auto;
          apply out_same_side with I; unfold outH; auto..].
    split; [intro; subst; Col|intros m HXm HYm].
    split; [intro; apply HNC1; exists m; auto|].
    split; [intro; apply HNC2; exists m; auto|].
    exists I; split; auto.
    apply (line_uniqueness _ Y m l) in HXm; try rewrite HXm; auto.
  + elim (pasch_2D A C B l); auto; intro HC2;
    try (apply HNC2; exists l; auto); [left|right];
    split; auto; intros m HXm HYm;
    apply (line_uniqueness _ Y m l) in HXm; try rewrite HXm;
    try (exists C; split); auto; apply cut_comm; auto.
Qed.


Lemma betH2_congH2__eq : forall P Q A I,
  BetH P A Q -> BetH P I Q -> CongH A P A Q -> CongH I P I Q -> A = I.
Proof.
intros P Q A I HA HI HCongA HCongI.
destruct (betH_expand P A Q HA) as [_ [HPA [HAQ [HPQ _]]]].
destruct (betH_expand P I Q HI) as [_ [HPI [HIQ _]]].
destruct (eq_dec_pointsH A I) as [|HAI]; [assumption|exfalso].
destruct (betH2_out P A I Q) as [HBet|HBet]; [assumption..| |].
- assert (HBet' : BetH Q I A) by (destruct (betH_trans0 P A I Q); Bet).
  apply betH_congH2__False with P A I Q A I; Cong.
- assert (HBet' : BetH Q A I) by (destruct (betH_trans0 P I A Q); Bet).
  apply betH_congH2__False with P I A Q I A; Cong.
Qed.

Lemma col_upper_dim : forall A B C P Q,
  ColH A P Q -> P <> Q -> A <> B -> A <> C -> B <> C ->
  A <> P -> A <> Q -> B <> P -> B <> Q -> C <> P -> C <> Q ->
  CongH A P A Q -> CongH B P B Q -> CongH C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
intros A B C P Q HCol HPQ HAB HAC HBC HAP HAQ HBP HBQ HCP HCQ
       HCong1 HCong2 HCong3.
apply congH_colH_betH in HCol; auto.
assert (HMid : forall X, X <> P -> X <> Q -> CongH X P X Q -> ColH X P Q ->
                 X = A).
  {
  intros X HXP HXQ HCongX HColX; symmetry.
  apply (betH2_congH2__eq P Q A X); [|apply congH_colH_betH; auto|..]; easy.
  }
assert (HNC1 : ~ ColH B P Q)
  by (intro HColB; apply HAB; symmetry; apply HMid; auto).
assert (HNC2 : ~ ColH C P Q)
  by (intro HColC; apply HAC; symmetry; apply HMid; auto).
destruct (plane_separation_2D B C P Q HNC1 HNC2) as [[_ HCut]|HS].
- line P Q l HPQ.
  destruct (HCut l) as [HNI1 [HNI2 [I [HI HBet']]]]; [assumption..|].
  destruct (betH_expand B I C HBet') as [_ [HBI [HIC [_ HColI]]]].
  assert (HPI : P <> I).
    {
    intro; subst I; cut (ColH B Q C); [intro; apply HNC1; ColHR|].
    apply cong_preserves_col with B P C; Cong.
    }
  assert (HQI : Q <> I).
    {
    intro; subst I; cut (ColH B P C); [intro; apply HNC1; ColHR|].
    apply cong_preserves_col with B Q C; auto with cong.
    }
  assert (HColPQI : ColH P Q I) by (exists l; auto).
  assert (HCongA : CongaH I B P I B Q).
    {
    apply conga_out_conga with C P C Q;
    [|right; left; assumption|apply outH_trivial; auto
     |right; left; assumption|apply outH_trivial; auto].
    apply th18_aux; Cong; intro; [apply HNC1|apply HNC2]; ColHR.
    }
  destruct (th12 B I P B I Q) as [_ [_ HCong4]];
  Cong; [intro; apply HNC1; ColHR..|].
  assert (HIA : I = A) by (apply HMid; auto; Col).
  subst; right; right; left; Bet.
- assert (HNC3 : ~ ColH P B C).
    {
    intro HColPBC; cut (ColH B C Q); [intro; apply HNC1; ColHR|].
    apply cong_preserves_col_stronger with B C P; Cong; Col.
    }
  assert (HNC4 : ~ ColH Q B C).
    {
    intro HColQBC; apply HNC3; cut (ColH B C P); [Col|].
    apply cong_preserves_col_stronger with B C Q; Cong; Col.
    }
  destruct (plane_separation_2D P Q B C HNC3 HNC4) as [[_ HS']|HS'].
  + line B C lBC HBC.
    destruct (HS' lBC) as [_ [_ [I [HI HBet']]]]; [assumption..|].
    destruct (betH_expand P I Q HBet') as [_ [HPI [HIQ [_ HColPIQ]]]].
    destruct (between_one B I C) as [HBet''|[HBet''|HBet'']];
    [intro; subst; apply HNC1; Col|assumption|intro; subst; apply HNC2; Col
    |exists lBC; auto| | |].
    * exfalso; line P Q lPQ HPQ; destruct HS as [_ HS].
      apply (same_side_not_cut B C lPQ); [apply HS; assumption|].
      repeat split; [intro; apply HNC1; exists lPQ; auto
                    |intro; apply HNC2; exists lPQ; auto|].
      exists I; split; [|assumption].
      apply colH_IncidL__IncidL with P Q; auto; Col.
    * assert (HConga : CongaH P C I Q C I).
        {
        apply (th14 B C P I B C Q I);
        [intro; apply HNC3; Col|intro; apply HNC4; Col| |Bet..].
        apply th18_aux; Cong; intro; [apply HNC3|apply HNC4]; Col.
        }
      destruct (betH_expand I C B HBet'') as [_ [HIC [HCB _]]].
      destruct (th12 C P I C Q I) as [_ [_ HCong4]]; Cong;
      try (intro; apply HNC2; ColHR).
      assert (HIA : I = A) by (apply HMid; [auto|auto|Cong|Col]).
      subst; right; left; left; Bet.
    * assert (HConga : CongaH P B I Q B I).
        {
        apply (th14 C B P I C B Q I);
        [intro; apply HNC3; Col|intro; apply HNC4; Col| |Bet..].
        apply th18_aux; Cong; intro; [apply HNC3|apply HNC4]; Col.
        }
      destruct (betH_expand I B C HBet'') as [_ [HIB _]].
      destruct (th12 B P I B Q I) as [_ [_ HCong4]]; Cong;
      try (intro; apply HNC1; ColHR).
      assert (HIA : I = A) by (apply HMid; [auto|auto|Cong|Col]).
      subst; left; left; Bet.
  + assert (HOut : outH B P Q).
      {
      apply cong_4_uniqueness with C B P P C; try apply conga_refl;
      try apply same_side_prime_refl; try (intro; apply HNC3; Col); auto.
      apply th18_aux; Cong; intro; [apply HNC3|apply HNC4]; Col.
      }
    exfalso; apply HNC1, outH_col, HOut.
Qed.

Lemma TS_upper_dim : forall A B C P Q,
  cut' A B P Q -> P <> Q -> A <> B -> A <> C -> B <> C ->
  A <> P -> A <> Q -> B <> P -> B <> Q -> C <> P -> C <> Q ->
  CongH A P A Q -> CongH B P B Q -> CongH C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
intros A B C P Q [_ HCut] HPQ HAB HAC HBC HAP HAQ HBP HBQ HCP HCQ
       HCong1 HCong2 HCong3.
destruct (colH_dec A P Q) as [HColA|HNC1];
[apply (col_upper_dim A B C P Q); assumption|].
destruct (colH_dec B P Q) as [HColB|HNC2];
[destruct (col_upper_dim B C A P Q) as [|[|]]; auto|].
line P Q l HPQ.
destruct (HCut l) as [HNI1 [HNI2 [I [HI HBet]]]]; [assumption..|].
destruct (betH_expand A I B HBet) as [_ [HAI [HIB [_ HColI]]]].
assert (HColPQI : ColH P Q I) by (exists l; auto).
assert (HPI : P <> I).
  {
  intro; subst I.
  assert (HC : ColH A Q B) by (apply cong_preserves_col with A P B; Cong).
  apply HNC1; ColHR.
  }
assert (HQI : Q <> I).
  {
  intro; subst I.
  assert (HC : ColH A P B)
    by (apply cong_preserves_col with A Q B; auto with cong).
  apply HNC1; ColHR.
  }
assert (HCongA : CongaH I A P I A Q).
  {
  apply conga_out_conga with B P B Q;
  [|right; left; assumption|apply outH_trivial; auto
   |right; left; assumption|apply outH_trivial; auto].
  apply th18_aux; Cong; intro; [apply HNC1|apply HNC2]; ColHR.
  }
destruct (th12 A I P A I Q) as [_ [_ HCong4]]; Cong;
try (intro; apply HNC1; ColHR).
apply ColH_bets.
destruct (eq_dec_pointsH C I) as [|HCI]; [subst; Col|].
assert (HColACI : ColH A C I); [|ColHR].
destruct (col_upper_dim I A C P Q) as [HE|[HE|HE]]; Col;
apply bet_colH in HE; Col.
Qed.

Lemma cut'_comm: forall A B X Y, cut' A B X Y -> cut' B A X Y.
Proof.
intros A B X Y [HD H]; split; auto; intros l HI1 HI2; apply cut_comm; auto.
Qed.

Lemma TS_upper_dim_bis : forall A B C P Q I,
  BetH P I Q -> BetH I B A -> P <> Q -> A <> B -> A <> C -> B <> C ->
  A <> P -> A <> Q -> B <> P -> B <> Q -> C <> P -> C <> Q ->
  CongH A P A Q -> CongH B P B Q -> CongH C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
intros A B C P Q I HBet1 HBet2 HPQ HAB HAC HBC HAP HAQ HBP HBQ HCP HCQ
       HCong1 HCong2 HCong3.
destruct (colH_dec A P Q) as [HColA|HNC1];
[apply (col_upper_dim A B C P Q); assumption|].
destruct (colH_dec B P Q) as [HColB|HNC2];
[destruct (col_upper_dim B C A P Q) as [|[|]]; auto|].
destruct (betH_expand P I Q HBet1) as [_ [HPI [HIQ [_ HColPIQ]]]].
destruct (betH_expand I B A HBet2) as [_ [HIB [_ [HIA HColIBA]]]].
assert (HNC3 : ~ ColH A B P) by (intro; apply HNC1; ColHR).
assert (HNC4 : ~ ColH A B Q) by (intro; apply HNC1; ColHR).
assert (HCongA : CongaH P B I Q B I).
  {
  apply (th14 A B P I A B Q I); [assumption|assumption| |Bet..].
  apply th18_aux; Cong; intro; [apply HNC3|apply HNC4]; Col.
  }
destruct (th12 B P I B Q I) as [_ [_ HCong4]]; Cong;
try (intro; apply HNC3; ColHR).
apply ColH_bets.
destruct (eq_dec_pointsH C I) as [|HCI]; [subst; Col|].
assert (HColACI : ColH A C I); [|ColHR].
destruct (col_upper_dim I A C P Q) as [HE|[HE|HE]]; Col; Cong;
apply bet_colH in HE; Col.
Qed.

Lemma upper_dim : forall A B C P Q,
  P <> Q -> A <> B -> A <> C -> B <> C ->
  congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
intros A B C P Q HPQ HAB HAC HBC
       [[HCong1 [HAP HAQ]]|[]] [[HCong2 [HBP HBQ]]|[]] [[HCong3 [HCP HCQ]]|[]];
try (subst; contradiction).
destruct (colH_dec A P Q) as [HColA|HNC1];
[apply (col_upper_dim A B C P Q); assumption|].
destruct (colH_dec B P Q) as [HColB|HNC2];
[destruct (col_upper_dim B C A P Q) as [|[|]]; auto|].
destruct (colH_dec C P Q) as [HColC|HNC3];
[destruct (col_upper_dim C A B P Q) as [|[|]]; auto|].
destruct (plane_separation_2D A B P Q HNC1 HNC2) as [HS1|HS1];
[apply (TS_upper_dim A B C P Q); assumption|].
assert (HNC4 : ~ ColH P A B).
  {
  intro HColP.
  assert (HColQ : ColH A B Q)
    by (apply cong_preserves_col_stronger with A B P; Cong; Col).
  apply HNC1; ColHR.
  }
assert (HNC5 : ~ ColH Q A B).
  {
  intro HColQ; apply HNC4.
  assert (HColP : ColH A B P)
    by (apply cong_preserves_col_stronger with A B Q; Cong; Col).
  Col.
  }
destruct (plane_separation_2D P Q A B HNC4 HNC5) as [[_ HS3]|HS3].
- line A B lAB HAB.
  destruct (HS3 lAB) as [_ [_ [I [HI HBet]]]]; [assumption..|].
  destruct (betH_expand P I Q HBet) as [_ [HPI [HIQ [_ HColPIQ]]]].
  destruct (between_one A I B) as [HBet'|[HBet'|HBet']];
  [intro; subst; apply HNC1; Col|assumption|intro; subst; apply HNC2; Col
  |exists lAB; auto| | |].
  + exfalso; line P Q lPQ HPQ; destruct HS1 as [_ HS1].
    apply (same_side_not_cut A B lPQ); [apply HS1; assumption|].
    repeat split; [intro; apply HNC1; exists lPQ; auto
                  |intro; apply HNC2; exists lPQ; auto|].
    exists I; split; [|assumption].
    apply colH_IncidL__IncidL with P Q; auto; Col.
  + apply (TS_upper_dim_bis A B C P Q I); assumption.
  + destruct (TS_upper_dim_bis B A C P Q I) as [HE|[HE|HE]]; Bet;
    apply bet_comm in HE; auto.
- assert (HOut : outH A P Q).
    {
    apply cong_4_uniqueness with B A P P B; try apply conga_refl;
    try apply same_side_prime_refl; try (intro; apply HNC4; Col); auto.
    apply th18_aux; Cong; intro; [apply HNC4|apply HNC5]; Col.
    }
  exfalso; apply HNC1, outH_col, HOut.
Qed.

Global Instance H2D_to_T2D : Tarski_2D H_to_T_PED H_to_T_L2D.
Proof.
split; intros A B C P Q HPQ HCong1 HCong2 HCong3.
destruct (eq_dec_pointsH A B); [left; right; left; assumption|].
destruct (eq_dec_pointsH A C); [subst; right; left; right; right; auto|].
destruct (eq_dec_pointsH B C); [left; right; right; assumption|].
apply upper_dim with P Q; assumption.
Defined.

End HilbertContext_2D.

Section HilbertContext_3D.

Context {Hi  : Hilbert_neutral_dimensionless}
        {H3D : Hilbert_neutral_3D Hi}.

Lemma tarski_upper_dim : forall A B C P Q R,
  P <> Q -> Q <> R -> P <> R ->
  congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  congruent A P A R -> congruent B P B R -> congruent C P C R ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
cut upper_dim_3_axiom; [unfold upper_dim_3_axiom; auto|].
cut plane_intersection_axiom;
[apply upper_dim_3_equivalent_axioms; simpl; tauto|].
intros A B C D E F P HP1 HP2.
destruct (coplanar_plane A B C P HP1) as [p [Hp1 [Hp2 [Hp3 Hp4]]]].
destruct (coplanar_plane D E F P HP2) as [q [Hq1 [Hq2 [Hq3 Hq4]]]].
destruct (plane_intersection P p q) as [Q [HQp [HQq HPQ]]]; [assumption..|].
exists Q; repeat split; [apply plane_coplanar with p
                        |apply plane_coplanar with q|]; assumption.
Defined.

Global Instance Tarski_3D_follows_from_Hilbert_3D :
  Tarski_3D H_to_T_PED H_to_T_L2D.
Proof.
exists HS1 HS2 HS3 HS4;
[intro HCop; apply lower_dim_3, coplanar_plane, HCop|apply tarski_upper_dim].
Defined.

End HilbertContext_3D.

Require Export GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.

Section Hilbert_euclidean.

Context {Hi : Hilbert_neutral_dimensionless}
        {HE : Hilbert_euclidean Hi}.

Lemma Col__ColH : forall A B C, collinear A B C -> ColH A B C.
Proof. intros A B C [HBet|[HBet|HBet]]; apply bet_colH in HBet; Col. Qed.

Lemma ColH__Col : forall A B C, ColH A B C -> collinear A B C.
Proof. intros A B C HCol; apply ColH_bets in HCol; auto. Qed.

Lemma playfair_s_postulateH : playfair_s_postulate.
Proof.
intros A1 A2 B1 B2 C1 C2 P HPar1 HCol1 HPar2 HCol2.
destruct (par_distincts A1 A2 B1 B2 HPar1) as [_ [HA1A2 HB1B2]].
destruct (par_distincts A1 A2 C1 C2 HPar2) as [_ [_ HC1C2]].
destruct (line_existence A1 A2 HA1A2) as [l [Hl1 Hl2]].
destruct (IncidL_dec P l) as [HInc|HNInc].
- assert (HCol : collinear A1 A2 P) by (apply ColH__Col; exists l; auto).
  destruct (not_strict_par A1 A2 B1 B2 P) as [HB1 HB2]; Col.
  destruct (not_strict_par A1 A2 C1 C2 P) as [HC1 HC2]; Col.
  split; ColR.
- assert (HNC : ~ collinear A1 A2 P)
    by (intro HCol; apply HNInc, colH_IncidL__IncidL with A1 A2;
        [assumption..|apply Col__ColH, HCol]).
  assert (HPara : forall D1 D2 m, parallel A1 A2 D1 D2 -> collinear P D1 D2 ->
                    IncidL D1 m -> IncidL D2 m -> hilbert_axioms.Para l m).
    {
    intros D1 D2 m HPar HCol Hm1 Hm2.
    destruct (par_distincts A1 A2 D1 D2 HPar) as [_ [_ HD1D2]].
    destruct HPar as [[HCop HNI]|[_ [_ [HCol3 HCol4]]]];
    [|exfalso; apply HNC; ColR].
    split.
    - intros [I [HI1 HI2]]; apply HNI; exists I.
      split; apply ColH__Col; [exists l|exists m]; auto.
    - destruct (coplanar_plane A1 A2 D1 D2 HCop) as [p [Hp1 [Hp2 [Hp3 Hp4]]]].
      exists p; split;
      [apply line_on_plane with A1 A2|apply line_on_plane with D1 D2]; auto.
    }
  destruct (line_existence B1 B2 HB1B2) as [m1 [Hm11 Hm12]].
  destruct (line_existence C1 C2 HC1C2) as [m2 [Hm21 Hm22]].
  assert (HEq : hilbert_axioms.EqL m1 m2).
    {
    apply (euclid_uniqueness l P); [assumption
                                   |apply (HPara B1 B2); assumption
                                   |apply colH_IncidL__IncidL with B1 B2
                                   |apply (HPara C1 C2); assumption
                                   |apply colH_IncidL__IncidL with C1 C2];
    auto; apply Col__ColH; Col.
    }
  rewrite HEq in Hm11, Hm12; split; apply ColH__Col; exists m2; auto.
Qed.

End Hilbert_euclidean.

Section Hilbert_euclidean_ID.

Context {Hi   : Hilbert_neutral_dimensionless}
        {HE   : Hilbert_euclidean Hi}
        {HEID : Hilbert_euclidean_ID HE}.

Lemma decidability_of_intersectionH :
  parallel_postulates.decidability_of_intersection.
Proof.
intros A B C D.
destruct (eq_dec_pointsH A B) as [|HAB]; [subst; left; exists C; Col|].
destruct (eq_dec_pointsH C D) as [|HCD]; [subst; left; exists A; Col|].
destruct (line_existence A B HAB) as [l [Hl1 Hl2]].
destruct (line_existence C D HCD) as [m [Hm1 Hm2]].
destruct (hilbert_axioms.decidability_of_intersection l m)
  as [[I [HI1 HI2]]|HNI].
- left; exists I; split; apply ColH__Col; [exists l|exists m]; auto.
- right; intros [I [HCol1 HCol2]]; apply HNI; exists I; split;
  [apply colH_IncidL__IncidL with A B|apply colH_IncidL__IncidL with C D];
  auto; apply Col__ColH; Col.
Qed.

Lemma tarski_s_euclid : tarski_s_parallel_postulate.
Proof.
cut playfair_s_postulate; [|apply playfair_s_postulateH].
assert (H := equivalent_postulates_with_decidability_of_intersection_of_lines).
apply (H decidability_of_intersectionH); simpl; tauto.
Qed.

Global Instance H_euclidean_to_T_euclidean :
  Tarski_euclidean H_to_T_PED H_to_T_L2D.
Proof. split; apply tarski_s_euclid. Qed.

End Hilbert_euclidean_ID.