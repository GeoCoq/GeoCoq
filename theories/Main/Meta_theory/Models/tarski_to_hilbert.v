From Stdlib Require Import Morphisms.
Require Import GeoCoq.Axioms.hilbert_axioms.
Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.tarski_playfair.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.SPP_ID.
Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_3.
Require Import GeoCoq.Main.Meta_theory.Parallel_postulates.parallel_postulates.

Require Export GeoCoq.Main.Utils.triples.

Section T.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** We need a notion of line. *)

Definition Line := @Couple Tpoint.
Definition Lin := build_couple Tpoint.

Definition IncidentL := fun A l => collinear A (P1 l) (P2 l).

(** * Group I Incidence *)

(** For every pair of distinct points there is a line containing them. *)

Lemma axiom_line_existence : forall A B, A<>B ->
  exists l, IncidentL A l /\ IncidentL B l.
Proof.
intros A B HAB; exists (Lin A B HAB); unfold IncidentL.
intuition auto with col.
Qed.

(** We need a notion of equality over lines. *)

Definition EqL : relation Line := fun l m => forall X, IncidentL X l <->
  IncidentL X m.

Infix "=l=" := EqL (at level 70):type_scope.

Lemma incident_eq : forall A B l, forall H : A<>B,
 IncidentL A l -> IncidentL B l ->
 (Lin A B H) =l= l.
Proof.
intros A B l HAB HA HB X; unfold IncidentL in *; simpl.
assert (HCond := Cond l).
split; intro HX.
- destruct (eq_dec_points X B) as [|HXB]; [subst; assumption|].
  assert (HC1 : collinear (P1 l) A B)
    by (apply col_transitivity_1 with (P2 l); Col).
  assert (HC2 : collinear (P2 l) A B)
    by (apply (col_transitivity_2 (P1 l)); Col).
  apply (col3 A B); Col.
- apply (col3 (P1 l) (P2 l)); Col.
Qed.

(** Our equality is an equivalence relation. *)

Lemma eq_transitivity : forall l m n, l =l= m -> m =l= n -> l =l= n.
Proof.
intros l m n Hlm Hmn X; rewrite (Hlm X); apply Hmn.
Qed.

Lemma eq_reflexivity : forall l, l =l= l.
Proof. intros l X; reflexivity. Qed.

Lemma eq_symmetry : forall l m, l =l= m -> m =l= l.
Proof. intros l m Hlm X; symmetry; apply Hlm. Qed.

Instance EqL_Equiv : Equivalence EqL.
Proof.
split; [exact eq_reflexivity|exact eq_symmetry|exact eq_transitivity].
Defined.


(** The equality is compatible with IncidentL *)

Lemma eq_incident : forall A l m, l =l= m ->
 (IncidentL A l <-> IncidentL A m).
Proof. intros A l m Hlm; exact (Hlm A). Qed.

Instance incident_Proper (A:Tpoint) :
Proper (EqL ==>iff) (IncidentL A).
Proof. intros a b Hab; apply eq_incident, Hab. Defined.

Lemma axiom_Incid_morphism :
 forall P l m, IncidentL P l -> EqL l m -> IncidentL P m.
Proof. intros P l m HP Hlm; apply (Hlm P), HP. Qed.

Lemma axiom_Incid_dec : forall P l, IncidentL P l \/ ~IncidentL P l.
Proof.
intros P l.
unfold IncidentL.
apply col_dec.
Qed.

(** There is only one line going through two points. *)

Lemma axiom_line_uniqueness : forall A B l m, A <> B ->
 IncidentL A l -> IncidentL B l -> IncidentL A m -> IncidentL B m ->
 l =l= m.
Proof.
intros A B l m HAB HAl HBl HAm HBm.
apply eq_transitivity with (Lin A B HAB); [apply eq_symmetry|];
apply incident_eq; assumption.
Qed.

(** Every line contains at least two points. *)

Lemma axiom_two_points_on_line : forall l,
  { A : Tpoint & { B | IncidentL B l /\ IncidentL A l /\ A <> B}}.
Proof.
intro l; exists (P1 l), (P2 l); unfold IncidentL.
repeat split; [Col|Col|exact (Cond l)].
Qed.

(** Definition of the collinearity predicate.
 We say that three points are collinear if they belongs to the same line. *)

Definition Col_H := fun A B C =>
  exists l, IncidentL A l /\ IncidentL B l /\ IncidentL C l.

(** We show that the notion of collinearity we just defined is equivalent to the
 notion of collinearity of Tarski. *)

Lemma cols_coincide_1 : forall A B C, Col_H A B C -> collinear A B C.
Proof.
intros A B C [l [HA [HB HC]]]; unfold IncidentL in *.
apply (col3 (P1 l) (P2 l)); [exact (Cond l)|Col..].
Qed.

Lemma cols_coincide_2 : forall A B C, collinear A B C -> Col_H A B C.
Proof.
intros A B C HCol.
destruct (eq_dec_points A B) as [HAB|HAB].
- subst B; destruct (eq_dec_points A C) as [HAC|HAC].
  + subst C; destruct (another_point A) as [B HAB].
    exists (Lin A B HAB); unfold IncidentL; intuition auto with col.
  + exists (Lin A C HAC); unfold IncidentL; intuition auto with col.
- exists (Lin A B HAB); unfold IncidentL; intuition auto with col.
Qed.

Lemma cols_coincide : forall A B C, collinear A B C <-> Col_H A B C.
Proof.
intros A B C; split; [apply cols_coincide_2|apply cols_coincide_1].
Qed.

Lemma ncols_coincide : forall A B C, ~ collinear A B C <-> ~ Col_H A B C.
Proof.
intros A B C.
split; intros HNCol HCol; apply HNCol, cols_coincide, HCol.
Qed.

(** There exists three non collinear points. *)

Lemma lower_dim' : PA <> PB /\ PB <> PC /\ PA <> PC /\ ~ Col_H PA PB PC.
Proof.
assert (HNCol : ~ collinear PA PB PC) by (apply lower_dim).
assert_diffs.
apply ncols_coincide in HNCol.
repeat split; auto.
Qed.

(** We need a notion of plane. *)

Record Plane := Plan {M1; M2; M3; NCol : ~ Col_H M1 M2 M3}.

Definition IncidentP := fun A p => Coplanar (M1 p) (M2 p) (M3 p) A.

(** For every triplet of non collinear points there is a plane containing
    them. *)

Lemma axiom_plane_existence : forall A B C, ~ Col_H A B C ->
  exists p, IncidentP A p /\ IncidentP B p /\ IncidentP C p.
Proof.
intros A B C HNCol.
exists (Plan A B C HNCol).
unfold IncidentP; simpl; repeat split; Cop.
Qed.

(** We need a notion of equality over planes. *)

Definition EqP : relation Plane := fun p q => forall X, IncidentP X p <->
  IncidentP X q.

Infix "=p=" := EqP (at level 70):type_scope.

Lemma incidentp_eqp : forall A B C p, forall H : ~ Col_H A B C,
 IncidentP A p -> IncidentP B p -> IncidentP C p ->
 (Plan A B C H) =p= p.
Proof.
intros A B C p HNCol HA HB HC X.
unfold IncidentP in *; simpl.
assert (Hp := NCol p).
apply ncols_coincide in Hp.
apply ncols_coincide in HNCol.
split; intro; [apply coplanar_pseudo_trans with A B C; trivial|];
apply coplanar_pseudo_trans with (M1 p) (M2 p) (M3 p); Cop.
Qed.

(** Our equality is an equivalence relation. *)

Lemma eqp_transitivity : forall p q r, p =p= q -> q =p= r -> p =p= r.
Proof.
intros p q r Hpq Hqr X; rewrite (Hpq X); apply Hqr.
Qed.

Lemma eqp_reflexivity : forall p, p =p= p.
Proof. intros p X; reflexivity. Qed.

Lemma eqp_symmetry : forall p q, p =p= q -> q =p= p.
Proof. intros p q Hpq X; symmetry; apply Hpq. Qed.

Instance EqP_Equiv : Equivalence EqP.
Proof.
split; [exact eqp_reflexivity|exact eqp_symmetry|exact eqp_transitivity].
Defined.


(** The equality is compatible with IncidentL *)

Lemma eqp_incidentp : forall A p q, p =p= q ->
 (IncidentP A p <-> IncidentP A q).
Proof.
intros A p q H.
exact (H A).
Qed.

Instance incidentp_Proper (A:Tpoint) :
Proper (EqP ==>iff) (IncidentP A).
Proof. intros a b Hab; apply eqp_incidentp, Hab. Defined.

Lemma axiom_Incidp_morphism :
 forall M p q, IncidentP M p -> EqP p q -> IncidentP M q.
Proof. intros M p q HM Hpq; apply (Hpq M), HM. Qed.

Lemma axiom_Incidp_dec : forall M p, IncidentP M p \/ ~ IncidentP M p.
Proof.
intros M p.
apply cop_dec.
Qed.

(** There is only one plane going through three non collinear points. *)

Lemma axiom_plane_uniqueness : forall A B C p q, ~ Col_H A B C ->
 IncidentP A p -> IncidentP B p -> IncidentP C p ->
 IncidentP A q -> IncidentP B q -> IncidentP C q ->
 p =p= q.
Proof.
intros A B C p q HNCol HAp HBp HCp HAq HBq HCq.
apply eqp_transitivity with (Plan A B C HNCol); [apply eqp_symmetry|];
apply incidentp_eqp; assumption.
Qed.

(** Every plane contains at least one point. *)

Lemma axiom_one_point_on_plane : forall p,
  { A | IncidentP A p }.
Proof.
intro p.
exists (M1 p).
unfold IncidentP; Cop.
Qed.

(** Definition of a line belonging to a plane.
    We say that a line belongs to a plane if every point of the line belongs to
    the plane. *)

Definition  IncidentLP := fun l p => forall A, IncidentL A l -> IncidentP A p.

(** If two distinct points of a line belong to a plane, then the line belongs
    to the plane. *)

Lemma axiom_line_on_plane : forall A B l p, A <> B ->
 IncidentL A l -> IncidentL B l -> IncidentP A p -> IncidentP B p ->
 IncidentLP l p.
Proof.
intros A B l p HAB HAl HBl HAp HBp X HXl.
destruct (ex_ncol_cop (M1 p) (M2 p) (M3 p) A B HAB) as [C [HCp HNCol]].
apply ncols_coincide in HNCol.
assert (Heq : (Plan A B C HNCol) =p= p) by (apply incidentp_eqp; auto).
rewrite <- Heq.
unfold IncidentP; simpl.
exists X; left; split.
apply cols_coincide_1; exists l; repeat split; assumption.
Col.
Qed.

(** * Group II Order *)

(** Definition of the Between predicate of Hilbert.
    Note that it is different from the Between of Tarski.
    The Between of Hilbert is strict. *)

Definition Between_H := fun A B C =>
  betweenNonStrict A B C /\ A <> B /\ B <> C /\ A <> C.

Lemma axiom_between_col :
 forall A B C, Between_H A B C -> Col_H A B C.
Proof.
intros A B C [HB [HAB [HBC HAC]]]; exists (Lin A B HAB); unfold IncidentL.
intuition auto with col.
Qed.

Lemma axiom_between_diff :
 forall A B C, Between_H A B C -> A<>C.
Proof. intros A B C [_ [_ [_ HAC]]]; assumption. Qed.

(** If B is between A and C, it is also between C and A. *)

Lemma axiom_between_comm : forall A B C, Between_H A B C -> Between_H C B A.
Proof.
intros A B C [HB [HAB [HBC HAC]]]; split; [Between|repeat split; auto].
Qed.



Lemma axiom_between_out :
 forall A B, A <> B -> exists C, Between_H A B C.
Proof.
intros A B HAB; destruct (segment_construction A B A B) as [C [HB HC]].
exists C; repeat split; auto; intro; treat_equalities; tauto.
Qed.

Lemma axiom_between_only_one :
 forall A B C,
 Between_H A B C -> ~ Between_H B C A.
Proof.
intros A B C [HB1 [HAB [HBC HAC]]] [HB2 _].
apply HBC, (between_equality B C A); Between.
Qed.

Lemma between_one : forall A B C,
 A<>B -> A<>C -> B<>C -> collinear A B C ->
 Between_H A B C \/ Between_H B C A \/ Between_H B A C.
Proof.
intros A B C HAB HAC HBC HCol; unfold collinear, Between_H in *.
destruct HCol as [|[|]]; [left|right..]; Between.
Qed.


Lemma axiom_between_one : forall A B C,
 A<>B -> A<>C -> B<>C -> Col_H A B C ->
 Between_H A B C \/ Between_H B C A \/ Between_H B A C.
Proof.
intros A B C HAB HAC HBC HCol.
apply between_one; [assumption..|apply cols_coincide_1, HCol].
Qed.

(** Axiom of Pasch, (Hilbert version). *)

(** First we define a predicate which means that the line l intersects the
    segment AB. *)

Definition cut := fun l A B =>
  ~ IncidentL A l /\ ~ IncidentL B l /\ exists I, IncidentL I l /\
  Between_H A I B.

(** We show that this definition is equivalent to the predicate TS of Tarski. *)

Lemma cut_two_sides : forall l A B, cut l A B <->
  oppositeSides (P1 l) (P2 l) A B.
Proof.
intros l A B; unfold cut, oppositeSides, IncidentL; split.
- intros [HA [HB [I [HI [HBet _]]]]].
  split; [assumption|split; [assumption|exists I; split; assumption]].
- intros [HA [HB [I [HI HBet]]]].
  split; [assumption|split; [assumption|exists I; split; [assumption|]]].
  repeat split; [assumption|intro; subst; contradiction..|].
  intro; treat_equalities; contradiction.
Qed.

Lemma cop_plane_aux : forall A B C D, Coplanar A B C D -> A <> B ->
  exists p, IncidentP A p /\ IncidentP B p /\ IncidentP C p /\ IncidentP D p.
Proof.
  intros A B C D HCop HAB.
  destruct (col_dec A B C) as [|HNCol]; [destruct (col_dec A B D) as [|HNCol]|].
  - destruct (not_col_exists A B HAB) as [E HNCol].
    apply ncols_coincide in HNCol.
    exists (Plan A B E HNCol).
    unfold IncidentP; simpl; repeat split; Cop.
  - apply ncols_coincide in HNCol.
    exists (Plan A B D HNCol).
    unfold IncidentP; simpl; repeat split; Cop.
  - apply ncols_coincide in HNCol.
    exists (Plan A B C HNCol).
    unfold IncidentP; simpl; repeat split; Cop.
Qed.

Lemma cop_plane : forall A B C D, Coplanar A B C D ->
  exists p, IncidentP A p /\ IncidentP B p /\ IncidentP C p /\ IncidentP D p.
Proof.
  intros A B C D HCop.
  destruct (eq_dec_points A B) as [|HAB]; [destruct (eq_dec_points A C);
    [destruct (eq_dec_points A D)|]|].
  - destruct (another_point D) as [E].
    destruct (cop_plane_aux D E E E) as [p []]; Cop.
    subst; exists p; repeat split; assumption.
  - destruct (cop_plane_aux A D B C) as [p]; Cop.
    spliter; exists p; repeat split; assumption.
  - destruct (cop_plane_aux A C B D) as [p]; Cop.
    spliter; exists p; repeat split; assumption.
  - apply (cop_plane_aux A B C D HCop HAB).
Qed.

Lemma plane_cop: forall A B C D p,
  IncidentP A p -> IncidentP B p -> IncidentP C p -> IncidentP D p ->
  Coplanar A B C D.
Proof.
  unfold IncidentP.
  intros A B C D p HA HB HC HD.
  assert (HNCol := NCol p).
  apply ncols_coincide in HNCol.
  apply coplanar_pseudo_trans with (M1 p) (M2 p) (M3 p); assumption.
Qed.

Lemma axiom_pasch : forall A B C l p, ~ Col_H A B C ->
 IncidentP A p -> IncidentP B p -> IncidentP C p -> IncidentLP l p ->
 ~ IncidentL C l ->
 cut l A B -> cut l A C \/ cut l B C.
Proof.
intros A B C l p HNCol HAp HBp HCp Hlp HCl Hcut.
apply cut_two_sides in Hcut.
assert (HNColA : ~ collinear A (P1 l) (P2 l)) by (destruct Hcut; assumption).
assert (HCop : Coplanar (P1 l) (P2 l) A C)
  by (apply plane_cop with p; trivial; apply Hlp; unfold IncidentL; simpl; Col).
destruct (cop__one_or_two_sides (P1 l) (P2 l) A C HCop HNColA HCl)
  as [HTS|HOS].
- left; apply cut_two_sides, HTS.
- right; apply cut_two_sides, l9_2, l9_8_2 with A; assumption.
Qed.

Lemma Incid_line :
 forall P A B l, A<>B ->
 IncidentL A l -> IncidentL B l -> collinear P A B -> IncidentL P l.
Proof.
intros P A B [C D HCD] HAB HA HB HCol; unfold IncidentL in *; simpl in *; ColR.
Qed.




(** * Group III Congruence *)

(** The cong predicate of Hilbert is the same as the one of Tarski: *)

Definition outH := fun P A B => Between_H P A B \/ Between_H P B A \/ (P <> A /\
  A = B).

Lemma out_outH : forall P A B, onRay P A B -> outH P A B.
Proof.
intros P A B [HPA [HPB [HBet|HBet]]]; unfold outH;
destruct (eq_dec_points A B) as [|HAB];
solve [right; right; split; auto|left; repeat split; auto|
       right; left; repeat split; auto].
Qed.

Lemma axiom_hcong_1_existence : forall A B A' P l,
  A <> B -> A' <> P ->
  IncidentL A' l -> IncidentL P l ->
  exists B', IncidentL B' l /\ outH A' P B' /\ congruent A' B' A B.
Proof.
intros A B A' P l HAB HA'P HA' HP.
destruct (l6_11_existence A' A B P) as [B' [HOut HCong]]; [auto..|].
exists B'; split; [|split; [apply out_outH, l6_6, HOut|assumption]].
unfold IncidentL in *; destruct l as [X Y HXY]; simpl in *; ColR.
Qed.

Lemma axiom_hcong_1_uniqueness :
 forall A B l M A' B' A'' B'', IncidentL M l ->
  IncidentL A' l -> IncidentL B' l ->
  IncidentL A'' l -> IncidentL B'' l ->
  Between_H A' M B' -> congruent M A' A B ->
  congruent M B' A B -> Between_H A'' M B'' ->
  congruent M A'' A B -> congruent M B'' A B ->
  (A' = A'' /\ B' = B'') \/ (A' = B'' /\ B' = A'').
Proof.
intros A B l M A' B' A'' B'' HM HA' HB' HA'' HB''
       [HB1 [HA'M [HMB' HA'B']]] HC1 HC2 [HB2 [HA''M [HMB'' HA''B'']]] HC3 HC4.
destruct (out_dec M A' A'') as [HOut|HNOut].
- assert (HE : A' = A'')
    by (apply (l6_11_uniqueness M A B A''); [|assumption|apply out_trivial|];
        auto).
  subst A''; left; split; [reflexivity|].
  apply (l6_11_uniqueness M A B B''); [|assumption|apply out_trivial|]; auto.
  apply (l6_2 B' B'' A' M); Between.
- assert (HBet : betweenNonStrict A' M A'').
    {
    apply not_out_bet; [|assumption].
    unfold IncidentL in *; apply col3 with (P1 l) (P2 l); Col.
    apply (Cond l).
    }
  right; split.
  + apply (l6_11_uniqueness M A B B''); [|assumption|apply out_trivial|]; auto.
    apply (l6_2 A' B'' A'' M); Between.
  + apply (l6_11_uniqueness M A B A''); [|assumption|apply out_trivial|]; auto.
    apply (l6_2 B' A'' A' M); Between.
Qed.

(** As a remark we also prove another version of this axiom as formalized in
    Isabelle by Phil Scott. *)

Definition same_side_scott := fun E A B => E <> A /\ E <> B /\ Col_H E A B /\
  ~ Between_H A E B.

Remark axiom_hcong_scott:
 forall P Q A C, A <> C -> P <> Q ->
  exists B, same_side_scott A B C  /\ congruent P Q A B.
Proof.
intros P Q A C HAC HPQ; unfold same_side_scott.
destruct (l6_11_existence A P Q C) as [X [HOut HCong]]; [auto..|].
exists X; split; [|Cong].
split; [assert_diffs; auto|split; [auto|split]].
- apply cols_coincide_2, out_col, HOut.
- intros [HB _]; apply (not_bet_and_out X A C); split; assumption.
Qed.

(** We define when two segments do not intersect. *)

Definition disjoint := fun A B C D => ~ exists P, Between_H A P B /\
  Between_H C P D.

(** Note that two disjoint segments may share one of their extremities. *)

(** The midpoint of the segment X Y is strictly inside X Y and X Z when Y is
    between X and Z. *)

Lemma bet__between_H2 : forall X Y Z,
  betweenNonStrict X Y Z -> X <> Y ->
  exists M, Between_H X M Y /\ Between_H X M Z.
Proof.
intros X Y Z HBet HXY.
destruct (midpoint_existence X Y) as [M [HB HC]].
assert (HXM : X <> M) by (intro; treat_equalities; auto).
assert (HMY : M <> Y) by (intro; treat_equalities; auto).
exists M; split; [repeat split; auto|].
repeat split; [eBetween|auto|intro; treat_equalities; auto|
               intro; treat_equalities; auto].
Qed.

Lemma col_disjoint_bet : forall A B C, Col_H A B C -> disjoint A B B C ->
  betweenNonStrict A B C.
Proof.
intros A B C HCol HDisj; apply cols_coincide_1 in HCol.
destruct (eq_dec_points A B) as [|HAB]; [subst; apply between_trivial2|].
destruct (eq_dec_points B C) as [|HBC]; [subst; apply between_trivial|].
destruct HCol as [HBet|[HBet|HBet]]; [assumption|exfalso; apply HDisj..].
- destruct (bet__between_H2 B C A) as [M [HM1 HM2]]; [Between|auto|].
  exists M; split; [apply axiom_between_comm|]; assumption.
- destruct (bet__between_H2 B A C) as [M [HM1 HM2]]; [Between|auto|].
  exists M; split; [apply axiom_between_comm|]; assumption.
Qed.


Lemma axiom_hcong_3 : forall A B C A' B' C',
   Col_H A B C -> Col_H A' B' C' ->
  disjoint A B B C -> disjoint A' B' B' C' ->
  congruent A B A' B' -> congruent B C B' C' -> congruent A C A' C'.
Proof.
intros A B C A' B' C' HCol HCol' HD HD' HC1 HC2.
apply l2_11 with B B'; [apply col_disjoint_bet..|assumption|assumption];
assumption.
Qed.

Lemma exists_not_incident : forall A B : Tpoint, forall  HH : A <> B , exists C,
  ~ IncidentL C (Lin A B HH).
Proof.
intros A B HAB; destruct (not_col_exists A B HAB) as [C HNCol].
exists C; unfold IncidentL; simpl; intro HCol; apply HNCol; Col.
Qed.

Definition same_side := fun A B l => exists P, cut l A P /\ cut l B P.

(** Same side predicate corresponds to OS of Tarski. *)

Lemma same_side_one_side : forall A B l, same_side A B l ->
  sameSide (P1 l) (P2 l) A B.
Proof.
intros A B l [P [HAP HBP]].
apply cut_two_sides in HAP; apply cut_two_sides in HBP.
apply l9_8_1 with P; assumption.
Qed.



Lemma one_side_same_side : forall A B l, sameSide (P1 l) (P2 l) A B ->
  same_side A B l.
Proof.
intros A B l [P [HA HB]]; exists P; split; apply cut_two_sides; assumption.
Qed.

Definition same_side' := fun A B X Y =>
  X <> Y /\ forall l, IncidentL X l -> IncidentL Y l -> same_side A B l.

Lemma OS_distinct : forall P Q A B,
  sameSide P Q A B -> P<>Q.
Proof.
intros P Q A B H.
apply one_side_not_col123 in H.
assert_diffs;assumption.
Qed.


Lemma OS_same_side' :
 forall P Q A B, sameSide P Q A B -> same_side' A B P Q.
Proof.
intros P Q A B HOS; split; [apply OS_distinct with A B, HOS|].
intros l HP HQ; apply one_side_same_side.
destruct l as [X Y HXY]; unfold IncidentL in *; simpl in *.
apply col2_os__os with P Q; try assumption; ColR.
Qed.

Lemma same_side_OS :
 forall P Q A B, same_side' P Q A B -> sameSide A B P Q.
Proof.
intros P Q A B [HAB Hl].
destruct (axiom_line_existence A B HAB) as [l [HA HB]].
assert (HOS := same_side_one_side P Q l (Hl l HA HB)).
destruct l as [X Y HXY]; unfold IncidentL in *; simpl in *.
apply col2_os__os with X Y; Col.
Qed.

(** This is equivalent to the out predicate of Tarski. *)

Lemma outH_out : forall P A B, outH P A B -> onRay P A B.
Proof.
intros P A B [[HB [HPA [HAB HPB]]]|[[HB [HPB [HBA HPA]]]|[HPA HAB]]].
- split; [auto|split; [auto|left; assumption]].
- split; [auto|split; [auto|right; assumption]].
- subst B; apply out_trivial; auto.
Qed.

(** The 2D version of the fourth congruence axiom **)

Lemma incident_col : forall M l, IncidentL M l -> collinear M (P1 l)(P2 l).
Proof. intros M l HM; exact HM. Qed.

Lemma col_incident : forall M l, collinear M (P1 l)(P2 l) -> IncidentL M l.
Proof. intros M l HM; exact HM. Qed.

Lemma Bet_Between_H : forall A B C,
 betweenNonStrict A B C -> A<>B -> B<>C -> Between_H A B C.
Proof.
intros A B C HB HAB HBC; repeat split; auto; intro; treat_equalities; auto.
Qed.

Lemma axiom_cong_5' : forall A B C A' B' C', ~ Col_H A B C ->
  ~ Col_H A' B' C' ->
           congruent A B A' B' -> congruent A C A' C' ->
           congruentAngles B A C B' A' C' -> congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' HNCol HNCol' HC1 HC2 HCA.
assert (HT := l11_49 B A C B' A' C').
apply ncols_coincide in HNCol; assert_diffs; intuition.
Qed.


Lemma axiom_hcong_4_existence :  forall A B C O X P,
   ~ Col_H P O X -> ~ Col_H A B C ->
  exists Y, congruentAngles A B C X O Y  (* /\ ~collinear O X Y *) /\
  same_side' P Y O X.
Proof.
intros A B C O X P HNCol1 HNCol2.
rewrite <- cols_coincide in HNCol1, HNCol2.
destruct (angle_construction_1 A B C X O P) as [Y [HCA HOS]]; [Col..|].
exists Y; split; [assumption|apply OS_same_side'; Side].
Qed.

Lemma same_side_trans :
 forall A B C l,
  same_side A B l -> same_side B C l -> same_side A C l.
Proof.
intros A B C l HAB HBC; apply one_side_same_side.
apply one_side_transitivity with B; apply same_side_one_side; assumption.
Qed.

Lemma same_side_sym :
 forall A B l,
  same_side A B l -> same_side B A l.
Proof.
intros A B l HAB; apply one_side_same_side, one_side_symmetry.
apply same_side_one_side, HAB.
Qed.


Lemma axiom_hcong_4_uniqueness :
  forall A B C O P X Y Y', ~ Col_H P O X  -> ~ Col_H A B C ->
  congruentAngles A B C X O Y -> congruentAngles A B C X O Y' -> 
  same_side' P Y O X -> same_side' P Y' O X -> outH O Y Y'.
Proof.
intros A B C O P X Y Y' HNCol1 HNCol2 HCA1 HCA2 HS1 HS2.
rewrite <- cols_coincide in HNCol1, HNCol2.
apply out_outH, (conga_os__out X).
- apply conga_trans with A B C; [apply conga_sym|]; assumption.
- apply same_side_OS in HS1; apply same_side_OS in HS2.
  apply invert_one_side, one_side_transitivity with P; Side.
Qed.

Lemma axiom_conga_comm : forall A B C,
 ~ Col_H A B C -> congruentAngles A B C C B A.
Proof.
intros A B C H.
rewrite <- cols_coincide in H.
assert_diffs.
apply conga_pseudo_refl;auto.
Qed.

Lemma axiom_congaH_outH_congaH :
 forall A B C D E F A' C' D' F' : Tpoint,
  congruentAngles A B C D E F ->
  Between_H B A A' \/ Between_H B A' A \/ B <> A /\ A = A' ->
  Between_H B C C' \/ Between_H B C' C \/ B <> C /\ C = C' ->
  Between_H E D D' \/ Between_H E D' D \/ E <> D /\ D = D' ->
  Between_H E F F' \/ Between_H E F' F \/ E <> F /\ F = F' ->
  congruentAngles A' B C' D' E F'.
Proof.
intros A B C D E F A' C' D' F' HCA HA HC HD HF.
apply l11_10 with A C D F; trivial; apply l6_6; apply outH_out; auto.
Qed.

Lemma axiom_conga_permlr:
forall A B C D E F : Tpoint, congruentAngles A B C D E F ->
  congruentAngles C B A F E D.
Proof.
apply Ch11_angles.conga_comm.
Qed.

(*
Lemma axiom_inter_dec : forall l m,
  (exists P, IncidentL P l /\ IncidentL P m) \/ ~ (exists P, IncidentL P l /\
  IncidentL P m).
Proof.
intros l m;
elim (inter_dec (P1 l) (P2 l) (P1 m) (P2 m));
intro; [left|right]; auto.
Qed.
*)

Lemma axiom_conga_refl : forall A B C, ~ Col_H A B C ->
  congruentAngles A B C A B C.
Proof.
intros A B C H.
apply Ch11_angles.conga_refl; intro; subst; apply H; apply cols_coincide; Col.
Qed.

End T.

Section Tarski_neutral_to_Hilbert_neutral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Instance Hilbert_neutral_follows_from_Tarski_neutral :
  Hilbert_neutral_dimensionless.
Proof.
exact (Build_Hilbert_neutral_dimensionless
         Tpoint Line Plane EqL EqL_Equiv EqP EqP_Equiv IncidentL IncidentP
         axiom_Incid_morphism axiom_Incid_dec axiom_Incidp_morphism
         axiom_Incidp_dec eq_dec_points axiom_line_existence
         axiom_line_uniqueness axiom_two_points_on_line PA PB PC lower_dim'
         axiom_plane_existence axiom_one_point_on_plane axiom_plane_uniqueness
         axiom_line_on_plane Between_H axiom_between_diff axiom_between_col
         axiom_between_comm axiom_between_out axiom_between_only_one
         axiom_pasch congruent cong_right_commutativity axiom_hcong_1_existence
         cong_inner_transitivity axiom_hcong_3 congruentAngles axiom_conga_refl
         axiom_conga_comm axiom_conga_permlr axiom_congaH_outH_congaH
         axiom_hcong_4_existence axiom_hcong_4_uniqueness axiom_cong_5').
Defined.

End Tarski_neutral_to_Hilbert_neutral.

Section Tarski_neutral_2D_to_Hilbert_neutral_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Instance Hilbert_2D_follows_from_Tarski_2D :
  Hilbert_neutral_2D Hilbert_neutral_follows_from_Tarski_neutral.
Proof.
split; intros A B C l HNCol HNCl Hcut.
apply axiom_pasch with (Plan A B C HNCol); trivial;
unfold IncidentLP, IncidentP; intros; apply all_coplanar.
Defined.

End Tarski_neutral_2D_to_Hilbert_neutral_2D.

Section Tarski_neutral_3D_to_Hilbert_neutral_3D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T3D  : Tarski_3D TnEQD TL2D}.

Lemma lower_dim_3' : {A : Tpoint & {B : Tpoint & {C : Tpoint & {D |
  ~ exists p, IncidentP A p /\ IncidentP B p /\ IncidentP C p /\
  IncidentP D p}}}}.
Proof.
exists S1, S2, S3, S4.
intros [p]; spliter.
apply tarski_axioms.lower_dim_3, plane_cop with p; assumption.
Qed.

Instance Hilbert_3D_follows_from_Tarski_3D :
  Hilbert_neutral_3D Hilbert_neutral_follows_from_Tarski_neutral.
Proof.
destruct lower_dim_3' as [A [B [C [D HN]]]].
exists A B C D; [|assumption]; clear A B C D HN.
intros A [P1 P2 P3 HP] [Q1 Q2 Q3 HQ] HAp HAq.
unfold IncidP in *; simpl in *; unfold IncidentP in *; simpl in *.
assert (HPI : plane_intersection_axiom)
  by (cut upper_dim_3_axiom;
      [apply upper_dim_3_equivalent_axioms; simpl; tauto|
       unfold upper_dim_3_axiom; apply upper_dim_3]).
apply HPI; assumption.
Defined.

End Tarski_neutral_3D_to_Hilbert_neutral_3D.

Section Tarski_Euclidean_to_Hilbert_Euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** * Group Parallels *)

Definition Para := fun l m =>
  (~ exists X, IncidentL X l /\ IncidentL X m) /\ exists p, IncidentLP l p /\
  IncidentLP m p.

Lemma Para_Par : forall A B C D (HAB : A<>B) (HCD: C<>D),
 Para (Lin A B HAB) (Lin C D HCD) -> parallel A B C D.
Proof.
unfold Para, IncidentL, parallel, parallelNonReflexive; simpl.
intros A B C D HAB HCD [HNI [p [Hl Hm]]].
left; repeat split; auto.
apply plane_cop with p; [apply Hl|apply Hl|apply Hm..];
unfold IncidentL; simpl; Col.
Qed.

Lemma axiom_euclid_uniqueness :
  forall l P m1 m2,
  ~ IncidentL P l ->
   Para l m1 -> IncidentL P m1 ->
   Para l m2 -> IncidentL P m2 ->
   EqL m1 m2.
Proof.
intros [A B HAB] P [C D HCD] [C' D' HCD'] HP HPar1 HP1 HPar2 HP2.
unfold IncidentL in *; simpl in *.
apply Para_Par in HPar1; apply Para_Par in HPar2.
destruct (tarski_s_euclid_implies_playfair euclid A B C D C' D' P)
  as [HC1 HC2]; [assumption..|].
apply axiom_line_uniqueness with C' D'; unfold IncidentL; simpl; Col.
Qed.

Instance Hilbert_euclidean_follows_from_Tarski_euclidean :
  Hilbert_euclidean Hilbert_neutral_follows_from_Tarski_neutral.
Proof. split; apply axiom_euclid_uniqueness. Defined.

Instance Hilbert_euclidean_ID_follows_from_Tarski_euclidean :
  Hilbert_euclidean_ID Hilbert_euclidean_follows_from_Tarski_euclidean.
Proof.
split; intros [L1 L2 HL] [M1 M2 HM].
assert (HID : decidability_of_intersection).
  {
  apply strong_parallel_postulate_implies_inter_dec.
  cut tarski_s_parallel_postulate; [|exact euclid].
  apply equivalent_postulates_without_decidability_of_intersection_of_lines_bis;
  simpl; tauto.
  }
simpl; unfold IncidentL; simpl; apply HID.
Defined.

End Tarski_Euclidean_to_Hilbert_Euclidean.