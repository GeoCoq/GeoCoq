Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_2.
Require Import GeoCoq.Main.Meta_theory.Dimension_axioms.upper_dim_3.
Require Import GeoCoq.Main.Meta_theory.Continuity.grad.

Section Extension.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma line_extension_symmetry : forall {Tm : Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q,
  line_extension f P Q -> line_extension f Q P.
Proof.
intros Tm f P Q [HPQ [fInj [fBet fCong]]].
repeat split; auto; intro; intros; [apply fInj|apply fBet|apply fCong]; Col.
Qed.

Lemma line_extension_stability : forall {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q R,
  collinear P Q R -> P <> R -> line_extension f P Q -> line_extension f P R.
Proof.
intros Tm f P Q R HCol HPR [HPQ [fInj [fBet fCong]]].
repeat split; auto; intro; intros;
[apply fInj|apply fBet|apply fCong]; trivial;
apply col_transitivity_1 with R; Col.
Qed.

Lemma line_extension_reverse_bet : forall {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q, line_extension f P Q ->
  forall A B C, collinear P Q A -> collinear P Q B -> collinear P Q C ->
  betweenNonStrict (f A) (f B) (f C) -> betweenNonStrict A B C.
Proof.
intros Tm f P Q [HPQ [fInj [fBet fCong]]] A B C HA HB HC HBet.
destruct (col3 P Q A B C) as [|[HBet'|HBet']]; trivial;
[assert (HE : B = C)|assert (HE : A = B)]; try (subst B; Between);
apply fInj; trivial;
[apply between_equality with (f A)|apply between_equality with (f C)];
Between.
Qed.

Lemma pres_bet_line__col : forall {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q, P <> Q -> pres_bet_line f P Q ->
  forall A B C, collinear P Q A -> collinear P Q B -> collinear P Q C ->
  collinear (f A) (f B) (f C).
Proof.
intros Tm f P Q HPQ fBet A B C HA HB HC.
destruct (col3 P Q A B C) as [HBet|[HBet|HBet]]; trivial;
apply fBet in HBet; Col.
Qed.

Lemma col2_diff_inj_line__diff : forall {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q, inj_line f P Q ->
  forall A B, collinear P Q A -> collinear P Q B -> A <> B -> f A <> f B.
Proof.
intros Tm f P Q fInj A B HA HB HAB HfAB.
apply HAB, fInj; assumption.
Qed.

Lemma extension__line_extension : forall {Tm: Tarski_neutral}
  (f : @Tpoint Tn -> @Tpoint Tm) P Q,
  P <> Q -> extension f -> line_extension f P Q.
Proof.
intros Tm f P Q HPQ [fInj [fBet fCong]].
repeat split; [assumption|intros A B _ _; apply fInj
              |intros A B C _ _ _; apply fBet
              |intros A B C D _ _ _ _; apply fCong].
Qed.

Lemma extension_reverse_bet : forall {Tm: Tarski_neutral}
  {Tm2 : Tarski_neutral_dec Tm}
  {Tm3 : Tarski_lower_2D Tm}
  (f : @Tpoint Tn -> @Tpoint Tm),
  extension f ->
  forall A B C, betweenNonStrict (f A) (f B) (f C) -> betweenNonStrict A B C.
Proof.
intros Tm Tm2 Tm3 f [fInj [fBet fCong]] A B C HBet.
destruct (eq_dec_points (f A) (f B)) as [HEq|HfAB];
[apply fInj in HEq; subst; Between|].
destruct (segment_construction A B B C) as [D [HD1 HD2]].
assert (HCD : C = D); [|subst; assumption].
apply fInj, between_cong_3 with (f A) (f B); Cong.
Qed.

Lemma extension_reverse_col : forall {Tm: Tarski_neutral}
  {Tm2 : Tarski_neutral_dec Tm}
  {Tm3 : Tarski_lower_2D Tm}
  (f : @Tpoint Tn -> @Tpoint Tm),
  extension f ->
  forall A B C, collinear (f A) (f B) (f C) -> collinear A B C.
Proof.
intros Tm Tm2 Tm3 f fext A B C HCol.
assert (fBetInv := extension_reverse_bet f fext).
destruct HCol as [|[|]]; [left|right; left|right; right]; auto.
Qed.

End Extension.

(** The following section is inspired by Theorem 32 of Hilbert's Foundations
    of Geometry (10th edition). It deduces completeness of a 2 or 3-dimensional
    space from completeness of lines. The original proof is due to Paul
    Bernays. *)

Section Completeness.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma line_completeness_aux : line_completeness ->
  forall (Tm: Tarski_neutral)
  (Tm2 : Tarski_neutral_dec Tm)
  (Tm3 : Tarski_lower_2D Tm)
  (f : @Tpoint Tn -> @Tpoint Tm),
  @archimedes_axiom Tm ->
  extension f ->
  forall A P Q R, ~ collinear P Q R -> Coplanar (f P) (f Q) (f R) A ->
    exists B, Coplanar P Q R B /\ f B = A.
Proof.
intros lc Tm Tm2 Tm3 f archi fext A P Q R HNCol HCop.
assert (Haux : forall X Y, X <> Y -> line_extension f X Y)
  by (intros; apply extension__line_extension; assumption).
assert (Hdup := fext); destruct Hdup as [fInj [fBet fCong]].
destruct (@midpoint_existence Tn TnEQD TL2D P Q) as [S HS].
assert (HPQ : P <> Q) by (intro; subst; apply HNCol; Col).
assert (HPS : P <> S) by (intro; treat_equalities; auto).
assert (HQS : Q <> S) by (intro; treat_equalities; auto).
assert (HRS : R <> S)
  by (intro; subst; apply HNCol; apply midpoint_col in HS; Col).
destruct (col_dec (f R) (f S) A) as [HCol1|HNCol1].
  {
  destruct (lc Tm Tm2 Tm3 R S f archi (Haux R S HRS) A HCol1) as [B [HB1 HB2]].
  exists B; split; [exists S; left; split|]; Col.
  }
destruct (col_dec (f P) (f Q) A) as [HCol2|HNCol2].
  {
  destruct (lc Tm Tm2 Tm3 P Q f archi (Haux P Q HPQ) A HCol2) as [B [HB1 HB2]].
  exists B; split; Cop.
  }
destruct (hilbert_s_version_of_pasch (f P) (f Q) (f R) A (f S))
  as [X [HX1 HX2]]; [assumption|Col|Col|repeat split; Between|].
assert (HY : exists Y, Coplanar P Q R Y /\ f Y = X).
  {
  destruct HX2 as [[HBet1 HBet2]|[HBet1 HBet2]].
  - assert (HPR : P <> R) by (intro; subst; apply HNCol; Col).
    destruct (lc Tm Tm2 Tm3 P R f archi (Haux P R HPR) X) as [Y [HY1 HY2]]; Col.
    exists Y; split; Cop.
  - assert (HQR : Q <> R) by (intro; subst; apply HNCol; Col).
    destruct (lc Tm Tm2 Tm3 Q R f archi (Haux Q R HQR) X) as [Y [HY1 HY2]]; Col.
    exists Y; split; Cop.
  }
destruct HY as [Y [HY1 HY2]]; subst X.
assert (HSY : S <> Y).
  {
  intro; treat_equalities.
  apply HNCol, (extension_reverse_col f); [assumption|].
  assert (HBet : betweenNonStrict (f P) (f S) (f Q)) by (apply fBet; Between).
  destruct HX2 as [[HBet1 [HfPS HfRS]]|[HBet1 [HfQS HfRS]]];
  [|apply col_permutation_4]; apply (col_transitivity_2 (f S)); Col.
  }
destruct (lc Tm Tm2 Tm3 S Y f archi (Haux S Y HSY) A) as [B [HB1 HB2]]; Col.
exists B; split; [apply col_cop2__cop with S Y|]; Cop.
Qed.

(* Unused in GeoCoq. *)
Lemma line_completeness__completeness_for_planes :
  line_completeness -> completeness_for_planes.
Proof.
intros lc Tm Tm2 Tm3 M f archi fext A.
destruct (line_completeness_aux lc Tm Tm2 Tm3 f archi fext A PA PB PC)
  as [B [_ HB]]; [exact lower_dim|apply all_coplanar|].
exists B; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma line_completeness__completeness_for_3d_spaces :
  (exists P Q R S, ~ Coplanar P Q R S) ->
  line_completeness -> completeness_for_3d_spaces.
Proof.
intros [P [Q [R [S HNCop]]]] lc Tm Tm2 Tm3 M f archi fext A.
assert (HNCol : ~ collinear P Q R) by (apply ncop__ncol with S, HNCop).
assert (Haux : forall X, (exists B, Coplanar P Q X B /\ f B = A) ->
                 exists B, f B = A)
  by (intros X [B [_ HB]]; exists B; assumption).
destruct (col_dec (f P) (f Q) A).
  {
  apply (Haux R), line_completeness_aux; Cop.
  }
assert (pi : plane_intersection_axiom).
  {
  cut upper_dim_3_axiom; [apply upper_dim_3_equivalent_axioms; simpl; tauto|].
  unfold upper_dim_3_axiom; exact upper_dim_3.
  }
destruct (pi (f P) (f Q) A (f P) (f R) (f S) (f P)) as [X [HX1 [HX2 HX3]]];
Cop.
destruct (line_completeness_aux lc Tm Tm2 Tm3 f archi fext X P R S)
  as [Y [HY1 HY2]]; [apply ncop__ncol with Q; Cop|Cop|subst].
apply (Haux Y), line_completeness_aux; Cop.
intro HCol; apply HNCop, coplanar_perm_16, col_cop__cop with Y; Col; Cop.
intro; subst; apply HX3; reflexivity.
Qed.

End Completeness.

(** In the following section, we prove that our formalizations of Hilbert's
    axiom of completeness are always true in spaces with dimension
    respectively greater than 2 and 3. The next one states the contrapositive
    lemmas. *)

Section Dimension.

Context {Tn   : Tarski_neutral}.

Lemma extension_to_plane__plane : forall {Tm: Tarski_neutral}
  {Tm2 : Tarski_neutral_dec Tm}
  {Tm3 : Tarski_lower_2D Tm}
  {M : Tarski_2D Tm2 Tm3}
  (f : @Tpoint Tn -> @Tpoint Tm),
  extension f ->
  @upper_dim_axiom Tn.
Proof.
intros Tm Tm2 Tm3 M f fext A B C P Q HPQ HCong1 HCong2 HCong3.
apply (extension_reverse_col f); [assumption|].
destruct fext as [fInj [_ fCong]].
apply upper_dim with (f P) (f Q); auto.
Qed.

Lemma nupper_dim__completeness_for_planes :
  ~ upper_dim_axiom -> completeness_for_planes.
Proof.
intros lowerdim Tm Tm2 Tm3 M f archi fext A.
exfalso; apply lowerdim, extension_to_plane__plane with f; assumption.
Qed.

Lemma extension_to_3d__upper_dim_3 : forall {Tm: Tarski_neutral}
  {Tm2 : Tarski_neutral_dec Tm}
  {Tm3 : Tarski_lower_2D Tm}
  {M : Tarski_3D Tm2 Tm3}
  (f : @Tpoint Tn -> @Tpoint Tm),
  extension f ->
  @upper_dim_3_axiom Tn.
Proof.
intros Tm Tm2 Tm3 M f fext A B C P Q R HPQ HQR HPR HCong1 HCong2 HCong3 HCong4
       HCong5 HCong6.
apply (extension_reverse_col f); [assumption|].
destruct fext as [fInj [_ fCong]].
apply upper_dim_3 with (f P) (f Q) (f R); auto.
Qed.

Lemma nupper_dim_3__completeness_for_3d_spaces :
  ~ upper_dim_3_axiom -> completeness_for_3d_spaces.
Proof.
intros lowerdim Tm Tm2 Tm3 M f archi fext A.
exfalso; apply lowerdim, extension_to_3d__upper_dim_3 with f; assumption.
Qed.

End Dimension.

Section Dimension'.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(* Unused in GeoCoq. *)
Lemma ncompleteness_for_planes__upper_dim :
  ~ completeness_for_planes -> upper_dim_axiom.
Proof.
intro nc; apply upper_dim_stab; intro nupper.
apply nc, (nupper_dim__completeness_for_planes nupper).
Qed.

(* Unused in GeoCoq. *)
Lemma ncompleteness_for_3d_spaces__upper_dim_3 :
  ~ completeness_for_3d_spaces -> upper_dim_3_axiom.
Proof.
intro nc; apply upper_dim_3_stab; intro nupper.
apply nc, (nupper_dim_3__completeness_for_3d_spaces nupper).
Qed.

End Dimension'.

(** In the following section, we prove that Hilbert's axiom of line
    completeness is always true in non-archimedean spaces. *)

Section Archimedes.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma archimedes_aux : forall P Q,
  (forall R S, betweenNonStrict P Q R -> betweenNonStrict P Q S -> Q <> R ->
               Reach Q R Q S) ->
  archimedes_axiom.
Proof.
intros P Q Haux A B C D HAB.
destruct (segment_construction P Q A B) as [R [HBet1 HCong1]].
destruct (segment_construction P Q C D) as [S [HBet2 HCong2]].
destruct (Haux R S) as [R' [HGrad HLe]]; [assumption|assumption|
                                          intro; treat_equalities; auto|].
assert (HBet : betweenNonStrict Q R R') by (apply grad__bet, HGrad).
assert (HB' : lessEqual A B Q R') by (apply le_transitivity with Q R; Le).
apply l5_5_1 in HB'; destruct HB' as [B' [HBet3 HCong3]].
exists B'; split.
- apply (grad2__grad456 Q R R'), bet_cong2_grad__grad2; [assumption..|].
  apply l4_3_1 with Q A; Cong.
- apply (l5_6 Q S Q R'); Cong.
Qed.

Lemma not_archimedes__line_completeness :
  ~ archimedes_axiom -> line_completeness.
Proof.
intros narchi Tm Tm2 Tm3 P Q f archi Hf.
assert (Hdup := Hf); destruct Hdup as [HPQ [fInj [fBet fCong]]].
assert (Haux := col2_diff_inj_line__diff f P Q fInj).
exfalso; apply narchi, (archimedes_aux P Q).
intros R S HR HS HQR.
remember (f Q) as Q'; remember (f R) as R'; remember (f S) as S'.
destruct (archi Q' R' Q' S') as [R0' [HGrad HLe]];
[subst; intro; apply HQR, fInj; Col|].
assert (HBet : betweenNonStrict Q' S' R0').
  {
  destruct (eq_dec_points Q S); [subst; Between|].
  apply l6_13_1; [|assumption].
  apply l6_7 with R'; subst.
  - apply l6_2 with (f P); Col; apply fBet; Between; Col.
  - apply bet_out; Col; apply grad__bet, HGrad.
  }
clear HLe.
revert S S' HeqS' HS HBet.
induction HGrad as [|A0 B0 C' C0' HGrad IHHGrad HBet1 HCong1];
intros S S' HeqS' HS HBet; subst.
  {
  exists R; split; [apply grad_init|].
  apply bet__le1213, (line_extension_reverse_bet f P Q); Col.
  }
destruct (eq_dec_points Q S) as [|HQS];
[subst; exists R; split; [apply grad_init|apply le_trivial]|].
assert (Hd : betweenNonStrict (f Q) (f S) C' \/
             betweenNonStrict (f Q) C' (f S)).
  {
  destruct (eq_dec_points C' (f Q)); [subst; Between|].
  apply l6_7 with C0'; [apply bet_out; Col|apply l6_6, bet_out; Col].
  }
destruct Hd as [Hd|Hd]; [apply IHHGrad with (f S); trivial|].
assert (HS0 : exists S0, betweenNonStrict Q S0 S /\ congruent S S0 Q R).
  {
  apply segment_reverse, (line_extension_reverse_bet f P Q); Col.
  apply between_exchange4 with C'; Between.
  }
destruct HS0 as [S0 [HBet2 HCong2]].
assert (HSS0 : S <> S0) by (intro; treat_equalities; auto).
assert (HC0 : Reach Q R Q S0).
  {
  assert (HBet3 : betweenNonStrict P Q S0)
    by (apply between_inner_transitivity with S; assumption).
  apply IHHGrad with (f S0); trivial.
  apply between_inner_transitivity with (f S); Col.
  destruct (eq_dec_points C' (f S)); [subst; Between|].
  apply between_symmetry, l6_13_1;
  [apply bet2__out with (f Q); try apply between_symmetry; Col|].
  apply (l5_6 (f S) C' C' C0').
  - apply le_left_comm, bet__le1213, (between_exchange3 (f Q)); assumption.
  - Cong.
  - apply cong_symmetry, cong_transitivity with (f Q) (f R); Col.
  }
clear IHHGrad.
destruct HC0 as [C0 [HGrad0 HLe0]].
destruct (segment_construction Q C0 Q R) as [C [HBet4 HCong4]].
exists C; split; [apply grad_stab with C0; Cong|].
apply bet__le1213.
destruct (eq_dec_points Q S0) as [|HQS0].
  {
  subst S0; assert (HRS : R = S) by (apply (between_cong_3 P Q); Cong).
  treat_equalities; apply between_exchange4 with C0; Between.
  }
assert (HBet5 : betweenNonStrict Q S0 C0).
  {
  apply l6_13_1; [|assumption].
  apply l6_7 with S; [Out|].
  apply l6_7 with R; [apply l6_2 with P; Between|apply bet_out; Between].
  }
apply outer_transitivity_between2 with S0; [assumption| |auto].
assert (HBet6 : betweenNonStrict Q S0 C)
  by (apply between_exchange4 with C0; assumption).
apply l6_13_1; [apply l6_2 with Q; Between; intro; treat_equalities; auto|].
apply le_right_comm; exists C0; split.
- apply between_inner_transitivity with Q; Between.
- apply cong_transitivity with Q R; Cong.
Qed.

End Archimedes.