Require Export GeoCoq.Main.Tarski_dev.Ch08_orthogonality.

(** Results about orthogonality that are not in chapter 8 of SST. *)

Section T8.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma per_dec : forall A B C,
  rightAngle A B C \/ ~ rightAngle A B C.
Proof.
intros A B C; destruct (symmetric_point_construction C B) as [C' HM1].
destruct (cong_dec A C A C') as [HC1|HNC];
[left; exists C'; split; assumption|].
right; intros [C'' [HM2 HC2]]; apply HNC.
assert (C' = C'') by (apply (symmetric_point_uniqueness C B); assumption).
subst C''; assumption.
Qed.

Lemma Per_cases : forall A B C,
  rightAngle A B C \/ rightAngle C B A -> rightAngle A B C.
Proof. intros A B C [HP|HP]; [exact HP|apply l8_2, HP]. Qed.

Lemma Per_perm : forall A B C,
  rightAngle A B C -> rightAngle A B C /\ rightAngle C B A.
Proof. intros A B C HP; split; [exact HP|apply l8_2, HP]. Qed.

Lemma per_distinct : forall A B C,
  rightAngle A B C -> A <> B -> A <> C.
Proof. intros A B C HP HAB HAC; subst C; apply HAB, l8_8, HP. Qed.

Lemma per_distinct_1 : forall A B C,
  rightAngle A B C -> B <> C -> A <> C.
Proof.
intros A B C HP HBC HAC; subst C; apply HBC; symmetry; apply l8_8, HP.
Qed.

Lemma perp_in_dec : forall X A B C D,
  perpendicularAt X A B C D \/ ~ perpendicularAt X A B C D.
Proof.
intros X A B C D.
destruct (eq_dec_points A B) as [|HAB]; [right; intros [HAB _]; auto|].
destruct (eq_dec_points C D) as [|HCD]; [right; intros [_ [HCD _]]; auto|].
destruct (col_dec X A B) as [HC1|HNC1];
[|right; intros [_ [_ [HC1 _]]]; auto].
destruct (col_dec X C D) as [HC2|HNC2];
[|right; intros [_ [_ [_ [HC2 _]]]]; auto].
assert (HU : exists U, collinear U A B /\ U <> X)
  by (destruct (distinct A B X HAB); [exists A|exists B]; split; Col).
assert (HV : exists V, collinear V C D /\ V <> X)
  by (destruct (distinct C D X HCD); [exists C|exists D]; split; Col).
destruct HU as [U [HU1 HU2]]; destruct HV as [V [HV1 HV2]].
destruct (per_dec U X V) as [HP|HNP].
- left; repeat split; [assumption..|intros U' V' HU' HV'].
  apply (col_col_per_per U X V); [assumption|assumption|ColR|ColR|assumption].
- right; intros [_ [_ [_ [_ HP]]]]; apply HNP, HP; assumption.
Qed.

Lemma perp_in_distinct : forall X A B C D,
  perpendicularAt X A B C D -> A <> B /\ C <> D.
Proof. intros X A B C D [HAB [HCD _]]; split; assumption. Qed.

Lemma Perp_cases : forall A B C D,
  perpendicular A B C D \/ perpendicular B A C D \/
  perpendicular A B D C \/ perpendicular B A D C \/
  perpendicular C D A B \/ perpendicular C D B A \/
  perpendicular D C A B \/ perpendicular D C B A ->
  perpendicular A B C D.
Proof.
intros A B C D [HP|[HP|[HP|[HP|[HP|[HP|[HP|HP]]]]]]];
[exact HP|apply perp_left_comm, HP|apply perp_right_comm, HP
|apply perp_comm, HP|apply perp_sym, HP|apply perp_sym, perp_right_comm, HP
|apply perp_sym, perp_left_comm, HP|apply perp_sym, perp_comm, HP].
Qed.

Lemma Perp_perm : forall A B C D,
  perpendicular A B C D ->
  perpendicular A B C D /\ perpendicular B A C D /\
  perpendicular A B D C /\ perpendicular B A D C /\
  perpendicular C D A B /\ perpendicular C D B A /\
  perpendicular D C A B /\ perpendicular D C B A.
Proof.
intros A B C D HP; repeat split;
[exact HP|apply perp_left_comm, HP|apply perp_right_comm, HP
|apply perp_comm, HP|apply perp_sym, HP|apply perp_right_comm, perp_sym, HP
|apply perp_left_comm, perp_sym, HP|apply perp_comm, perp_sym, HP].
Qed.

Lemma Perp_in_cases : forall X A B C D,
  perpendicularAt X A B C D \/ perpendicularAt X B A C D \/
  perpendicularAt X A B D C \/ perpendicularAt X B A D C \/
  perpendicularAt X C D A B \/ perpendicularAt X C D B A \/
  perpendicularAt X D C A B \/ perpendicularAt X D C B A ->
  perpendicularAt X A B C D.
Proof.
intros X A B C D [HP|[HP|[HP|[HP|[HP|[HP|[HP|HP]]]]]]];
[exact HP|apply perp_in_left_comm, HP|apply perp_in_right_comm, HP
|apply perp_in_comm, HP|apply l8_12, HP|apply l8_12, perp_in_right_comm, HP
|apply l8_12, perp_in_left_comm, HP|apply l8_12, perp_in_comm, HP].
Qed.

Lemma Perp_in_perm : forall X A B C D,
  perpendicularAt X A B C D ->
  perpendicularAt X A B C D /\ perpendicularAt X B A C D /\
  perpendicularAt X A B D C /\ perpendicularAt X B A D C /\
  perpendicularAt X C D A B /\ perpendicularAt X C D B A /\
  perpendicularAt X D C A B /\ perpendicularAt X D C B A.
Proof.
intros X A B C D HP.
split; [exact HP|]; split; [apply perp_in_left_comm, HP|].
split; [apply perp_in_right_comm, HP|]; split; [apply perp_in_comm, HP|].
split; [apply l8_12, HP|]; split; [apply perp_in_right_comm, l8_12, HP|].
split; [apply perp_in_left_comm, l8_12, HP|apply perp_in_comm, l8_12, HP].
Qed.

Lemma perp_col4 : forall A B C D P Q R S,
  P <> Q -> R <> S ->
  collinear A B P -> collinear A B Q -> collinear C D R -> collinear C D S ->
  perpendicular A B C D ->
  perpendicular P Q R S.
Proof.
intros A B C D P Q R S HPQ HRS HC1 HC2 HC3 HC4 HP.
apply (perp_col2 A B); [|assumption..].
apply perp_sym, (perp_col2 C D); [apply perp_sym|..]; assumption.
Qed.

Lemma perp_col2__neq : forall O A A' X Y,
  perpendicular O A O A' -> collinear O A X -> collinear O A' Y ->
  O <> X -> X <> Y.
Proof.
intros O A A' X Y HPerp HCol1 HCol2 HOX HXY; subst Y.
destruct (perp_not_col2 O A O A' HPerp) as [HNCol|HNCol]; apply HNCol; ColR.
Qed.

(* Unused in GeoCoq. *)
Lemma diff_per_diff : forall A B P R,
  A <> B -> congruent A P B R -> rightAngle B A P -> rightAngle A B R -> P <> R.
Proof.
intros A B P R HAB HC HP1 HP2 HPR; subst R.
apply HAB, (l8_7 P); apply l8_2; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma per_not_colp : forall A B P R,
  A <> B -> A <> P -> B <> R ->
  rightAngle B A P -> rightAngle A B R ->
  ~ collinear P A R.
Proof.
intros A B P R HAB HAP HBR HP1 HP2 HC.
apply HAB, (l8_7 R); apply l8_2; [|assumption].
apply (per_col B A P R); Col.
Qed.

Lemma perp_in_col_perp_in : forall A B C D E P,
  C <> E -> collinear C D E -> perpendicularAt P A B C D ->
  perpendicularAt P A B C E.
Proof.
intros A B C D E P HCE HC [HAB [HCD [HC1 [HC2 HP]]]].
repeat split; [assumption|assumption|assumption|ColR|].
intros U V HU HV; apply HP; [assumption|ColR].
Qed.

Lemma perp_in_perp_bis : forall A B C D X,
  perpendicularAt X A B C D -> perpendicular X B C D \/ perpendicular A X C D.
Proof.
intros A B C D X HP.
destruct (eq_dec_points X A) as [|HXA]; [subst X; left; exists A; exact HP|].
right; destruct HP as [HAB [HCD [HC1 [HC2 HP]]]].
exists X; repeat split; [auto|assumption|Col|assumption|].
intros U V HU HV; apply HP; [ColR|assumption].
Qed.

Lemma col_per_perp : forall A B C D,
  A <> B -> B <> C -> D <> C ->
  collinear B C D -> rightAngle A B C ->
  perpendicular C D A B.
Proof.
intros A B C D HAB HBC HDC HC HP.
destruct (eq_dec_points D B) as [|HDB];
[subst D; apply perp_left_comm, perp_sym, per_perp; assumption|].
apply perp_sym, (perp_col2_bis A B B C); [apply per_perp|Col|Col|auto];
assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma per_cong_mid : forall A B C H,
  B <> C -> betweenNonStrict A B C -> congruent A H C H -> rightAngle H B C ->
  midpoint B A C.
Proof.
intros A B C H HBC HB HC HP.
destruct (symmetric_point_construction H B) as [H' HM].
assert (HC1 : congruent A H A H').
  {
  assert (HP1 : rightAngle A B H).
    {
    apply l8_2, (per_col H B C A); [assumption|assumption|].
    apply bet_col in HB; Col.
    }
  destruct HP1 as [H'' [HM' HC1]]; treat_equalities; assumption.
  }
assert (HC2 : congruent C H C H')
  by (destruct (l8_2 H B C HP) as [H'' []]; treat_equalities; assumption).
split; [assumption|apply cong_left_commutativity].
destruct HM as [HB1 HC3].
apply (l4_2 H B H' A H B H' C); repeat split; Cong.
apply (cong_transitivity H' A H A); [Cong|].
apply (cong_transitivity H A H C); Cong.
Qed.

Lemma cong_perp_or_mid : forall A B M X,
  A <> B -> midpoint M A B -> congruent A X B X ->
  X = M \/ ~ collinear A B X /\ perpendicularAt M X M A B.
Proof.
intros A B M X HAB HM HC.
destruct (col_dec A B X) as [HCol|HNC].
- left; destruct (l7_20 X A B) as [|HM']; [Col|Cong|contradiction|].
  apply (l7_17 A B); assumption.
- right; split; [assumption|].
  assert (HMX : M <> X).
    {
    intro H; subst X; apply HNC.
    destruct HM as [HB _]; apply bet_col in HB; Col.
    }
  destruct (midpoint_distinct_1 M A B HAB HM) as [HMA HMB].
  apply (perp_in_col_perp_in X M A M B M);
  [auto|apply midpoint_col in HM; Col|].
  apply perp_in_right_comm, per_perp_in; [auto|auto|exists B; split; Cong].
Qed.

Lemma col_per2_cases : forall A B C D B',
  B <> C -> B' <> C -> C <> D ->
  collinear B C D -> rightAngle A B C -> rightAngle A B' C ->
  B = B' \/ ~ collinear B' C D.
Proof.
intros A B C D B' HBC HB'C HCD HC HP1 HP2.
destruct (eq_dec_points B B') as [|HBB']; [left; assumption|right; intro HC'].
assert (HC'' : collinear C B B') by ColR.
apply HBB', (l8_7 A).
- apply (per_col A B C B'); Col.
- apply (per_col A B' C B); Col.
Qed.

(* Unused in GeoCoq. *)
Lemma midpoint_distinct : forall A B X C C',
  ~ collinear A B C -> collinear A B X -> midpoint X C C' -> C <> C'.
Proof.
intros A B X C C' HNC HC HM HCC'; subst C'; apply HNC.
treat_equalities; assumption.
Qed.

Lemma perp_col1 : forall A B C D X,
  C <> X -> perpendicular A B C D -> collinear C D X -> perpendicular A B C X.
Proof. intros A B C D X HCX HP HC; apply (perp_col2_bis A B C D); Col. Qed.

Lemma perp_exists : forall O A B,
  A <> B -> exists X, perpendicular O X A B.
Proof.
intros O A B HAB.
destruct (col_dec A B O) as [HC|HNC].
- destruct (diff_col_ex3 A B O HC) as [C [HAC [HBC [HOC HC']]]].
  destruct (l8_21 O C O HOC) as [P [T [HP _]]].
  exists P; apply perp_comm, perp_sym, (perp_col2 O C);
  [assumption|auto|ColR|ColR].
- destruct (l8_18_existence A B O HNC) as [X [_ HP]].
  exists X; apply perp_sym, HP.
Qed.

Lemma perp_vector : forall A B,
  A <> B -> exists X, exists Y, perpendicular A B X Y.
Proof.
intros A B HAB; destruct (perp_exists A A B HAB) as [Y HP].
exists A, Y; apply perp_sym, HP.
Qed.

Lemma perp_in_id : forall A B C X,
  perpendicularAt X A B C A -> X = A.
Proof.
intros A B C X HP; apply (l8_14_2_1b X A B C A A); [assumption|Col|Col].
Qed.

(* Unused in GeoCoq. *)
Lemma l8_22_bis : forall A B P R X,
  A <> B -> A <> P ->
  perpendicular A B P A -> perpendicular A B R B ->
  congruent A P B R -> collinear A B X -> betweenNonStrict P X R ->
  congruent A R P B /\ midpoint X A B /\ midpoint X P R.
Proof.
intros A B P R X HAB HAP HP1 HP2 HC1 HC2 HB.
apply l8_22;
[assumption|assumption|apply perp_per_1, HP1
|apply perp_per_1, perp_left_comm, HP2|assumption..].
Qed.

(* Unused in GeoCoq. *)
Lemma perp_proj : forall A B C D,
  perpendicular A B C D -> ~ collinear A C D ->
  exists X, collinear A B X /\ perpendicular A X C D.
Proof.
intros A B C D [X HP] HNC; exists X.
destruct (perp_in_col A B C D X HP) as [HC1 HC2].
split; [assumption|apply (perp_col A B)];
[intro; subst; apply HNC; Col|exists X; assumption|assumption].
Qed.

Lemma col_per2__per : forall A B C P X,
  A <> B -> collinear A B C -> rightAngle A X P -> rightAngle B X P ->
  rightAngle C X P.
Proof.
intros A B C P X HAB HC HP1 HP2.
destruct (symmetric_point_construction P X) as [Q HM].
exists Q; split; [assumption|].
apply (l4_17 A B); [assumption|assumption|..];
apply (per_double_cong _ X); assumption.
Qed.

Lemma out2_per__per : forall A O B P Q,
  rightAngle A O B -> onRay O A P -> onRay O B Q -> rightAngle P O Q.
Proof.
intros A O B P Q HPer HO1 HO2.
assert (HOA : O <> A) by (assert_diffs; auto).
assert (HOB : O <> B) by (assert_diffs; auto).
assert (HP1 : rightAngle A O Q) by (apply per_col with B; Col).
apply l8_2, per_col with A; [auto|apply l8_2; auto|Col].
Qed.

End T8.

Ltac clean_reap_hyps_new_orth :=
  match goal with
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?A ?B ?D ?C       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?C ?D ?A ?B       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?C ?D ?B ?A       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?D ?C ?B ?A       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?D ?C ?A ?B       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?B ?A ?C ?D       |- _ => clear H2
  | H : perpendicular ?A ?B ?C ?D,
    H2 : perpendicular ?B ?A ?D ?C       |- _ => clear H2
  | H : rightAngle ?A ?D ?C,
    H2 : rightAngle ?C ?D ?A           |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?A ?B ?D ?C |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?C ?D ?A ?B |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?C ?D ?B ?A |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?D ?C ?B ?A |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?D ?C ?A ?B |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?B ?A ?C ?D |- _ => clear H2
  | H : perpendicularAt ?X ?A ?B ?C ?D,
    H2 : perpendicularAt ?X ?B ?A ?D ?C |- _ => clear H2
  end.

Ltac clean_reap_hyps_step_orth :=
  first [clean_reap_hyps_step_mid|clean_reap_hyps_new_orth].

Ltac clean_reap_hyps ::= clean_duplicated_hyps;
repeat clean_reap_hyps_step_orth.

Ltac assert_diffs_new_orth :=
  match goal with
  | H : lessEqual ?A ?B ?C ?D, H2 : ?B <> ?A |- _ =>
      let T := fresh in (not_exist_hyp_comm C D);
      assert (T := le_diff A B C D (swap_diff B A H2) H)
  | H : rightAngle ?A ?B ?C,   H2 : ?A <> ?B |- _ =>
      let T := fresh in (not_exist_hyp_comm A C);
      assert (T := per_distinct A B C H H2)
  | H : rightAngle ?A ?B ?C,   H2 : ?B<>?A   |- _ =>
      let T := fresh in (not_exist_hyp_comm A C);
      assert (T := per_distinct A B C H (swap_diff B A H2))
  | H : rightAngle ?A ?B ?C,   H2 : ?B<>?C   |- _ =>
      let T := fresh in (not_exist_hyp_comm A C);
      assert (T := per_distinct_1 A B C H H2)
  | H : rightAngle ?A ?B ?C,   H2 : ?C<>?B   |- _ =>
      let T := fresh in (not_exist_hyp_comm A C);
      assert (T := per_distinct_1 A B C H (swap_diff C B H2))
  | H : perpendicular ?A ?B ?C ?D              |- _ =>
      let T := fresh in (not_exist_hyp2 A B C D);
      assert (T := perp_distinct A B C D H);
      decompose [and] T;clear T
  | H : perpendicularAt ?X ?A ?B ?C ?D        |- _ =>
      let T := fresh in (not_exist_hyp2 A B C D);
      assert (T := perp_in_distinct X A B C D H);
      decompose [and] T;clear T
  end.

Ltac assert_diffs_step_orth :=
  first [assert_diffs_step_mid|assert_diffs_new_orth].

Ltac assert_diffs :=
  try (assert_diffs_step_orth; clean_reap_hyps;
       repeat (assert_diffs_step_orth; clean_new_diffs)).

Ltac ColR :=
 let tpoint := constr:(Tpoint) in
 let col := constr:(collinear) in
   treat_equalities; assert_cols; Col; assert_diffs; Col_refl tpoint col.

Ltac clean_trivial_hyps ::=
  repeat
  match goal with
  | H : congruent ?X1 ?X1 ?X2 ?X2 |- _ => clear H
  | H : congruent ?X1 ?X2 ?X2 ?X1 |- _ => clear H
  | H : congruent ?X1 ?X2 ?X1 ?X2 |- _ => clear H
  | H : betweenNonStrict ?X1 ?X1 ?X2      |- _ => clear H
  | H : betweenNonStrict ?X2 ?X1 ?X1      |- _ => clear H
  | H : collinear ?X1 ?X1 ?X2      |- _ => clear H
  | H : collinear ?X2 ?X1 ?X1      |- _ => clear H
  | H : collinear ?X1 ?X2 ?X1      |- _ => clear H
  | H : rightAngle ?X1 ?X2 ?X2      |- _ => clear H
  | H : rightAngle ?X1 ?X1 ?X2      |- _ => clear H
  | H : midpoint ?X1 ?X1 ?X1 |- _ => clear H
end.
