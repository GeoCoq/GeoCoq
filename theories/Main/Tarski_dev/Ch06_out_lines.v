Require Export GeoCoq.Main.Annexes.bet_le.

Section T6.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma bet_out : forall A B C,
  B <> A -> betweenNonStrict A B C -> onRay A B C.
Proof.
intros A B C HBA HB; repeat split; auto; intro; treat_equalities; auto.
Qed.

Lemma bet_out_1 : forall A B C,
  B <> A -> betweenNonStrict C B A -> onRay A B C.
Proof. intros A B C HBA HB; apply bet_out; Between. Qed.

Lemma out_distinct : forall A B C,
  onRay A B C -> B <> A /\ C <> A.
Proof. intros A B C [HBA [HCA _]]; split; assumption. Qed.

Lemma out_col : forall A B C,
  onRay A B C -> collinear A B C.
Proof. intros A B C [_ [_ [HB|HB]]]; unfold collinear; Between. Qed.

Lemma l6_2 : forall A B C P,
  A <> P -> B <> P -> C <> P -> betweenNonStrict A P C ->
  (betweenNonStrict B P C <-> onRay P A B).
Proof.
intros A B C P HAP HBP HCP HB1; split.
- intro HB2; repeat split; [assumption..|apply (l5_2 C P); Between].
- intros [_ [_ [HB2|HB2]]]; eBetween.
Qed.

Lemma bet_out__bet : forall A B C P,
  betweenNonStrict A P C -> onRay P A B -> betweenNonStrict B P C.
Proof.
intros A B C P HB HO.
destruct (eq_dec_points C P) as [|HCP]; [subst; Between|].
destruct (out_distinct P A B HO); apply (l6_2 A); auto.
Qed.

Lemma l6_3_1 : forall A B P,
  onRay P A B ->
  A <> P /\ B <> P /\
  exists C, C <> P /\ betweenNonStrict A P C /\ betweenNonStrict B P C.
Proof.
intros A B P HO.
destruct (out_distinct P A B HO) as [HAP HBP].
destruct (point_construction_different A P) as [C [HB HPC]].
split; [exact HAP|split; [exact HBP|]].
exists C; split; [intro HCP; apply HPC, eq_sym, HCP|split; [exact HB|]].
apply (l6_2 A B C P); [| |intro HCP; apply HPC, eq_sym, HCP|..]; easy.
Qed.

Lemma l6_3_2 : forall A B P,
  (A <> P /\ B <> P /\
   exists C, C <> P /\ betweenNonStrict A P C /\ betweenNonStrict B P C) ->
  onRay P A B.
Proof.
intros A B P [HAP [HBP [C [HCP [HB1 HB2]]]]].
apply (l6_2 A B C P); assumption.
Qed.

Lemma l6_4_1 : forall A B P,
  onRay P A B -> collinear A P B /\ ~ betweenNonStrict A P B.
Proof.
intros A B P HO; split; [apply col_permutation_4, out_col, HO|].
destruct HO as [HAP [HBP [HB1|HB1]]]; intro HB2; [apply HAP|apply HBP];
[apply (between_equality A P B)|apply (between_equality B P A)]; Between.
Qed.

Lemma l6_4_2 : forall A B P,
  collinear A P B /\ ~ betweenNonStrict A P B -> onRay P A B.
Proof.
intros A B P [HC HNB].
assert (HAP : A <> P) by (intro; subst; apply HNB; Between).
assert (HBP : B <> P) by (intro; subst; apply HNB; Between).
repeat split; [assumption..|]; destruct HC as [HB|[HB|HB]];
[contradiction|right|left]; Between.
Qed.

(** out reflexivity. l6_5 *)

Lemma out_trivial : forall P A,
  A <> P -> onRay P A A.
Proof. intros P A HAP; repeat split; Between. Qed.

(** out symmetry. *)

Lemma l6_6 : forall P A B,
  onRay P A B -> onRay P B A.
Proof. intros P A B [HAP [HBP [HB|HB]]]; split; Between. Qed.

(** out transitivity. *)

Lemma l6_7 : forall P A B C,
  onRay P A B -> onRay P B C -> onRay P A C.
Proof.
intros P A B C [HAP [HBP HB1]] [_ [HCP HB2]]; repeat split; [assumption..|].
destruct HB1 as [HB1|HB1]; destruct HB2 as [HB2|HB2].
- left; eBetween.
- apply (l5_3 P A C B); assumption.
- apply (l5_1 P B); auto.
- right; eBetween.
Qed.

Lemma l6_11_uniqueness : forall A B C R X Y,
  onRay A X R -> congruent A X B C ->
  onRay A Y R -> congruent A Y B C ->
  X = Y.
Proof.
intros A B C R X Y HO1 HC1 HO2 HC2.
destruct (out_distinct A X R HO1) as [HXA HRA].
destruct (out_distinct A Y R HO2) as [HYA _].
destruct (point_construction_different R A) as [Q [HB HAQ]].
assert (HQA : Q <> A) by (intro HQA; apply HAQ, eq_sym, HQA).
assert (HB1 : betweenNonStrict Q A X)
  by (apply between_symmetry, (l6_2 R X Q A); [..|apply l6_6]; assumption).
assert (HB2 : betweenNonStrict Q A Y)
  by (apply between_symmetry, (l6_2 R Y Q A); [..|apply l6_6]; assumption).
apply (construction_uniqueness Q A B C X Y); assumption.
Qed.

Lemma l6_11_existence : forall A B C R,
  R <> A -> B <> C ->
  exists X, onRay A X R /\ congruent A X B C.
Proof.
intros A B C R HRA HBC.
destruct (point_construction_different R A) as [Q [HB1 HAQ]].
destruct (segment_construction Q A B C) as [X [HB2 HC]].
assert (HXA : X <> A)
  by (intro; subst X; apply HBC, (cong_reverse_identity A), HC).
assert (HQA : Q <> A) by (intro HQA; apply HAQ, eq_sym, HQA).
exists X; split; [|exact HC].
apply (l6_2 X R Q A); [..|apply between_symmetry|]; assumption.
Qed.

Lemma l6_13_1 : forall P A B,
  onRay P A B -> lessEqual P A P B -> betweenNonStrict P A B.
Proof.
intros P A B HO [Y [HB HC]].
destruct (out_distinct P A B HO) as [HAP HBP].
assert (Y = A); [|subst Y; assumption].
apply (l6_11_uniqueness P P A B); [apply bet_out|Cong|exact HO|Cong];
[intro; treat_equalities; auto|exact HB].
Qed.

Lemma l6_13_2 : forall P A B,
  onRay P A B -> betweenNonStrict P A B -> lessEqual P A P B.
Proof. intros P A B HO HB; exists A; split; Cong. Qed.

Lemma l6_16_1 : forall P Q S X,
  P <> Q -> collinear S P Q -> collinear X P Q -> collinear X P S.
Proof.
intros P Q S X HPQ HC1 HC2.
destruct (eq_dec_points S P) as [|HSP]; [subst; Col|].
destruct (eq_dec_points X P) as [|HXP]; [subst; Col|].
destruct (bet_dec S P Q) as [HB1|HNB1]; destruct (bet_dec X P Q) as [HB2|HNB2].
- apply col_permutation_4, out_col, (l6_2 X S Q P); auto.
- apply bet_col, (bet_out__bet Q X S P); [Between|].
  apply l6_6, l6_4_2; split; assumption.
- apply col_permutation_3, bet_col, (bet_out__bet Q S X P); [Between|].
  apply l6_6, l6_4_2; split; assumption.
- apply col_permutation_4, out_col, (l6_7 P X Q S); [|apply l6_6];
  apply l6_4_2; split; assumption.
Qed.

Lemma col_transitivity_1 : forall P Q A B,
  P <> Q -> collinear P Q A -> collinear P Q B -> collinear P A B.
Proof.
intros P Q A B HPQ HC1 HC2.
apply col_permutation_1, (l6_16_1 P Q A B); Col.
Qed.

Lemma col_transitivity_2 : forall P Q A B,
  P <> Q -> collinear P Q A -> collinear P Q B -> collinear Q A B.
Proof.
intros P Q A B HPQ HC1 HC2; apply (col_transitivity_1 Q P A B); Col.
Qed.

Lemma col3 : forall X Y A B C,
  X <> Y ->
  collinear X Y A -> collinear X Y B -> collinear X Y C ->
  collinear A B C.
Proof.
intros X Y A B C HXY HC1 HC2 HC3.
destruct (eq_dec_points C X) as [|HCX];
[subst C; apply col_permutation_1, (col_transitivity_1 X Y); assumption|].
apply col_permutation_1, (col_transitivity_1 C X); [assumption| |];
apply col_permutation_4, (col_transitivity_1 X Y); assumption.
Qed.

(** Unicity of intersection *)

Lemma l6_21 : forall A B C D P Q,
  ~ collinear A B C -> C <> D ->
  collinear A B P -> collinear A B Q -> collinear C D P -> collinear C D Q ->
  P = Q.
Proof.
intros A B C D P Q HNC HCD HC1 HC2 HC3 HC4.
destruct (eq_dec_points P Q) as [|HPQ]; [assumption|exfalso; apply HNC].
destruct (not_col_distincts A B C HNC) as [_ [HAB _]].
assert (collinear A P Q) by (apply (col_transitivity_1 A B); assumption).
assert (collinear B P Q) by (apply (col_transitivity_2 A B); assumption).
assert (collinear C P Q) by (apply (col_transitivity_1 C D); assumption).
apply (col3 P Q); Col.
Qed.

(** This is l6_25 of Tarski *)
Lemma not_col_exists : forall A B,
  A <> B -> exists C, ~ collinear A B C.
Proof.
intros A B HAB.
destruct (col_dec A B PA) as [HC1|]; [|exists PA; assumption].
destruct (col_dec A B PB) as [HC2|]; [|exists PB; assumption].
destruct (col_dec A B PC) as [HC3|]; [|exists PC; assumption].
exfalso; exact (lower_dim (col3 A B PA PB PC HAB HC1 HC2 HC3)).
Qed.

End T6.

#[global]
Hint Resolve col_transitivity_1 col_transitivity_2 out_col : col.
#[global]
Hint Resolve bet_out bet_out_1 out_trivial l6_6 : out.

Ltac Out := auto 4 with out.

Ltac eCol := eauto with col.