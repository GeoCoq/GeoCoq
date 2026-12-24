Require Export GeoCoq.Axioms.tarski_axioms.

(** This proves that between_identity is independent from other axioms of
    neutral geometry. *)

Section between_identity_independent.

Inductive Point :=
  P0 | P1 | P2 | P3.

Definition betweenNonStrict (A B C : Point) :=
  A = B \/ B = C \/ A = C.

Definition congruent (A B C D : Point) :=
  (A = B /\ C = D) \/ (A <> B /\ C <> D).

Lemma not_between_identity : ~ (forall A B, betweenNonStrict A B A -> A=B).
Proof.
intro H.
assert (T:= H P0 P1).
assert (P0=P1).
apply T.
unfold betweenNonStrict;tauto.
discriminate.
Qed.

Lemma cong_pseudo_reflexivity : forall A B, congruent A B B A.
Proof.
unfold congruent;intros;destruct A; destruct B;try
tauto;
right;split;discriminate.
Qed.

Lemma cong_identity : forall A B C, congruent A B C C -> A = B.
Proof.
unfold congruent.
intros A B C H.
tauto.
Qed.

Lemma cong_inner_transitivity : forall A B C D E F,
  congruent A B C D -> congruent A B E F -> congruent C D E F.
Proof.
unfold congruent; tauto.
Qed.

Lemma inner_pasch : forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  exists x, betweenNonStrict P x B /\ betweenNonStrict Q x A.
Proof.
unfold betweenNonStrict; intros.
intuition;subst;
try (exists P;tauto);
try (exists Q;tauto);
exists C;tauto.
Qed.

Lemma five_segment : forall A A' B B' C C' D D',
  congruent A B A' B' ->
  congruent B C B' C' ->
  congruent A D A' D' ->
  congruent B D B' D' ->
  betweenNonStrict A B C -> betweenNonStrict A' B' C' -> A <> B ->
  congruent C D C' D'.
Proof.
unfold betweenNonStrict, congruent;intros.
intuition;repeat subst;tauto.
Qed.

Lemma point_eq_dec : forall A B : Point, A=B \/ A<>B.
Proof.
intros A B.
destruct A; destruct B;try tauto;right;discriminate.
Qed.

Lemma segment_construction : forall A B C D,
  exists E, betweenNonStrict A B E /\ congruent B E C D.
Proof.
intros A B C D.
unfold betweenNonStrict, congruent.
elim (point_eq_dec C D).
intros H.
exists B.
tauto.
intros H.
elim (point_eq_dec A B).
intro H0;subst.
destruct B;
try (exists P0; split; try tauto; right; split; try discriminate; assumption);
exists P1; split; try tauto; right; split; try discriminate; assumption.
intros H0; exists A; firstorder.
Qed.

Lemma lower_dim : exists A, exists B, exists C, ~ (betweenNonStrict A B C \/
  betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
exists P0.
exists P1.
exists P2.
unfold betweenNonStrict.
intro H.
intuition discriminate.
Qed.

Lemma cong_sym : forall A B C D, congruent A B C D -> congruent C D A B.
Proof.
unfold congruent.
intros A B C D H;tauto.
Qed.

Lemma cong_aux : forall A, congruent A P0 A P1 -> A = P2 \/ A = P3.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma cong_aux_2 : forall A, congruent A P0 A P2 -> A = P1 \/ A = P3.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma cong_aux_3 : forall A, congruent A P1 A P2 -> A = P0 \/ A = P3.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma cong_aux_4 : forall A, congruent A P0 A P3 -> A = P1 \/ A = P2.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma cong_aux_5 : forall A, congruent A P1 A P3 -> A = P0 \/ A = P2.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma cong_aux_6 : forall A, congruent A P2 A P3 -> A = P0 \/ A = P1.
Proof.
intros A H.
destruct A;unfold congruent in *;
intuition;congruence.
Qed.

Lemma upper_dim : forall A B C P Q ,
  P <> Q -> congruent A P A Q -> congruent B P B Q -> congruent C P C Q ->
  (betweenNonStrict A B C \/ betweenNonStrict B C A \/ betweenNonStrict C A B).
Proof.
intros A B C P Q H H0 H1 H2.
destruct P; destruct Q; try solve [intuition];
try (apply cong_aux in H0; apply cong_aux in H1; apply cong_aux in H2);
try (apply cong_aux_2 in H0; apply cong_aux_2 in H1; apply cong_aux_2 in H2);
try (apply cong_aux_3 in H0; apply cong_aux_3 in H1; apply cong_aux_3 in H2);
try (apply cong_aux_4 in H0; apply cong_aux_4 in H1; apply cong_aux_4 in H2);
try (apply cong_aux_5 in H0; apply cong_aux_5 in H1; apply cong_aux_5 in H2);
try (apply cong_aux_6 in H0; apply cong_aux_6 in H1; apply cong_aux_6 in H2);
try (apply cong_sym in H0; apply cong_sym in H1; apply cong_sym in H2);
try (apply cong_aux in H0; apply cong_aux in H1; apply cong_aux in H2);
try (apply cong_aux_2 in H0; apply cong_aux_2 in H1; apply cong_aux_2 in H2);
try (apply cong_aux_3 in H0; apply cong_aux_3 in H1; apply cong_aux_3 in H2);
try (apply cong_aux_4 in H0; apply cong_aux_4 in H1; apply cong_aux_4 in H2);
try (apply cong_aux_5 in H0; apply cong_aux_5 in H1; apply cong_aux_5 in H2);
try (apply cong_aux_6 in H0; apply cong_aux_6 in H1; apply cong_aux_6 in H2);
intuition; subst; unfold betweenNonStrict; tauto.
Qed.

Lemma not_bet_diff : forall A B C,
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
  betweenNonStrict C A B) -> A <> B /\ B <> C /\ A <> C.
Proof.
unfold betweenNonStrict; intros.
destruct A; destruct B; destruct C; intuition.
Qed.

Lemma euclid : forall A B C,
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
  betweenNonStrict C A B) ->
  exists CC, congruent A CC B CC /\ congruent A CC C CC.
Proof.
intros A B C H.
apply not_bet_diff in H; spliter; unfold congruent.
destruct A; destruct B; destruct C; try tauto;
try (exists P3; split; right; split; discriminate);
try (exists P2; split; right; split; discriminate);
try (exists P1; split; right; split; discriminate);
exists P0; split; right; split; discriminate.
Qed.

End between_identity_independent.