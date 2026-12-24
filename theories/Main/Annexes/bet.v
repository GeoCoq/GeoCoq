Require Export GeoCoq.Main.Annexes.cong.
Require Export GeoCoq.Main.Tarski_dev.Ch03_bet.

(** Results about betweenness that are not in chapter 3 of SST. *)

Section T2_1.

Context {Tn: Tarski_neutral}.

(** This lemma is used by tactics for trying several permutations. *)
Lemma Bet_cases : forall A B C,
  betweenNonStrict A B C \/ betweenNonStrict C B A ->
  betweenNonStrict A B C.
Proof. intros; decompose [or] H; auto using between_symmetry. Qed.

Lemma Bet_perm : forall A B C,
  betweenNonStrict A B C ->
  betweenNonStrict A B C /\ betweenNonStrict C B A.
Proof. intros A B C H; auto using between_symmetry. Qed.

Lemma bet_neq12__neq : forall A B C,
  betweenNonStrict A B C -> A <> B ->
  A <> C.
Proof. intros A B C HB HD H; subst; apply HD, between_identity, HB. Qed.

Lemma bet_neq21__neq : forall A B C,
  betweenNonStrict A B C -> B <> A ->
  A <> C.
Proof. intros A B C H H0; apply (bet_neq12__neq _ B); auto. Qed.

Lemma bet_neq23__neq : forall A B C,
  betweenNonStrict A B C -> B <> C ->
  A <> C.
Proof. intros A B C HB HD H; subst; apply (bet_neq21__neq C B C); auto. Qed.

Lemma bet_neq32__neq : forall A B C,
  betweenNonStrict A B C -> C <> B -> A <> C.
Proof. intros A B C H H0; apply (bet_neq23__neq _ B); auto. Qed.

Lemma not_bet_distincts : forall A B C,
  ~ betweenNonStrict A B C -> A <> B /\ B <> C.
Proof.
intros A B C HF; split; intro; subst; apply HF;
[apply between_trivial2|apply between_trivial].
Qed.

End T2_1.

Section T2_2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma another_point : forall A : Tpoint,
  exists B, A <> B.
Proof.
intro A; destruct (point_construction_different A A) as [B []].
exists B; assumption.
Qed.

Lemma BetSEq : forall A B C,
  between A B C <-> betweenNonStrict A B C /\ A <> B /\ A <> C /\ B <> C.
Proof.
unfold between; split; [intros [HB [HAB HBC]]|tauto].
repeat split; auto; intro; treat_equalities; auto.
Qed.

End T2_2.

Section Beeson_1.

(** Another proof of l2_11 without eq_dec_points but using Cong stability
inspired by Micheal Beeson. #<a href="http://www.michaelbeeson.com/research/papers/AxiomatizingConstructiveGeometry.pdf"></a> # *)

Context {Tn: Tarski_neutral}.

Variable Cong_stability : forall A B C D,
  ~ ~ congruent A B C D -> congruent A B C D.

(* Unused in GeoCoq. *)
Lemma l2_11_b : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent A B A' B' -> congruent B C B' C' ->
  congruent A C A' C'.
Proof.
intros A B C A' B' C' HB1 HB2 HC1 HC2; apply Cong_stability; intro HNC.
assert (HAB : A <> B) by (intro; treat_equalities; Cong).
cut (congruent C A C' A'); [Cong|].
apply (five_segment _ _ _ _ _ _ _ _ HC1); Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma cong_dec_eq_dec_b :
  (forall A B : Tpoint, ~~ A = B -> A = B).
Proof.
intros A B HAB; apply (cong_identity _ _ A), Cong_stability.
intro HNC; apply HAB; intro; subst; apply HNC; Cong.
Qed.

End Beeson_1.

Section Beeson_2.

Context {Tn: Tarski_neutral}.

Variable Bet_stability : forall A B C,
  ~ ~ betweenNonStrict A B C -> betweenNonStrict A B C.

(* Unused in GeoCoq. *)
Lemma bet_dec_eq_dec_b :
  (forall A B : Tpoint, ~~ A = B -> A = B).
Proof.
intros A B HAB; apply between_identity, Bet_stability; intro HNB.
apply HAB; intro; subst; apply HNB; Between.
Qed.

End Beeson_2.