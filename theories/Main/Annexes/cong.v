Require Export GeoCoq.Main.Tarski_dev.Ch02_cong.

(** Results about congruence that are not in chapter 2 of SST. *)

Section T1_1.

Context {Tn: Tarski_neutral}.

Lemma not_cong_2134 : forall A B C D,
  ~ congruent A B C D -> ~ congruent B A C D.
Proof. auto with cong. Qed.

Lemma not_cong_1243 : forall A B C D,
  ~ congruent A B C D -> ~ congruent A B D C.
Proof. auto with cong. Qed.

Lemma not_cong_2143 : forall A B C D,
  ~ congruent A B C D -> ~ congruent B A D C.
Proof. auto with cong. Qed.

Lemma not_cong_3412 : forall A B C D,
  ~ congruent A B C D -> ~ congruent C D A B.
Proof. auto with cong. Qed.

Lemma not_cong_4312 : forall A B C D,
  ~ congruent A B C D -> ~ congruent D C A B.
Proof. auto with cong. Qed.

Lemma not_cong_3421 : forall A B C D,
  ~ congruent A B C D -> ~ congruent C D B A.
Proof. auto with cong. Qed.

Lemma not_cong_4321 : forall A B C D,
  ~ congruent A B C D -> ~ congruent D C B A.
Proof. auto with cong. Qed.

End T1_1.

#[global]
Hint Resolve not_cong_2134 not_cong_1243 not_cong_2143
             not_cong_3412 not_cong_4312 not_cong_3421 not_cong_4321 : cong.

Section T1_2.

Context {Tn: Tarski_neutral}.

Lemma cong_diff : forall A B C D,
  A <> B -> congruent A B C D -> C <> D.
Proof.
intros A B C D HAB HC HCD; subst.
apply cong_identity in HC; exact (HAB HC).
Qed.

Lemma cong_diff_2 : forall A B C D,
  B <> A -> congruent A B C D -> C <> D.
Proof.
intros A B C D HBA HC HCD; subst.
apply cong_identity in HC; subst; apply HBA; reflexivity.
Qed.

Lemma cong_diff_3 : forall A B C D,
  C <> D -> congruent A B C D -> A <> B.
Proof.
intros A B C D HCD HC HAB; subst.
apply cong_3421, cong_identity in HC; exact (HCD HC).
Qed.

Lemma cong_diff_4 : forall A B C D,
  D <> C -> congruent A B C D -> A <> B.
Proof.
intros A B C D HDC HC HAB; subst.
apply cong_3421, cong_identity in HC; subst.
apply HDC; reflexivity.
Qed.

End T1_2.

Section T1_3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma distinct : forall P Q R : Tpoint,
  P <> Q -> (R <> P \/ R <> Q).
Proof.
intros P Q R HPQ; elim (eq_dec_points R P); intro; [subst R|left; tauto].
right; exact HPQ.
Qed.

(* Unused in GeoCoq. *)
Lemma bet_cong3 : forall A B C A' B',
  betweenNonStrict A B C -> congruent A B A' B' ->
  exists C', congruentTriangles A B C A' B' C'.
Proof.
intros A B C A' B' HB1 HC1.
destruct (segment_construction A' B' B C) as [C' [HB2 HC2]].
now exists C'; split; [exact HC1|split; [apply (l2_11 A B C A' B')|]; Cong].
Qed.

Lemma Cong_cases : forall A B C D,
  congruent A B C D \/ congruent A B D C \/
  congruent B A C D \/ congruent B A D C \/
  congruent C D A B \/ congruent C D B A \/
  congruent D C A B \/ congruent D C B A ->
  congruent A B C D.
Proof. intros A B C D H; decompose [or] H; clear H; Cong. Qed.

Lemma Cong_perm : forall A B C D,
  congruent A B C D ->
  congruent A B C D /\ congruent A B D C /\
  congruent B A C D /\ congruent B A D C /\
  congruent C D A B /\ congruent C D B A /\
  congruent D C A B /\ congruent D C B A.
Proof. intros A B C D H; repeat split; Cong. Qed.

End T1_3.