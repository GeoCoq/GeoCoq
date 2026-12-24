Require Export GeoCoq.Main.Annexes.cong_bet.
Require Export GeoCoq.Main.Tarski_dev.Ch04_col.

(** Results about collinearity that are not in chapter 4 of SST. *)

Section T4.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** This lemma is used by tactics for trying several permutations. *)
Lemma Col_cases : forall A B C,
  collinear A B C \/ collinear A C B \/ collinear B A C \/
  collinear B C A \/ collinear C A B \/ collinear C B A ->
  collinear A B C.
Proof. intros A B C HCS; repeat (destruct HCS as [HC|HCS]; Col). Qed.

Lemma Col_perm : forall A B C,
  collinear A B C ->
  collinear A B C /\ collinear A C B /\ collinear B A C /\
  collinear B C A /\ collinear C A B /\ collinear C B A.
Proof. intros A B C HC; repeat split; Col. Qed.

Lemma not_col_distincts : forall A B C,
  ~ collinear A B C ->
  ~ collinear A B C /\ A <> B /\ B <> C /\ A <> C.
Proof. intros A B C HF; repeat split; [auto|intro; subst; apply HF; Col..]. Qed.

Lemma NCol_cases : forall A B C,
  ~ collinear A B C \/ ~ collinear A C B \/ ~ collinear B A C \/
  ~ collinear B C A \/ ~ collinear C A B \/ ~ collinear C B A ->
  ~ collinear A B C.
Proof. intros A B C HE; decompose [or] HE; Col. Qed.

Lemma NCol_perm : forall A B C,
  ~ collinear A B C ->
  ~ collinear A B C /\ ~ collinear A C B /\ ~ collinear B A C /\
  ~ collinear B C A /\ ~ collinear C A B /\ ~ collinear C B A.
Proof. intros A B C HNC; repeat split; Col. Qed.

Lemma col_cong_3_cong_3_eq : forall A B C A' B' C1 C2,
  A <> B ->
  collinear A B C ->
  congruentTriangles A B C A' B' C1 -> congruentTriangles A B C A' B' C2 ->
  C1 = C2.
Proof.
intros A B C A' B' C1 C2 HAB HC [HC1 [HC2 HC3]] [HC4 [HC5 HC6]].
apply (l4_18 A' B'); [intro; treat_equalities; auto| |eCong..].
apply (l4_13 A B C); [Col|unfold congruentTriangles; Cong].
Qed.

End T4.