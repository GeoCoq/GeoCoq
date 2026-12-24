(* Gabriel Braun April 2013 *)

Require Export GeoCoq.Main.Tarski_dev.Ch13_2_length.
From Stdlib Require Import Setoid.

Section Angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma ang_exists : forall A B C,
  A <> B -> C <> B -> exists a, Q_CongA a /\ a A B C.
Proof.
intros A B C HAB HCB; exists (fun D E F => congruentAngles A B C D E F).
split; [exists A, B, C; split; [auto|split; [auto|tauto]]|].
apply conga_refl; auto.
Qed.

Lemma ex_points_ang : forall a, Q_CongA a -> exists A B C, a A B C.
Proof.
intros a [A [B [C [HAB [HCB HE]]]]].
exists A, B, C; apply HE, conga_refl; auto.
Qed.

Lemma ang_conga : forall a A B C A' B' C',
  Q_CongA a -> a A B C -> a A' B' C' -> congruentAngles A B C A' B' C'.
Proof.
intros a A B C A' B' C' [D [E [F [_ [_ HE]]]]] H1 H2.
apply (conga_trans _ _ _ D E F); [apply conga_sym|]; apply HE; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma is_ang_conga : forall A B C A' B' C' a,
  Ang A B C a -> Ang A' B' C' a -> congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' a [HQ H1] [_ H2].
apply (ang_conga a); assumption.
Qed.

Lemma is_ang_conga_is_ang : forall A B C A' B' C' a,
  Ang A B C a -> congruentAngles A B C A' B' C' -> Ang A' B' C' a.
Proof.
intros A B C A' B' C' a [HQ H1] HC.
split; [exact HQ|]; destruct HQ as [D [E [F [_ [_ HE]]]]].
apply HE, (conga_trans _ _ _ A B C); [apply HE, H1|exact HC].
Qed.

Lemma ang_cong_ang : forall a A B C A' B' C',
  Q_CongA a -> a A B C -> congruentAngles A B C A' B' C' -> a A' B' C'.
Proof.
intros a A B C A' B' C' HQ H HC.
destruct (is_ang_conga_is_ang A B C A' B' C' a) as [_ H'];
[split; assumption|exact HC|exact H'].
Qed.

(* Unused in GeoCoq. *)
Lemma not_conga_not_ang : forall A B C A' B' C' a,
  Q_CongA a -> ~ congruentAngles A B C A' B' C' -> a A B C -> ~ a A' B' C'.
Proof.
intros A B C A' B' C' a HQ HNC H1 H2.
apply HNC, (ang_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_conga_is_ang : forall A B C A' B' C' a,
  ~ congruentAngles A B C A' B' C' -> Ang A B C a -> ~ a A' B' C'.
Proof.
intros A B C A' B' C' a HNC [HQ H1] H2.
apply HNC, (ang_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_cong_is_ang1 : forall A B C A' B' C' a,
  ~ congruentAngles A B C A' B' C' -> Ang A B C a -> ~ Ang A' B' C' a.
Proof.
intros A B C A' B' C' a HNC [HQ H1] [_ H2].
apply HNC, (ang_conga a); assumption.
Qed.

Lemma ex_eqa : forall a1 a2,
  (exists A B C, Ang A B C a1 /\ Ang A B C a2) -> EqA a1 a2.
Proof.
intros a1 a2 [A [B [C [[HQ1 H1] [HQ2 H2]]]]] X Y Z; split; intro HXYZ.
- apply (ang_cong_ang a2 A B C); [exact HQ2|exact H2|].
  apply (ang_conga a1); assumption.
- apply (ang_cong_ang a1 A B C); [exact HQ1|exact H1|].
  apply (ang_conga a2); assumption.
Qed.

Lemma all_eqa : forall A B C a1 a2, Ang A B C a1 -> Ang A B C a2 -> EqA a1 a2.
Proof.
intros A B C a1 a2 H1 H2.
apply ex_eqa; exists A, B, C; split; assumption.
Qed.

Lemma is_ang_distinct : forall A B C a, Ang A B C a -> A <> B /\ C <> B.
Proof.
intros A B C a [[D [E [F [_ [_ HE]]]]] H].
apply HE in H; destruct (conga_distinct D E F A B C H) as [_ [_ [_ [HAB HCB]]]].
split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma null_ang : forall A B C D a1 a2,
  Ang A B A a1 -> Ang C D C a2 -> EqA a1 a2.
Proof.
intros A B C D a1 a2 H1 H2.
destruct (is_ang_distinct A B A a1 H1) as [HAB _].
destruct (is_ang_distinct C D C a2 H2) as [HCD _].
apply (all_eqa A B A); [exact H1|].
apply (is_ang_conga_is_ang C D C); [exact H2|].
apply l11_21_b; apply out_trivial; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma flat_ang : forall A B C A' B' C' a1 a2,
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  Ang A B C a1 -> Ang A' B' C' a2 -> EqA a1 a2.
Proof.
intros A B C A' B' C' a1 a2 HB1 HB2 H1 H2.
destruct (is_ang_distinct A B C a1 H1) as [HAB HCB].
destruct (is_ang_distinct A' B' C' a2 H2) as [HA'B' HC'B'].
apply (all_eqa A B C); [exact H1|].
apply (is_ang_conga_is_ang A' B' C'); [exact H2|].
apply conga_line; auto.
Qed.

Lemma ang_distinct : forall a A B C, Q_CongA a -> a A B C -> A <> B /\ C <> B.
Proof.
intros a A B C HQ H.
apply (is_ang_distinct _ _ _ a); split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma ex_ang : forall A B C,
  B <> A -> B <> C -> exists a, Q_CongA a /\ a A B C.
Proof.
intros A B C HBA HBC.
apply ang_exists; auto.
Qed.

Lemma anga_exists : forall A B C,
  A <> B -> C <> B -> acute A B C -> exists a, Q_CongA_Acute a /\ a A B C.
Proof.
intros A B C HAB HCB HAc; exists (fun D E F => congruentAngles A B C D E F).
split; [exists A, B, C; split; [exact HAc|tauto]|apply conga_refl; auto].
Qed.

Lemma anga_is_ang : forall a, Q_CongA_Acute a -> Q_CongA a.
Proof.
intros a [A [B [C [HAc HE]]]].
destruct (acute_distincts A B C HAc) as [HAB HCB].
exists A, B, C; split; [exact HAB|split; [exact HCB|exact HE]].
Qed.

Lemma ex_points_anga : forall a, Q_CongA_Acute a -> exists A B C, a A B C.
Proof.
intros a HA.
apply ex_points_ang, anga_is_ang, HA.
Qed.

Lemma anga_conga : forall a A B C A' B' C',
  Q_CongA_Acute a -> a A B C -> a A' B' C' -> congruentAngles A B C A' B' C'.
Proof.
intros a A B C A' B' C' HA H1 H2.
apply (ang_conga a); [apply anga_is_ang, HA|assumption|assumption].
Qed.

Lemma is_anga_to_is_ang : forall A B C a, Ang_Acute A B C a -> Ang A B C a.
Proof.
intros A B C a [HA H].
split; [apply anga_is_ang, HA|exact H].
Qed.

Lemma is_anga_conga : forall A B C A' B' C' a,
  Ang_Acute A B C a -> Ang_Acute A' B' C' a -> congruentAngles A B C A' B' C'.
Proof.
intros A B C A' B' C' a [HA H1] [_ H2].
apply (anga_conga a); assumption.
Qed.

Lemma is_anga_conga_is_anga : forall A B C A' B' C' a,
  Ang_Acute A B C a -> congruentAngles A B C A' B' C' -> Ang_Acute A' B' C' a.
Proof.
intros A B C A' B' C' a [HA H1] HC.
split; [exact HA|].
apply (ang_cong_ang a A B C); [apply anga_is_ang, HA|exact H1|exact HC].
Qed.

(* Unused in GeoCoq. *)
Lemma not_conga_is_anga : forall A B C A' B' C' a,
  ~ congruentAngles A B C A' B' C' -> Ang_Acute A B C a -> ~ a A' B' C'.
Proof.
intros A B C A' B' C' a HNC [HA H1] H2.
apply HNC, (anga_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_cong_is_anga1 : forall A B C A' B' C' a,
  ~ congruentAngles A B C A' B' C' -> Ang_Acute A B C a ->
  ~ Ang_Acute A' B' C' a.
Proof.
intros A B C A' B' C' a HNC [HA H1] [_ H2].
apply HNC, (anga_conga a); assumption.
Qed.

Lemma ex_eqaa : forall a1 a2,
  (exists A B C, Ang_Acute A B C a1 /\ Ang_Acute A B C a2) -> EqA a1 a2.
Proof.
intros a1 a2 [A [B [C [H1 H2]]]].
apply ex_eqa; exists A, B, C; split; apply is_anga_to_is_ang; assumption.
Qed.

Lemma all_eqaa : forall A B C a1 a2,
  Ang_Acute A B C a1 -> Ang_Acute A B C a2 -> EqA a1 a2.
Proof.
intros A B C a1 a2 H1 H2.
apply ex_eqaa; exists A, B, C; split; assumption.
Qed.

Lemma is_anga_distinct : forall A B C a, Ang_Acute A B C a -> A <> B /\ C <> B.
Proof.
intros A B C a H.
apply (is_ang_distinct A B C a), is_anga_to_is_ang, H.
Qed.

Global Instance eqA_equivalence : Equivalence EqA.
Proof.
split.
- intros a X Y Z; tauto.
- intros a b HE X Y Z; symmetry; apply HE.
- intros a b c HE1 HE2 X Y Z; rewrite (HE1 X Y Z); apply HE2.
Qed.

Lemma null_anga : forall A B C D a1 a2,
  Ang_Acute A B A a1 -> Ang_Acute C D C a2 -> EqA a1 a2.
Proof.
intros A B C D a1 a2 H1 H2.
destruct (is_anga_distinct A B A a1 H1) as [HAB _].
destruct (is_anga_distinct C D C a2 H2) as [HCD _].
apply (all_eqaa A B A); [exact H1|].
apply (is_anga_conga_is_anga C D C); [exact H2|].
apply l11_21_b; apply out_trivial; assumption.
Qed.

Lemma anga_distinct : forall a A B C,
  Q_CongA_Acute a -> a A B C -> A <> B /\ C <> B.
Proof.
intros a A B C HA H.
apply (is_anga_distinct _ _ _ a); split; assumption.
Qed.

Lemma out_is_len_eq : forall A B C l,
  onRay A B C -> Len A B l -> Len A C l -> B = C.
Proof.
intros A B C l HO HL1 HL2.
assert (HC : congruent A B A C) by (apply (is_len_cong _ _ _ _ l); assumption).
assert (HAC : A <> C) by (destruct HO as [_ [HCA _]]; auto).
apply (l6_11_uniqueness A A C C); Cong.
apply out_trivial; auto.
Qed.

(* Unused in GeoCoq. *)
Lemma out_len_eq : forall A B C l,
  Q_Cong l -> onRay A B C -> l A B -> l A C -> B = C.
Proof.
intros A B C l HQ HO H1 H2.
apply (out_is_len_eq A _ _ l); [exact HO|split; assumption|split; assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma ex_anga : forall A B C,
  acute A B C -> exists a, Q_CongA_Acute a /\ a A B C.
Proof.
intros A B C HAc.
destruct (acute_distincts A B C HAc) as [HAB HCB].
apply anga_exists; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_null_ang_ang : forall a, Q_CongA_nNull a -> Q_CongA a.
Proof.
intros a [HQ _]; exact HQ.
Qed.

(* Unused in GeoCoq. *)
Lemma not_null_ang_def_equiv : forall a,
  Q_CongA_nNull a <->
  (Q_CongA a /\ exists A B C, a A B C /\ ~ onRay B A C).
Proof.
intro a; split.
- intros [HQ HN]; split; [exact HQ|].
  destruct (ex_points_ang a HQ) as [A [B [C H]]].
  exists A, B, C; split; [exact H|apply HN, H].
- intros [HQ [A [B [C [H HNO]]]]]; split; [exact HQ|].
  intros A' B' C' H' HO; apply HNO, (l11_21_a A' B' C'); [exact HO|].
  apply (ang_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma not_flat_ang_def_equiv : forall a,
  Q_CongA_nFlat a <->
  (Q_CongA a /\ exists A B C, a A B C /\ ~ betweenNonStrict A B C).
Proof.
intro a; split.
- intros [HQ HN]; split; [exact HQ|].
  destruct (ex_points_ang a HQ) as [A [B [C H]]].
  exists A, B, C; split; [exact H|apply HN, H].
- intros [HQ [A [B [C [H HNB]]]]]; split; [exact HQ|].
  intros A' B' C' H' HB; apply HNB, (bet_conga__bet A' B' C'); [exact HB|].
  apply (ang_conga a); assumption.
Qed.

Lemma ang_const : forall a A B, Q_CongA a -> A <> B -> exists C, a A B C.
Proof.
intros a A B [A0 [B0 [C0 [HA0 [HC0 HE]]]]] HAB.
destruct (not_col_exists A B HAB) as [P HP].
destruct (eq_dec_points A0 C0) as [|HAC0].
- subst C0; exists A; apply HE, l11_21_b; apply out_trivial; auto.
- destruct (angle_construction_2 A0 B0 C0 A B P) as [C [HC _]]; [auto..|].
  exists C; apply HE, HC.
Qed.

(* Unused in GeoCoq. *)
Lemma ang_sym : forall a A B C, Q_CongA a -> a A B C -> a C B A.
Proof.
intros a A B C [A0 [B0 [C0 [_ [_ HE]]]]] H.
apply HE, conga_right_comm, HE, H.
Qed.

Lemma ang_not_null_lg : forall a l A B C,
  Q_CongA a -> Q_Cong l -> a A B C -> l A B -> ~ Q_Cong_Null l.
Proof.
intros a l A B C HQ HL H HAB [_ [P HP]].
destruct (ang_distinct a A B C HQ H) as [HAB' _].
apply HAB', (cong_identity _ _ P), (lg_cong l); assumption.
Qed.

Lemma anga_sym : forall a A B C, Q_CongA_Acute a -> a A B C -> a C B A.
Proof.
intros a A B C [A0 [B0 [C0 [_ HE]]]] H.
apply HE, conga_right_comm, HE, H.
Qed.

(* Unused in GeoCoq. *)
Lemma anga_not_null_lg : forall a l A B C,
  Q_CongA_Acute a -> Q_Cong l -> a A B C -> l A B -> ~ Q_Cong_Null l.
Proof.
intros a l A B C HA HL H HAB.
apply (ang_not_null_lg a l A B C); [apply anga_is_ang, HA|assumption..].
Qed.

Lemma ang_const_o : forall a A B P,
  ~ collinear A B P -> Q_CongA a -> Q_CongA_nNull a -> Q_CongA_nFlat a ->
  exists C, a A B C /\ sameSide A B C P.
Proof.
intros a A B P HNC HQ [_ HNN] [_ HNF].
destruct HQ as [A0 [B0 [C0 [HA0 [HC0 HE]]]]].
assert (H0 : a A0 B0 C0) by (apply HE, conga_refl; auto).
assert (HAC0 : A0 <> C0)
  by (intro; subst C0; apply (HNN A0 B0 A0 H0), out_trivial; auto).
assert (HAB : A <> B) by (intro; subst; apply HNC; Col).
destruct (angle_construction_2 A0 B0 C0 A B P) as [C [HC [HOS|HCol]]];
[auto..| |].
- exists C; split; [apply HE, HC|exact HOS].
- exfalso; assert (H1 : a A B C) by (apply HE, HC).
  destruct (or_bet_out A B C) as [HB|[HO|HNC']];
  [apply (HNF A B C H1), HB|apply (HNN A B C H1), HO|apply HNC', HCol].
Qed.

Lemma anga_const : forall a A B, Q_CongA_Acute a -> A <> B -> exists C, a A B C.
Proof.
intros a A B HA HAB.
apply ang_const; [apply anga_is_ang, HA|exact HAB].
Qed.

(* Unused in GeoCoq. *)
Lemma null_anga_null_anga' : forall a,
  Q_CongA_Null_Acute a <-> is_null_anga' a.
Proof.
intro a; split.
- intros [HA HN]; split; [exact HA|].
  destruct (ex_points_anga a HA) as [A [B [C H]]].
  exists A, B, C; split; [exact H|apply HN, H].
- intros [HA [A [B [C [H HO]]]]]; split; [exact HA|].
  intros A' B' C' H'; apply (l11_21_a A B C); [exact HO|].
  apply (anga_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma is_null_anga_out : forall a A B C,
  Q_CongA_Acute a -> a A B C -> Q_CongA_Null_Acute a -> onRay B A C.
Proof.
intros a A B C HA H [_ HN].
apply HN, H.
Qed.

Lemma acute_not_bet : forall A B C, acute A B C -> ~ betweenNonStrict A B C.
Proof.
intros A B C HAc HB.
apply (not_bet_and_out A B C); split; [exact HB|].
apply acute_col__out; [Col|exact HAc].
Qed.

Lemma anga_acute : forall a A B C, Q_CongA_Acute a -> a A B C -> acute A B C.
Proof.
intros a A B C [A0 [B0 [C0 [HAc HE]]]] H.
apply (acute_conga__acute A0 B0 C0); [exact HAc|apply HE, H].
Qed.

Lemma not_null_not_col : forall a A B C,
  Q_CongA_Acute a -> ~ Q_CongA_Null_Acute a -> a A B C -> ~ collinear A B C.
Proof.
intros a A B C HA HN H HC.
apply HN; split; [exact HA|].
intros A' B' C' H'; apply (l11_21_a A B C).
- apply acute_col__out; [exact HC|apply (anga_acute a); assumption].
- apply (anga_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma is_null_ang_out : forall a A B C,
  Q_CongA a -> a A B C -> Q_CongA_Null a -> onRay B A C.
Proof.
intros a A B C HQ H [_ HN].
apply HN, H.
Qed.

(* Unused in GeoCoq. *)
Lemma out_null_ang : forall a A B C,
  Q_CongA a -> a A B C -> onRay B A C -> Q_CongA_Null a.
Proof.
intros a A B C HQ H HO.
split; [exact HQ|].
intros A' B' C' H'; apply (l11_21_a A B C); [exact HO|].
apply (ang_conga a); assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma bet_flat_ang : forall a A B C,
  Q_CongA a -> a A B C -> betweenNonStrict A B C -> Ang_Flat a.
Proof.
intros a A B C HQ H HB.
split; [exact HQ|].
intros A' B' C' H'; apply (bet_conga__bet A B C); [exact HB|].
apply (ang_conga a); assumption.
Qed.

Lemma out_null_anga : forall a A B C,
  Q_CongA_Acute a -> a A B C -> onRay B A C -> Q_CongA_Null_Acute a.
Proof.
intros a A B C HA H HO.
split; [exact HA|].
intros A' B' C' H'; apply (l11_21_a A B C); [exact HO|].
apply (anga_conga a); assumption.
Qed.

Lemma anga_not_flat : forall a, Q_CongA_Acute a -> Q_CongA_nFlat a.
Proof.
intros a HA.
split; [apply anga_is_ang, HA|].
intros A B C H; apply acute_not_bet, (anga_acute a); assumption.
Qed.

Lemma anga_const_o : forall a A B P,
  ~ collinear A B P -> ~ Q_CongA_Null_Acute a -> Q_CongA_Acute a ->
  exists C, a A B C /\ sameSide A B C P.
Proof.
intros a A B P HNC HN HA.
apply ang_const_o; [exact HNC|apply anga_is_ang, HA| |apply anga_not_flat, HA].
split; [apply anga_is_ang, HA|].
intros A' B' C' H' HO; apply HN, (out_null_anga a A' B' C'); assumption.
Qed.

Lemma anga_conga_anga : forall a A B C A' B' C',
  Q_CongA_Acute a -> a A B C -> congruentAngles A B C A' B' C' -> a A' B' C'.
Proof.
intros a A B C A' B' C' [A0 [B0 [C0 [_ HE]]]] H HC.
apply HE, (conga_trans _ _ _ A B C); [apply HE, H|exact HC].
Qed.

Lemma anga_out_anga : forall a A B C A' C',
  Q_CongA_Acute a -> a A B C -> onRay B A A' -> onRay B C C' -> a A' B C'.
Proof.
intros a A B C A' C' HA H HO1 HO2.
apply (anga_conga_anga a A B C); [exact HA|exact H|].
apply out2__conga; apply l6_6; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma out_out_anga : forall a A B C A' B' C',
  Q_CongA_Acute a -> onRay B A C -> onRay B' A' C' -> a A B C -> a A' B' C'.
Proof.
intros a A B C A' B' C' HA HO1 HO2 H.
apply (anga_conga_anga a A B C); [exact HA|exact H|].
apply l11_21_b; assumption.
Qed.

Lemma is_null_all : forall a A B, A <> B -> Q_CongA_Null_Acute a -> a A B A.
Proof.
intros a A B HAB [HA HN].
destruct HA as [A0 [B0 [C0 [HAc HE]]]].
destruct (acute_distincts A0 B0 C0 HAc) as [HA0 HC0].
assert (H0 : a A0 B0 C0) by (apply HE, conga_refl; auto).
apply HE, l11_21_b; [apply HN, H0|apply out_trivial; auto].
Qed.

Lemma anga_col_null : forall a A B C,
  Q_CongA_Acute a -> a A B C -> collinear A B C ->
  onRay B A C /\ Q_CongA_Null_Acute a.
Proof.
intros a A B C HA H HC.
assert (HO : onRay B A C)
  by (apply acute_col__out; [exact HC|apply (anga_acute a); assumption]).
split; [exact HO|apply (out_null_anga a A B C); assumption].
Qed.

(* Unused in GeoCoq. *)
Lemma anga_col_out : forall a A B C,
  Q_CongA_Acute a -> a A B C -> collinear A B C -> onRay B A C.
Proof.
intros a A B C HA H HC.
destruct (anga_col_null a A B C HA H HC) as [HO _]; exact HO.
Qed.

Lemma ang_not_lg_null : forall a la lc A B C,
  Q_Cong la -> Q_Cong lc -> Q_CongA a -> la A B -> lc C B -> a A B C ->
  ~ Q_Cong_Null la /\ ~ Q_Cong_Null lc.
Proof.
intros a la lc A B C HQa HQc HQ H1 H2 H.
destruct (ang_distinct a A B C HQ H) as [HAB HCB].
split; intros [_ [P HP]].
- apply HAB, (cong_identity _ _ P), (lg_cong la); assumption.
- apply HCB, (cong_identity _ _ P), (lg_cong lc); assumption.
Qed.

Lemma anga_not_lg_null : forall a la lc A B C,
  Q_Cong la -> Q_Cong lc -> Q_CongA_Acute a -> la A B -> lc C B -> a A B C ->
  ~ Q_Cong_Null la /\ ~ Q_Cong_Null lc.
Proof.
intros a la lc A B C HQa HQc HA H1 H2 H.
apply (ang_not_lg_null a la lc A B C); [..|apply anga_is_ang, HA| | |];
assumption.
Qed.

Lemma eqA_preserves_ang : forall a b, Q_CongA a -> EqA a b -> Q_CongA b.
Proof.
intros a b [A [B [C [HAB [HCB HE]]]]] HEq.
exists A, B, C; split; [exact HAB|split; [exact HCB|]].
intros X Y Z; rewrite HE; apply HEq.
Qed.

Lemma eqA_preserves_anga : forall a b,
  Q_CongA_Acute a -> Q_CongA b -> EqA a b -> Q_CongA_Acute b.
Proof.
intros a b [A [B [C [HAc HE]]]] _ HEq.
exists A, B, C; split; [exact HAc|].
intros X Y Z; rewrite HE; apply HEq.
Qed.

End Angles.

Ltac ang_instance a A B C HABC :=
  match goal with
  | HQ : Q_CongA a |- _ => destruct (ex_points_ang a HQ) as [A [B [C HABC]]]
  end.

Ltac anga_instance a A B C HABC :=
  match goal with
  | HQ : Q_CongA_Acute a |- _ =>
      destruct (ex_points_anga a HQ) as [A [B [C HABC]]]
  end.

Ltac anga_instance1 a A B C HABC :=
  match goal with
  | HQ : Q_CongA_Acute a, HAB : A <> B |- _ =>
      destruct (anga_const a A B HQ HAB) as [C HABC]
  end.