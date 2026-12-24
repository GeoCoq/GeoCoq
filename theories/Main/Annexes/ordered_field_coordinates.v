(** * The order of the field F of [coordinates_with_functions.v]

    [PosF x] means that x is positive.  We prove that F is an ordered
    field (positive elements are closed under sum and product, and exactly
    one of x = 0, x > 0, -x > 0 holds), and we relate [PosF] to the order
    [LeF] of [coordinates_with_functions.v]. *)

Require Import GeoCoq.Main.Annexes.coordinates_with_functions.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section Order.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GeometricRingO : ringF.
Add Field GeometricFieldO : fieldF.

Definition PosF (x : F) := exists P, ValF x P /\ Ps O coordinates_with_functions.E P.

Definition NonnegF (x : F) := x =F= 0 \/ PosF x.

(** ** The axioms of an ordered field *)

Global Instance posF_morphism : Proper (EqF ==> iff) PosF.
Proof.
intros x y Hxy; split; intros [P [HP HPs]]; exists P; split; auto;
  apply Hxy; assumption.
Qed.

Global Instance nonnegF_morphism : Proper (EqF ==> iff) NonnegF.
Proof. intros x y Hxy; unfold NonnegF; rewrite Hxy; reflexivity. Qed.

Lemma posF_neq0 : forall x, PosF x -> ~ x =F= 0.
Proof.
intros x [P [HP HPs]] Hx.
apply Hx in HP.
assert (HPO : P = O) by (apply (valF_unique OF); [exact HP|apply val_O]).
subst P; apply (O_not_positive O coordinates_with_functions.E), HPs.
Qed.

Lemma posF_add : forall x y, PosF x -> PosF y -> PosF (x + y).
Proof.
intros x y [P [HP HPs]] [Q [HQ HQs]].
destruct (sumE P Q (valF_col x P HP) (valF_col y Q HQ)) as [R HR].
exists R; split; [apply (val_add x y P Q R HP HQ), HR|].
apply (sum_pos_pos O coordinates_with_functions.E E' P Q R); assumption.
Qed.

Lemma posF_mul : forall x y, PosF x -> PosF y -> PosF (x * y).
Proof.
intros x y [P [HP HPs]] [Q [HQ HQs]].
destruct (prodE P Q (valF_col x P HP) (valF_col y Q HQ)) as [R HR].
exists R; split; [apply (val_mul x y P Q R HP HQ), HR|].
apply (prod_pos_pos O coordinates_with_functions.E E' P Q R); assumption.
Qed.

Lemma posF_trichotomy : forall x, x =F= 0 \/ PosF x \/ PosF (- x).
Proof.
intro x.
destruct (valF_ex x) as [P [HCol HP]].
destruct (oppE P HCol) as [MP HMP].
destruct (pos_null_neg O coordinates_with_functions.E E' P MP HMP) as [HPs|[HPO|HMPs]].
- right; left; exists P; split; assumption.
- left; subst P; apply (eqF_val _ _ O); [assumption|apply val_O].
- right; right; exists MP; split; [apply (val_opp x P MP HP), HMP|assumption].
Qed.

Lemma posF_one : PosF 1.
Proof. exists coordinates_with_functions.E; split; [apply val_one|apply Ps_One]. Qed.

(** ** Consequences *)

Lemma posF_asym : forall x, PosF x -> ~ PosF (- x).
Proof.
intros x Hx Hmx.
apply (posF_neq0 (x + - x)); [apply posF_add; assumption|ring].
Qed.

Lemma posF_opp_opp : forall x, PosF (- - x) -> PosF x.
Proof. intros x H; setoid_replace x with (- - x) by ring; exact H. Qed.

Lemma posF_square : forall x, ~ x =F= 0 -> PosF (x * x).
Proof.
intros x Hx.
destruct (posF_trichotomy x) as [|[H|H]]; [contradiction| |].
- apply posF_mul; assumption.
- setoid_replace (x * x) with (- x * - x) by ring; apply posF_mul; assumption.
Qed.

Lemma nonnegF_square : forall x, NonnegF (x * x).
Proof.
intro x; destruct (eq_dec_F x 0) as [Hx|Hx];
  [left; rewrite Hx; ring|right; apply posF_square, Hx].
Qed.

Lemma posF_nonneg_add : forall x y, PosF x -> NonnegF y -> PosF (x + y).
Proof.
intros x y Hx [Hy|Hy]; [rewrite Hy; setoid_replace (x + 0) with x by ring; exact Hx|].
apply posF_add; assumption.
Qed.

Lemma nonnegF_add : forall x y, NonnegF x -> NonnegF y -> NonnegF (x + y).
Proof.
intros x y [Hx|Hx] Hy.
- rewrite Hx; setoid_replace (0 + y) with y by ring; exact Hy.
- right; apply posF_nonneg_add; assumption.
Qed.

Lemma nonnegF_mul : forall x y, NonnegF x -> NonnegF y -> NonnegF (x * y).
Proof.
intros x y [Hx|Hx] [Hy|Hy];
  try (left; first [rewrite Hx|rewrite Hy]; ring).
right; apply posF_mul; assumption.
Qed.

(** A sum of two squares is null only if both are null. *)
Lemma sum_squares_pos : forall x y, ~ x * x + y * y =F= 0 -> PosF (x * x + y * y).
Proof.
intros x y H.
destruct (eq_dec_F x 0) as [Hx|Hx].
- assert (Hy : ~ y =F= 0) by (intro Hy; apply H; rewrite Hx, Hy; ring).
  setoid_replace (x * x + y * y) with (y * y + x * x) by ring.
  apply posF_nonneg_add; [apply posF_square, Hy|apply nonnegF_square].
- apply posF_nonneg_add; [apply posF_square, Hx|apply nonnegF_square].
Qed.

Lemma sum_squares_null : forall x y, x * x + y * y =F= 0 -> x =F= 0 /\ y =F= 0.
Proof.
intros x y H.
destruct (eq_dec_F x 0) as [Hx|Hx].
- split; [exact Hx|].
  destruct (eq_dec_F y 0) as [Hy|Hy]; [exact Hy|exfalso].
  apply (posF_neq0 (x * x + y * y)); [|exact H].
  setoid_replace (x * x + y * y) with (y * y + x * x) by ring.
  apply posF_nonneg_add; [apply posF_square, Hy|apply nonnegF_square].
- exfalso; apply (posF_neq0 (x * x + y * y)); [|exact H].
  apply posF_nonneg_add; [apply posF_square, Hx|apply nonnegF_square].
Qed.

Lemma posF_inv : forall x, PosF x -> PosF (1 / x).
Proof.
intros x Hx.
assert (Hx0 := posF_neq0 x Hx).
assert (H1 : x * (1 / x) =F= 1) by (field; exact Hx0).
destruct (posF_trichotomy (1 / x)) as [H|[H|H]]; [| exact H|].
- exfalso; apply (posF_neq0 OneF posF_one); rewrite <- H1, H; ring.
- exfalso; apply (posF_asym OneF posF_one).
  setoid_replace (- OneF) with (x * - (1 / x)) by (field; exact Hx0).
  apply posF_mul; assumption.
Qed.

(** The sign of a product. *)
Lemma posF_mul_cases : forall x y, PosF (x * y) ->
  (PosF x /\ PosF y) \/ (PosF (- x) /\ PosF (- y)).
Proof.
intros x y H.
destruct (posF_trichotomy x) as [Hx|[Hx|Hx]];
  [exfalso; apply (posF_neq0 _ H); rewrite Hx; ring| |];
destruct (posF_trichotomy y) as [Hy|[Hy|Hy]];
  try (exfalso; apply (posF_neq0 _ H); rewrite Hy; ring); auto;
  exfalso; apply (posF_asym _ H).
- setoid_replace (- (x * y)) with (x * - y) by ring; apply posF_mul; assumption.
- setoid_replace (- (x * y)) with (- x * y) by ring; apply posF_mul; assumption.
Qed.

Lemma posF_mul_neg : forall x y, PosF x -> PosF (- y) -> PosF (- (x * y)).
Proof.
intros x y Hx Hy; setoid_replace (- (x * y)) with (x * - y) by ring;
  apply posF_mul; assumption.
Qed.

Lemma posF_neg_neg : forall x y, PosF (- x) -> PosF (- y) -> PosF (x * y).
Proof.
intros x y Hx Hy; setoid_replace (x * y) with (- x * - y) by ring;
  apply posF_mul; assumption.
Qed.

(** ** The order [LeF] *)

Lemma leF_posF : forall x y, LeF x y <-> x =F= y \/ PosF (y - x).
Proof.
intros x y; split.
- intros [P [Q [HP [HQ [[D [HD HDs]]|HPQ]]]]].
  + right; exists D; split; [apply (val_sub y x Q P D HQ HP), HD|exact HDs].
  + left; subst Q; apply (eqF_val _ _ P); assumption.
- intros [Hxy|[D [HD HDs]]].
  + destruct (valF_ex x) as [P [_ HP]]; exists P, P; split; [exact HP|].
    split; [apply Hxy, HP|right; reflexivity].
  + destruct (valF_ex x) as [P [_ HP]]; destruct (valF_ex y) as [Q [_ HQ]].
    exists P, Q; split; [exact HP|split; [exact HQ|left]].
    exists D; split; [apply (val_sub y x Q P D HQ HP), HD|exact HDs].
Qed.

(** ** Square roots and norms *)

Lemma sqrt_unique : forall x y, NonnegF x -> NonnegF y -> x * x =F= y * y -> x =F= y.
Proof.
intros x y Hx Hy H.
assert (H' : (x + y) * (x - y) =F= 0) by (setoid_replace ((x + y) * (x - y)) with (x * x - y * y) by ring;
  rewrite H; ring).
destruct (Fmult_integral _ _ H') as [Hs|Hd]; [|apply subF__eq0, Hd].
destruct Hx as [Hx|Hx]; destruct Hy as [Hy|Hy].
- rewrite Hx, Hy; reflexivity.
- exfalso; apply (posF_neq0 _ Hy); rewrite <- Hs, Hx; ring.
- exfalso; apply (posF_neq0 _ Hx); rewrite <- Hs, Hy; ring.
- exfalso; apply (posF_neq0 _ (posF_add _ _ Hx Hy)), Hs.
Qed.

Lemma pythF_nonneg : forall x y, NonnegF (PythF x y).
Proof.
intros x y.
destruct (valF_ex x) as [A [_ HA]]; destruct (valF_ex y) as [B [_ HB]].
destruct (valF_ex (PythF x y)) as [C [_ HC]].
destruct (proj1 (val_pyth x y A B C HA HB) HC) as [_ [HPs|HCO]].
- right; exists C; split; assumption.
- left; subst C; apply (eqF_val _ _ O); [exact HC|apply val_O].
Qed.

Lemma pythF_pos : forall x y, ~ x * x + y * y =F= 0 -> PosF (PythF x y).
Proof.
intros x y H; destruct (pythF_nonneg x y) as [H0|H0]; [exfalso|exact H0].
apply H; rewrite <- PythFOk, H0; ring.
Qed.

Lemma pythF_sq : forall x y, PythF x y * PythF x y =F= x * x + y * y.
Proof. intros; apply PythFOk. Qed.

End Order.
