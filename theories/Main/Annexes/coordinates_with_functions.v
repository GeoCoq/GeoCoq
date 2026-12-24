From Stdlib Require Import Ring.
From Stdlib Require Import Field.
From Stdlib Require Import Nsatz.
From Stdlib Require Import Rtauto.
Require Export GeoCoq.Main.Tarski_dev.Ch16_coordinates.
Require Import GeoCoq.Main.Annexes.pyth_rel.
Require Import GeoCoq.Main.Annexes.midpoint_theorems.

Ltac cnf2 f :=
  match f with
   | ?A \/ (?B /\ ?C) =>
     let c1 := cnf2 (A\/B) in
     let c2 := cnf2 (A\/C) in constr:(c1/\c2)
   | (?B /\ ?C) \/ ?A =>
     let c1 := cnf2 (B\/A) in
     let c2 := cnf2 (C\/A) in constr:(c1/\c2)
   | (?A \/ ?B) \/ ?C =>
     let c1 := cnf2 (B\/C) in cnf2 (A \/ c1)
   | _ => f
  end
with cnf f :=
  match f with
   | ?A \/ ?B =>
     let c1 := cnf A in
       let c2 := cnf B in
         cnf2 (c1 \/ c2)
   | ?A /\ ?B =>
     let c1 := cnf A in
       let c2 := cnf B in
         constr:(c1 /\ c2)
   | _ => f
  end.

Ltac scnf :=
  match goal with
    | |- ?f => let c := cnf f in
      assert c; [repeat split|]
  end.

Section T17.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Definition O := PA.
Definition E := PB.
Definition E' := PC.

Lemma ncolOEE' : ~ collinear O E E'.
Proof.
exact lower_dim.
Qed.

Lemma OE_diff : O <> E.
Proof.
intro HOE; apply ncolOEE'; rewrite HOE; Col.
Qed.

Lemma sum_col : forall A B C, Sum O E E' A B C -> collinear O E C.
Proof.
intros A B C [[_ [_ [_ HCol]]] _]; assumption.
Qed.

Lemma prod_col : forall A B C, Prod O E E' A B C -> collinear O E C.
Proof.
intros A B C [[_ [_ [_ HCol]]] _]; assumption.
Qed.

Lemma diff_col : forall A B C, Diff O E E' A B C -> collinear O E C.
Proof.
intros A B C [MB [_ HSum]]; apply sum_col with A MB, HSum.
Qed.

Lemma opp_col : forall A B, Opp O E E' A B -> collinear O E B.
Proof.
intros A B [[_ [HCol _]] _]; assumption.
Qed.

Lemma opp_pythrel : forall O E E' A B C C',
  Opp O E E' C C' -> PythRel O E E' A B C -> PythRel O E E' A B C'.
Proof.
intros O0 E0 E'0 A B C C' HOpp [[HNC [HA [HB _]]] HPyth].
split; [repeat split; [assumption..|destruct HOpp as [[_ [? _]] _]; Col]|].
destruct HPyth as [[HB0 [HAC|HAC]]|[B' [HPerp [HCong1 HCong2]]]].
- left; split; [assumption|subst C; right; assumption].
- left; split; [assumption|left].
  apply (opp_uniqueness O0 E0 E'0 HNC C); [apply opp_comm|]; assumption.
- right; exists B'; split; [assumption|split; [assumption|]].
  destruct (opp_midpoint O0 E0 E'0 C C' HOpp) as [_ HCong].
  apply cong_transitivity with O0 C; Cong.
Qed.

(* Unused in GeoCoq. *)
Lemma pythrel_null : forall O E E' A B,
  PythRel O E E' A B O -> A = O /\ B = O.
Proof.
intros O0 E0 E'0 A B [[HNC [HA [HB _]]] HPyth].
destruct HPyth as [[HB0 [HA0|HOpp]]|[B' [HPerp [HCong1 HCong2]]]].
- split; auto.
- split; [|auto].
  apply (opp0_uniqueness O0 E0 E'0 HNC), opp_comm; assumption.
- exfalso.
  assert (HB'A : A = B') by (apply (cong_reverse_identity O0), HCong2).
  assert (HOE : O0 <> E0) by (intro; subst; apply HNC; Col).
  subst B'; apply (perp_not_col O0 A B); [Perp|ColR].
Qed.

Lemma pythrelOO : forall O E E' C, PythRel O E E' O O C -> C = O.
Proof.
intros O0 E0 E'0 C [[HNC _] HPyth].
destruct HPyth as [[_ [HC|HOpp]]|[B' [HPerp _]]];
  [auto|apply (opp0_uniqueness O0 E0 E'0 HNC), HOpp|].
destruct (perp_distinct O0 B' O0 O0 HPerp) as [_ HOO].
exfalso; apply HOO; reflexivity.
Qed.

(* Unused in GeoCoq. *)
Lemma pythrel_not_null : forall O E E' A B C,
  C <> O -> PythRel O E E' A B C -> A <> O \/ B <> O.
Proof.
intros O0 E0 E'0 A B C HC HPyth.
destruct (eq_dec_points A O0) as [|HA]; [subst A|left; assumption].
right; intro; subst B; apply HC, (pythrelOO O0 E0 E'0), HPyth.
Qed.

Definition PythP A B C := PythRel O E E' A B C /\ (Ps O E C \/ C = O).

Lemma pythP_exists : forall A B,
  collinear O E A -> collinear O E B -> exists C, PythP A B C.
Proof.
intros A B HA HB.
destruct (PythRel_exists O E E' ncolOEE' A B HA HB) as [C HC].
assert (HColC : collinear O E C) by (destruct HC as [[_ [_ [_ ?]]] _]; Col).
destruct (sign_dec O E C HColC OE_diff) as [HCO|[HPs|HNg]].
- exists C; split; [assumption|right; assumption].
- exists C; split; [assumption|left; assumption].
- destruct (opp_exists O E E' ncolOEE' C HColC) as [C' HC'].
  exists C'; split; [apply (opp_pythrel O E E' A B C); assumption|left].
  apply (opp_neg_pos O E E' C); assumption.
Qed.

Lemma pythP_uniqueness : forall A B C1 C2,
  PythP A B C1 -> PythP A B C2 -> C1 = C2.
Proof.
intros A B C1 C2 [HC1 HOr1] [HC2 HOr2].
destruct HOr1 as [HPs1|HC1O]; [destruct HOr2 as [HPs2|HC2O]|].
- apply (PythRel_uniqueness O E E' A B); [..|left; split]; assumption.
- symmetry; apply (PythRel_uniqueness O E E' A B); [..|right]; assumption.
- apply (PythRel_uniqueness O E E' A B); [..|right]; assumption.
Qed.

Lemma pythP_col : forall A B C, PythP A B C -> collinear O E C.
Proof.
intros A B C [_ [HPs|HC]]; [apply Ps_Col, HPs|subst; Col].
Qed.

(** One needs to define a predicate for which MA is uniquely defined. *)
Definition inv O E E' A MA :=
  (A <> O /\ Prod O E E' MA A E) \/ (A = O /\ MA = O).

Lemma inv_exists_with_notation : forall A,
  collinear O E A -> exists B, inv O E E' A B.
Proof.
intros A HA.
destruct (eq_dec_points A O) as [|HAO]; [subst; exists O; right; auto|].
destruct (inv_exists O E E' A ncolOEE' HA HAO) as [IA HIA].
exists IA; left; split; assumption.
Qed.

Lemma inv_col : forall A B, inv O E E' A B -> collinear O E B.
Proof.
intros A B [[_ HProd]|[_ HB]]; [destruct HProd as [[_ [? _]] _]; Col|].
subst; Col.
Qed.

Lemma inv_uniqueness : forall A B1 B2,
  inv O E E' A B1 -> inv O E E' A B2 -> B1 = B2.
Proof.
intros A B1 B2 [[HAO HB1]|[HAO HB1]] [[HAO' HB2]|[HAO' HB2]];
  [|contradiction..|subst; reflexivity].
apply prod_uniquenessA with O E E' A E; assumption.
Qed.

Definition div O E E' A B C :=
  exists IB : Tpoint, inv O E E' B IB /\ Prod O E E' A IB C.

Lemma div_exists : forall A B,
  collinear O E A -> collinear O E B -> exists C, div O E E' A B C.
Proof.
intros A B HA HB.
destruct (inv_exists_with_notation B HB) as [IB HIB].
destruct (prod_exists O E E' ncolOEE' A IB) as [C HC];
  [assumption|apply inv_col with B, HIB|].
exists C, IB; split; assumption.
Qed.

Lemma div_uniqueness : forall A B C1 C2,
  div O E E' A B C1 -> div O E E' A B C2 -> C1 = C2.
Proof.
intros A B C1 C2 [IB [HIB HC1]] [IB' [HIB' HC2]].
rewrite <- (inv_uniqueness B IB IB' HIB HIB') in HC2.
apply prod_uniqueness with O E E' A IB; assumption.
Qed.

Lemma div_col : forall A B C, div O E E' A B C -> collinear O E C.
Proof.
intros A B C [IB [_ HC]]; apply prod_col with A IB, HC.
Qed.

End T17.

Section T18.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable orthonormal_grid : Cs O E SS U1 U2.

(** An element of the field is represented by the predicate "to be this
    point of the line O E", so that the operations are functions without
    [constructive_definite_description]. *)

Definition IsF (p : Tpoint -> Prop) :=
  exists P, collinear O E P /\ forall X, p X <-> X = P.

Definition F : Type := {p : Tpoint -> Prop | IsF p}.

Definition ValF (x : F) P := proj1_sig x P.

Lemma valF_ex : forall x, exists P, collinear O E P /\ ValF x P.
Proof.
intros [p [P [HP Hp]]]; exists P; split; [assumption|].
unfold ValF; simpl; apply Hp; reflexivity.
Qed.

Lemma valF_unique : forall x P Q, ValF x P -> ValF x Q -> P = Q.
Proof.
intros [p [R [HR Hp]]] P Q; unfold ValF; simpl; intros HP HQ.
rewrite (proj1 (Hp P) HP), (proj1 (Hp Q) HQ); reflexivity.
Qed.

Lemma valF_col : forall x P, ValF x P -> collinear O E P.
Proof.
intros x P HP; destruct (valF_ex x) as [Q [HQ HxQ]].
rewrite (valF_unique x P Q HP HxQ); assumption.
Qed.

Definition EqF (x y : F) := forall X, ValF x X <-> ValF y X.

Global Instance eqF_Equivalence : Equivalence EqF.
Proof.
split; unfold EqF; [intros x X; reflexivity|intros x y H X|].
- symmetry; apply H.
- intros x y z H1 H2 X; rewrite H1; apply H2.
Qed.

Lemma eqF_val : forall x y P, ValF x P -> ValF y P -> EqF x y.
Proof.
intros x y P HxP HyP X; split; intro HX.
- rewrite (valF_unique x X P HX HxP); assumption.
- rewrite (valF_unique y X P HX HyP); assumption.
Qed.

Lemma eqF_iff_val : forall x y P Q, ValF x P -> ValF y Q ->
  (EqF x y <-> P = Q).
Proof.
intros x y P Q HP HQ; split; intro H.
- apply (valF_unique y); [apply H|]; assumption.
- subst Q; apply (eqF_val _ _ P); assumption.
Qed.

Lemma eq_dec_F : forall A B, EqF A B \/ ~ EqF A B.
Proof.
intros A B; destruct (valF_ex A) as [P [_ HP]].
destruct (valF_ex B) as [Q [_ HQ]].
rewrite (eqF_iff_val A B P Q HP HQ); apply eq_dec_points.
Qed.

Lemma neg_and_eqF : forall A B C D,
  ~ (EqF A B /\ EqF C D) <-> ~ EqF A B \/ ~ EqF C D.
Proof.
intros A B C D; split; intro HNeg;
  destruct (eq_dec_F A B); destruct (eq_dec_F C D); tauto.
Qed.

Definition LeF (x y : F) :=
  exists P Q, ValF x P /\ ValF y Q /\ LeP O E E' P Q.

Instance leF_Antisymmetric : Antisymmetric F EqF LeF.
Proof.
intros x y [P [Q [HP [HQ HPQ]]]] [Q' [P' [HQ' [HP' HQP]]]].
rewrite (valF_unique x P' P HP' HP), (valF_unique y Q' Q HQ' HQ) in HQP.
apply (eqF_val _ _ P); [|rewrite (leP_asym O E E' P Q)]; assumption.
Qed.

Instance leF_Transitive : Transitive LeF.
Proof.
intros x y z [P [Q [HP [HQ HPQ]]]] [Q' [R [HQ' [HR HQR]]]].
rewrite (valF_unique y Q' Q HQ' HQ) in HQR.
exists P, R; split; [assumption|split; [assumption|]].
apply (leP_trans O E E' P Q R); assumption.
Qed.

Lemma sumE : forall A B, collinear O E A -> collinear O E B ->
  exists C, Sum O E E' A B C.
Proof. intros A B HA HB; apply sum_exists; try apply ncolOEE'; assumption. Qed.

Lemma prodE : forall A B, collinear O E A -> collinear O E B ->
  exists C, Prod O E E' A B C.
Proof. intros A B HA HB; apply prod_exists; try apply ncolOEE'; assumption. Qed.

Lemma diffE : forall A B, collinear O E A -> collinear O E B ->
  exists C, Diff O E E' A B C.
Proof. intros A B HA HB; apply diff_exists; try apply ncolOEE'; assumption. Qed.

Lemma oppE : forall A, collinear O E A -> exists B, Opp O E E' A B.
Proof. intros A HA; apply opp_exists; try apply ncolOEE'; assumption. Qed.

Lemma opp_unique : forall A B1 B2, Opp O E E' A B1 -> Opp O E E' A B2 ->
  B1 = B2.
Proof. intros A B1 B2; apply (opp_uniqueness O E E' ncolOEE' A). Qed.

Lemma isF_bin : forall (R : Tpoint -> Tpoint -> Tpoint -> Prop) x y,
  (forall A B, collinear O E A -> collinear O E B -> exists C, R A B C) ->
  (forall A B C1 C2, R A B C1 -> R A B C2 -> C1 = C2) ->
  (forall A B C, R A B C -> collinear O E C) ->
  IsF (fun C => exists A B, ValF x A /\ ValF y B /\ R A B C).
Proof.
intros R x y Hex Hun Hcol.
destruct (valF_ex x) as [A [HA HxA]]; destruct (valF_ex y) as [B [HB HyB]].
destruct (Hex A B HA HB) as [C HC].
exists C; split; [apply (Hcol A B C HC)|intro X; split].
- intros [A' [B' [HxA' [HyB' HX]]]].
  rewrite (valF_unique x A' A HxA' HxA), (valF_unique y B' B HyB' HyB) in HX.
  apply (Hun A B); assumption.
- intro; subst X; exists A, B; split; [assumption|split; assumption].
Qed.

Lemma isF_un : forall (R : Tpoint -> Tpoint -> Prop) x,
  (forall A, collinear O E A -> exists C, R A C) ->
  (forall A C1 C2, R A C1 -> R A C2 -> C1 = C2) ->
  (forall A C, R A C -> collinear O E C) ->
  IsF (fun C => exists A, ValF x A /\ R A C).
Proof.
intros R x Hex Hun Hcol.
destruct (valF_ex x) as [A [HA HxA]].
destruct (Hex A HA) as [C HC].
exists C; split; [apply (Hcol A C HC)|intro X; split].
- intros [A' [HxA' HX]].
  rewrite (valF_unique x A' A HxA' HxA) in HX; apply (Hun A); assumption.
- intro; subst X; exists A; split; assumption.
Qed.

Lemma val_bin : forall R x y H1 H2 H3 A B C, ValF x A -> ValF y B ->
  (ValF (exist IsF _ (isF_bin R x y H1 H2 H3)) C <-> R A B C).
Proof.
intros R x y H1 H2 H3 A B C HxA HyB; unfold ValF at 1; simpl; split.
- intros [A' [B' [HxA' [HyB' HC]]]].
  rewrite (valF_unique x A A' HxA HxA'), (valF_unique y B B' HyB HyB').
  assumption.
- intro HC; exists A, B; split; [assumption|split; assumption].
Qed.

Lemma val_un : forall R x H1 H2 H3 A C, ValF x A ->
  (ValF (exist IsF _ (isF_un R x H1 H2 H3)) C <-> R A C).
Proof.
intros R x H1 H2 H3 A C HxA; unfold ValF at 1; simpl; split.
- intros [A' [HxA' HC]]; rewrite (valF_unique x A A' HxA HxA'); assumption.
- intro HC; exists A; split; assumption.
Qed.

Lemma isF_bin_morph : forall R H1 H2 H3 x x' y y', EqF x x' -> EqF y y' ->
  EqF (exist IsF _ (isF_bin R x y H1 H2 H3))
      (exist IsF _ (isF_bin R x' y' H1 H2 H3)).
Proof.
intros R H1 H2 H3 x x' y y' Hx Hy.
destruct (valF_ex x) as [A [HA HxA]]; destruct (valF_ex y) as [B [HB HyB]].
destruct (H1 A B HA HB) as [C HC].
apply (eqF_val _ _ C).
- apply (val_bin R x y H1 H2 H3 A B C HxA HyB), HC.
- apply (val_bin R x' y' H1 H2 H3 A B C); [apply Hx|apply Hy|]; assumption.
Qed.

Lemma isF_un_morph : forall R H1 H2 H3 x x', EqF x x' ->
  EqF (exist IsF _ (isF_un R x H1 H2 H3)) (exist IsF _ (isF_un R x' H1 H2 H3)).
Proof.
intros R H1 H2 H3 x x' Hx.
destruct (valF_ex x) as [A [HA HxA]].
destruct (H1 A HA) as [C HC].
apply (eqF_val _ _ C).
- apply (val_un R x H1 H2 H3 A C HxA), HC.
- apply (val_un R x' H1 H2 H3 A C); [apply Hx|]; assumption.
Qed.

Definition OF : F :=
  exist IsF (fun X => X = O)
        (ex_intro _ O (conj (col_trivial_3 O E) (fun X => iff_refl (X = O)))).

Definition OneF : F :=
  exist IsF (fun X => X = E)
        (ex_intro _ E (conj (col_trivial_2 O E) (fun X => iff_refl (X = E)))).

Definition AddF (x y : F) : F :=
  exist IsF _ (isF_bin (Sum O E E') x y sumE (sum_uniqueness O E E') sum_col).

Definition MulF (x y : F) : F :=
  exist IsF _ (isF_bin (Prod O E E') x y prodE (prod_uniqueness O E E')
                       prod_col).

Definition SubF (x y : F) : F :=
  exist IsF _ (isF_bin (Diff O E E') x y diffE (diff_uniqueness O E E')
                       diff_col).

Definition OppF (x : F) : F :=
  exist IsF _ (isF_un (Opp O E E') x oppE opp_unique opp_col).

Definition InvF (x : F) : F :=
  exist IsF _ (isF_un (inv O E E') x inv_exists_with_notation inv_uniqueness
                      inv_col).

Definition DivF (x y : F) : F :=
  exist IsF _ (isF_bin (div O E E') x y div_exists div_uniqueness div_col).

Definition PythF (x y : F) : F :=
  exist IsF _ (isF_bin PythP x y pythP_exists pythP_uniqueness pythP_col).

Definition TwoF := AddF OneF OneF.

Definition ptF P (HP : collinear O E P) : F :=
  exist IsF (fun X => X = P)
        (ex_intro _ P (conj HP (fun X => iff_refl (X = P)))).

Lemma val_ptF : forall P HP, ValF (ptF P HP) P.
Proof. reflexivity. Qed.

Lemma val_O : ValF OF O.
Proof. reflexivity. Qed.

Lemma val_one : ValF OneF E.
Proof. reflexivity. Qed.

Lemma val_add : forall x y A B C, ValF x A -> ValF y B ->
  (ValF (AddF x y) C <-> Sum O E E' A B C).
Proof. intros; unfold AddF; apply val_bin; assumption. Qed.

Lemma val_mul : forall x y A B C, ValF x A -> ValF y B ->
  (ValF (MulF x y) C <-> Prod O E E' A B C).
Proof. intros; unfold MulF; apply val_bin; assumption. Qed.

Lemma val_sub : forall x y A B C, ValF x A -> ValF y B ->
  (ValF (SubF x y) C <-> Diff O E E' A B C).
Proof. intros; unfold SubF; apply val_bin; assumption. Qed.

Lemma val_opp : forall x A C, ValF x A -> (ValF (OppF x) C <-> Opp O E E' A C).
Proof. intros; unfold OppF; apply val_un; assumption. Qed.

Lemma val_inv : forall x A C, ValF x A -> (ValF (InvF x) C <-> inv O E E' A C).
Proof. intros; unfold InvF; apply val_un; assumption. Qed.

Lemma val_div : forall x y A B C, ValF x A -> ValF y B ->
  (ValF (DivF x y) C <-> div O E E' A B C).
Proof. intros; unfold DivF; apply val_bin; assumption. Qed.

Lemma val_pyth : forall x y A B C, ValF x A -> ValF y B ->
  (ValF (PythF x y) C <-> PythP A B C).
Proof. intros; unfold PythF; apply val_bin; assumption. Qed.

Global Instance addF_morphism : Proper (EqF ==> EqF ==> EqF) AddF.
Proof.
intros x x' Hx y y' Hy; unfold AddF; apply isF_bin_morph; assumption.
Qed.

Global Instance mulF_morphism : Proper (EqF ==> EqF ==> EqF) MulF.
Proof.
intros x x' Hx y y' Hy; unfold MulF; apply isF_bin_morph; assumption.
Qed.

Global Instance subF_morphism : Proper (EqF ==> EqF ==> EqF) SubF.
Proof.
intros x x' Hx y y' Hy; unfold SubF; apply isF_bin_morph; assumption.
Qed.

Global Instance oppF_morphism : Proper (EqF ==> EqF) OppF.
Proof. intros x x' Hx; unfold OppF; apply isF_un_morph; assumption. Qed.

Global Instance invF_morphism : Proper (EqF ==> EqF) InvF.
Proof. intros x x' Hx; unfold InvF; apply isF_un_morph; assumption. Qed.

Global Instance divF_morphism : Proper (EqF ==> EqF ==> EqF) DivF.
Proof.
intros x x' Hx y y' Hy; unfold DivF; apply isF_bin_morph; assumption.
Qed.

Lemma neq20 : ~ EqF (AddF OneF OneF) OF.
Proof.
destruct (sumE E E (col_trivial_2 O E) (col_trivial_2 O E)) as [S HS].
rewrite (eqF_iff_val _ _ S O); [|apply (val_add OneF OneF E E S)|];
[|apply val_one..|assumption|apply val_O].
intro; subst S; apply ncolOEE'; rewrite (double_null_null O E E' E HS); Col.
Qed.

Lemma ringF : (ring_theory OF OneF AddF MulF SubF OppF EqF).
Proof.
split.
- intro x; destruct (valF_ex x) as [P [HP HxP]].
  apply (eqF_val _ _ P); [|assumption].
  apply (val_add OF x O P P val_O HxP), sum_O_B; try apply ncolOEE'.
  assumption.
- intros x y; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]].
  destruct (sumE P Q HP HQ) as [S HS].
  apply (eqF_val _ _ S); [apply (val_add x y P Q S HxP HyQ), HS|].
  apply (val_add y x Q P S HyQ HxP), sum_comm; try apply ncolOEE'.
  assumption.
- intros x y z; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]]; destruct (valF_ex z) as [T [HT HzT]].
  destruct (sumE P Q HP HQ) as [R1 HR1].
  destruct (sumE Q T HQ HT) as [R2 HR2].
  destruct (sumE P R2 HP (sum_col Q T R2 HR2)) as [S HS].
  apply (eqF_val _ _ S).
  + apply (val_add x (AddF y z) P R2 S HxP); [|assumption].
    apply (val_add y z Q T R2 HyQ HzT), HR2.
  + apply (val_add (AddF x y) z R1 T S); [|assumption|].
    * apply (val_add x y P Q R1 HxP HyQ), HR1.
    * apply (sum_assoc O E E' P Q T R1 R2 S HR1 HR2), HS.
- intro x; destruct (valF_ex x) as [P [HP HxP]].
  apply (eqF_val _ _ P); [|assumption].
  apply (val_mul OneF x E P P val_one HxP), prod_1_l; [apply ncolOEE'|].
  assumption.
- intros x y; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]].
  destruct (prodE P Q HP HQ) as [S HS].
  apply (eqF_val _ _ S); [apply (val_mul x y P Q S HxP HyQ), HS|].
  apply (val_mul y x Q P S HyQ HxP), prod_comm, HS.
- intros x y z; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]]; destruct (valF_ex z) as [T [HT HzT]].
  destruct (prodE P Q HP HQ) as [R1 HR1].
  destruct (prodE Q T HQ HT) as [R2 HR2].
  destruct (prodE P R2 HP (prod_col Q T R2 HR2)) as [S HS].
  apply (eqF_val _ _ S).
  + apply (val_mul x (MulF y z) P R2 S HxP); [|assumption].
    apply (val_mul y z Q T R2 HyQ HzT), HR2.
  + apply (val_mul (MulF x y) z R1 T S); [|assumption|].
    * apply (val_mul x y P Q R1 HxP HyQ), HR1.
    * apply (prod_assoc O E E' P Q T R1 R2 S HR1 HR2), HS.
- intros x y z; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]]; destruct (valF_ex z) as [T [HT HzT]].
  destruct (sumE P Q HP HQ) as [S HS].
  destruct (prodE P T HP HT) as [PT HPT].
  destruct (prodE Q T HQ HT) as [QT HQT].
  destruct (prodE S T (sum_col P Q S HS) HT) as [ST HST].
  apply (eqF_val _ _ ST).
  + apply (val_mul (AddF x y) z S T ST); [|assumption..].
    apply (val_add x y P Q S HxP HyQ), HS.
  + apply (val_add (MulF x z) (MulF y z) PT QT ST).
    * apply (val_mul x z P T PT HxP HzT), HPT.
    * apply (val_mul y z Q T QT HyQ HzT), HQT.
    * apply (distr_r O E E' P Q T S PT QT ST); assumption.
- intros x y; destruct (valF_ex x) as [P [HP HxP]].
  destruct (valF_ex y) as [Q [HQ HyQ]].
  destruct (diffE P Q HP HQ) as [D HD].
  apply (eqF_val _ _ D); [apply (val_sub x y P Q D HxP HyQ), HD|].
  destruct HD as [Q' [HQ' HS]].
  apply (val_add x (OppF y) P Q' D HxP); [|assumption].
  apply (val_opp y Q Q' HyQ), HQ'.
- intro x; destruct (valF_ex x) as [P [HP HxP]].
  destruct (oppE P HP) as [P' HP'].
  apply (eqF_val _ _ O); [|apply val_O].
  apply (val_add x (OppF x) P P' O HxP); [apply (val_opp x P P' HxP), HP'|].
  apply sum_comm, HP'; apply ncolOEE'.
Qed.

Lemma fieldF : field_theory OF OneF AddF MulF SubF OppF DivF InvF EqF.
Proof.
split; [apply ringF| |intros p q|intros p Hp].
- intro H; apply OE_diff; symmetry.
  apply (valF_unique OF); [apply H, val_one|apply val_O].
- destruct (valF_ex p) as [P [HP HpP]].
  destruct (valF_ex q) as [Q [HQ HqQ]].
  destruct (inv_exists_with_notation Q HQ) as [IQ HIQ].
  destruct (prodE P IQ HP (inv_col Q IQ HIQ)) as [R HR].
  apply (eqF_val _ _ R).
  + apply (val_div p q P Q R HpP HqQ); exists IQ; split; assumption.
  + apply (val_mul p (InvF q) P IQ R HpP); [|assumption].
    apply (val_inv q Q IQ HqQ), HIQ.
- destruct (valF_ex p) as [P [HP HpP]].
  assert (HPO : P <> O)
    by (intro; subst P; apply Hp, (eqF_val _ _ O); [|apply val_O]; assumption).
  destruct (inv_exists_with_notation P HP) as [IP HIP].
  apply (eqF_val _ _ E); [|apply val_one].
  apply (val_mul (InvF p) p IP P E); [apply (val_inv p P IP HpP), HIP|..];
  [assumption|].
  destruct HIP as [[_ HIP]|[HPO' _]]; [assumption|contradiction].
Qed.

Definition CdF P (x y : F) :=
  exists X Y, ValF x X /\ ValF y Y /\ Cd O E SS U1 U2 P X Y.

Lemma isF_cx : forall P, IsF (fun X => exists Y, Cd O E SS U1 U2 P X Y).
Proof.
intro P.
destruct (coordinates_of_point O E SS U1 U2 P orthonormal_grid)
  as [X [Y HCd]].
exists X; split; [apply (Cd_Col O E SS U1 U2 P X Y HCd)|intro Z; split].
- intros [Y' HCd'].
  apply (eq_points_coordinates O E SS U1 U2 P Z Y' P X Y HCd' HCd).
  reflexivity.
- intro; subst Z; exists Y; assumption.
Qed.

Lemma isF_cy : forall P, IsF (fun Y => exists X, Cd O E SS U1 U2 P X Y).
Proof.
intro P.
destruct (coordinates_of_point O E SS U1 U2 P orthonormal_grid)
  as [X [Y HCd]].
exists Y; split; [apply (Cd_Col O E SS U1 U2 P X Y HCd)|intro Z; split].
- intros [X' HCd'].
  apply (eq_points_coordinates O E SS U1 U2 P X' Z P X Y HCd' HCd).
  reflexivity.
- intro; subst Z; exists X; assumption.
Qed.

Lemma coordinates_of_point_F : forall P,
  {C : F * F | CdF P (fst C) (snd C)}.
Proof.
intro P; exists (exist IsF _ (isF_cx P), exist IsF _ (isF_cy P)).
destruct (coordinates_of_point O E SS U1 U2 P orthonormal_grid)
  as [X [Y HCd]].
exists X, Y; unfold ValF; simpl.
split; [exists Y|split; [exists X|]]; assumption.
Qed.

Add Ring GeometricRing : ringF.
Add Field GeometricField : fieldF.

Global Instance Fops: (@Ring_ops F OF OneF AddF MulF SubF OppF EqF) := {}.

Global Instance FRing : (Ring (Ro:=Fops)).
Proof.
split; [exact eqF_Equivalence|exact addF_morphism|exact mulF_morphism
       |exact subF_morphism|exact oppF_morphism|exact (Radd_0_l ringF)
       |exact (Radd_comm ringF)|exact (Radd_assoc ringF)
       |exact (Rmul_1_l ringF)| |exact (Rmul_assoc ringF)
       |exact (Rdistr_l ringF)| |exact (Rsub_def ringF)
       |exact (Ropp_def ringF)].
- intros; rewrite (Rmul_comm ringF); apply (Rmul_1_l ringF).
- intros; rewrite (Rmul_comm ringF), (Rdistr_l ringF).
  rewrite (Rmul_comm ringF), (Radd_comm ringF).
  rewrite (Rmul_comm ringF), (Radd_comm ringF); reflexivity.
Qed.

Global Instance Fcri: (Cring (Rr:=FRing)).
Proof. exact (Rmul_comm ringF). Qed.

Declare Scope FScope.

Delimit Scope FScope with FS.

Notation "0" := OF : FScope.
Notation "1" := OneF : FScope.
Notation "2" := TwoF : FScope.
Infix "+" := AddF : FScope.
Infix "*" := MulF : FScope.
Infix "-" := SubF : FScope.
Notation "- x" := (OppF x) : FScope.
Infix "/" := DivF : FScope.
Infix "<=" := LeF : FScope.

Infix "=F=" := EqF (at level 70) : FScope.

Open Scope FScope.

Lemma Fmult_integral : forall A B, A * B =F= 0 -> A =F= 0 \/ B =F= 0.
Proof.
intros A B HAB.
destruct (valF_ex A) as [P [HP HAP]]; destruct (valF_ex B) as [Q [HQ HBQ]].
destruct (prodE P Q HP HQ) as [R HR].
assert (HRO : R = O).
  {
  apply (proj1 (eqF_iff_val (A * B) 0 R O
                (proj2 (val_mul A B P Q R HAP HBQ) HR) val_O)), HAB.
  }
subst R; destruct (prod_null O E E' P Q HR) as [HPO|HQO]; [left|right].
- apply (eqF_val _ _ P); [|rewrite HPO; apply val_O]; assumption.
- apply (eqF_val _ _ Q); [|rewrite HQO; apply val_O]; assumption.
Qed.

Global Instance Fintegral : (Integral_domain (Rcr:=Fcri)).
Proof.
split; [exact Fmult_integral|exact (F_1_neq_0 fieldF)].
Qed.

Lemma PythFOk : forall A B, (PythF A B) * (PythF A B) =F= A * A + B * B.
Proof.
intros A B.
destruct (valF_ex A) as [a [Ha HAa]]; destruct (valF_ex B) as [b [Hb HBb]].
destruct (pythP_exists a b Ha Hb) as [c Hc].
assert (Hcc := pythP_col a b c Hc).
destruct (prodE a a Ha Ha) as [a2 Ha2].
destruct (prodE b b Hb Hb) as [b2 Hb2].
destruct (prodE c c Hcc Hcc) as [c2 Hc2].
assert (HS := PythOK O E E' a b c a2 b2 c2 (proj1 Hc) Ha2 Hb2 Hc2).
assert (HPc : ValF (PythF A B) c) by (apply (val_pyth A B a b c HAa HBb), Hc).
apply (eqF_val _ _ c2); [apply (val_mul _ _ c c c2 HPc HPc), Hc2|].
apply (val_add (A * A) (B * B) a2 b2 c2); [| |assumption].
- apply (val_mul A A a a a2 HAa HAa), Ha2.
- apply (val_mul B B b b b2 HBb HBb), Hb2.
Qed.

Lemma subF__eq0 : forall x y : F, x - y =F= 0 <-> x =F= y.
Proof. intros x y; split; intro; nsatz. Qed.

Lemma mulF__eq0 : forall x y z t : F,
  (x - y) * (z - t) =F= 0 <-> x =F= y \/ z =F= t.
Proof.
intros x y z t; split; intro H; [|destruct H; nsatz].
setoid_replace (x =F= y) with (x - y =F= 0); [|symmetry; apply subF__eq0].
setoid_replace (z =F= t) with (z - t =F= 0); [|symmetry; apply subF__eq0].
apply Fmult_integral; assumption.
Qed.

Lemma neqO_mul_neqO : forall x y : F, ~ x =F= 0 -> ~ y =F= 0 -> ~ x * y =F= 0.
Proof. intros x y Hx Hy Hxy; apply Fmult_integral in Hxy; tauto. Qed.

Lemma oppF_neq0 : forall f, ~ f =F= 0 <-> ~ - f =F= 0.
Proof. intro f; split; intros HF H; apply HF; nsatz. Qed.

Lemma Ps_One : Ps O E E.
Proof.
unfold Ps, onRay; split; [|split]; [apply not_eq_sym, OE_diff..|left; Between].
Qed.

Lemma Cd_Cd_EqF : forall P Px1 Py1 Px2 Py2,
  CdF P Px1 Py1 -> CdF P Px2 Py2 -> Px1 =F= Px2 /\ Py1 =F= Py2.
Proof.
intros P Px1 Py1 Px2 Py2 [X1 [Y1 [HX1 [HY1 HCd1]]]]
       [X2 [Y2 [HX2 [HY2 HCd2]]]].
destruct (proj1 (eq_points_coordinates O E SS U1 U2 P X1 Y1 P X2 Y2 HCd1
                 HCd2) eq_refl) as [HX HY].
subst X2 Y2; split; [apply (eqF_val _ _ X1)|apply (eqF_val _ _ Y1)];
assumption.
Qed.

Definition sqrt3 := PythF 1 (PythF 1 1).

Lemma sqrt3_square : sqrt3 * sqrt3 =F= 1 + 2.
Proof.
unfold sqrt3, TwoF; rewrite 2 PythFOk; nsatz.
Qed.

Lemma characterization_of_congruence_F : forall A B C D,
  congruent A B C D <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  (Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) -
  ((Cx - Dx) * (Cx - Dx) + (Cy - Dy) * (Cy - Dy)) =F= 0.
Proof.
intros A B C D.
destruct (coordinates_of_point_F A)
  as [[xa ya] [Ax [Ay [HAx [HAy HAc]]]]].
destruct (coordinates_of_point_F B)
  as [[xb yb] [Bx [By [HBx [HBy HBc]]]]].
destruct (coordinates_of_point_F C)
  as [[xc yc] [Cx [Cy [HCx [HCy HCc]]]]].
destruct (coordinates_of_point_F D)
  as [[xd yd] [Dx [Dy [HDx [HDy HDc]]]]].
cbn [fst snd] in *; rewrite subF__eq0.
destruct (diffE Ax Bx (valF_col xa Ax HAx) (valF_col xb Bx HBx))
  as [AxMBx HAxMBx].
destruct (prodE AxMBx AxMBx (diff_col Ax Bx AxMBx HAxMBx)
                (diff_col Ax Bx AxMBx HAxMBx)) as [ABx HABx].
destruct (diffE Ay By (valF_col ya Ay HAy) (valF_col yb By HBy))
  as [AyMBy HAyMBy].
destruct (prodE AyMBy AyMBy (diff_col Ay By AyMBy HAyMBy)
                (diff_col Ay By AyMBy HAyMBy)) as [ABy HABy].
destruct (sumE ABx ABy (prod_col AxMBx AxMBx ABx HABx)
               (prod_col AyMBy AyMBy ABy HABy)) as [AB2 HAB2].
destruct (diffE Cx Dx (valF_col xc Cx HCx) (valF_col xd Dx HDx))
  as [CxMDx HCxMDx].
destruct (prodE CxMDx CxMDx (diff_col Cx Dx CxMDx HCxMDx)
                (diff_col Cx Dx CxMDx HCxMDx)) as [CDx HCDx].
destruct (diffE Cy Dy (valF_col yc Cy HCy) (valF_col yd Dy HDy))
  as [CyMDy HCyMDy].
destruct (prodE CyMDy CyMDy (diff_col Cy Dy CyMDy HCyMDy)
                (diff_col Cy Dy CyMDy HCyMDy)) as [CDy HCDy].
destruct (sumE CDx CDy (prod_col CxMDx CxMDx CDx HCDx)
               (prod_col CyMDy CyMDy CDy HCDy)) as [CD2 HCD2].
assert (HvAB : ValF ((xa - xb) * (xa - xb) + (ya - yb) * (ya - yb)) AB2).
  {
  apply (val_add _ _ ABx ABy AB2); [| |assumption].
  - apply (val_mul _ _ AxMBx AxMBx ABx); [apply (val_sub _ _ Ax Bx)..|];
    assumption.
  - apply (val_mul _ _ AyMBy AyMBy ABy); [apply (val_sub _ _ Ay By)..|];
    assumption.
  }
assert (HvCD : ValF ((xc - xd) * (xc - xd) + (yc - yd) * (yc - yd)) CD2).
  {
  apply (val_add _ _ CDx CDy CD2); [| |assumption].
  - apply (val_mul _ _ CxMDx CxMDx CDx); [apply (val_sub _ _ Cx Dx)..|];
    assumption.
  - apply (val_mul _ _ CyMDy CyMDy CDy); [apply (val_sub _ _ Cy Dy)..|];
    assumption.
  }
rewrite (eqF_iff_val _ _ AB2 CD2 HvAB HvCD).
apply (characterization_of_congruence O E E' SS U1 U2 A Ax Ay B Bx By
         C Cx Cy D Dx Dy AxMBx ABx AyMBy ABy AB2 CxMDx CDx CyMDy CDy CD2);
  assumption.
Qed.

Lemma characterization_of_betweenness_F : forall A B C,
  betweenNonStrict A B C <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  exists T, 0 <= T /\ T <= 1 /\
            T * (Cx - Ax) =F= Bx - Ax /\ T * (Cy - Ay) =F= By - Ay.
Proof.
intros A B C.
destruct (coordinates_of_point_F A)
  as [[xa ya] [Ax [Ay [HAx [HAy HAc]]]]].
destruct (coordinates_of_point_F B)
  as [[xb yb] [Bx [By [HBx [HBy HBc]]]]].
destruct (coordinates_of_point_F C)
  as [[xc yc] [Cx [Cy [HCx [HCy HCc]]]]].
cbn [fst snd] in *.
destruct (diffE Bx Ax (valF_col xb Bx HBx) (valF_col xa Ax HAx))
  as [BxMAx HBxMAx].
destruct (diffE By Ay (valF_col yb By HBy) (valF_col ya Ay HAy))
  as [ByMAy HByMAy].
destruct (diffE Cx Ax (valF_col xc Cx HCx) (valF_col xa Ax HAx))
  as [CxMAx HCxMAx].
destruct (diffE Cy Ay (valF_col yc Cy HCy) (valF_col ya Ay HAy))
  as [CyMAy HCyMAy].
rewrite (characterization_of_betweenness O E E' SS U1 U2 A Ax Ay B Bx By
           C Cx Cy BxMAx ByMAy CxMAx CyMAy); [|assumption..].
assert (HvBA : ValF (xb - xa) BxMAx)
  by (apply (val_sub _ _ Bx Ax); assumption).
assert (HvBAy : ValF (yb - ya) ByMAy)
  by (apply (val_sub _ _ By Ay); assumption).
assert (HvCA : ValF (xc - xa) CxMAx)
  by (apply (val_sub _ _ Cx Ax); assumption).
assert (HvCAy : ValF (yc - ya) CyMAy)
  by (apply (val_sub _ _ Cy Ay); assumption).
split.
- intros [T [_ [HT [HGe0 [HLe1 [HTx HTy]]]]]].
  exists (ptF T HT).
  split; [exists O, T; split; [apply val_O|split; [apply val_ptF|]]|];
  [assumption|].
  split; [exists T, E; split; [apply val_ptF|split; [apply val_one|]]|];
  [assumption|].
  split.
  + apply (eqF_val _ _ BxMAx); [|assumption].
    apply (val_mul _ _ T CxMAx BxMAx); [apply val_ptF|..]; assumption.
  + apply (eqF_val _ _ ByMAy); [|assumption].
    apply (val_mul _ _ T CyMAy ByMAy); [apply val_ptF|..]; assumption.
- intros [t [[O' [T [HO' [HT HGe0]]]] [[T' [E'' [HT' [HE'' HLe1]]]]
           [HTx HTy]]]].
  rewrite (valF_unique OF O' O HO' val_O) in HGe0.
  rewrite (valF_unique t T' T HT' HT), (valF_unique OneF E'' E HE'' val_one)
    in HLe1.
  exists T; split; [apply OE_diff|split; [apply (valF_col t T HT)|]].
  split; [assumption|split; [assumption|split]].
  + apply (proj1 (val_mul t (xc - xa) T CxMAx BxMAx HT HvCA)).
    apply (proj2 (HTx BxMAx)), HvBA.
  + apply (proj1 (val_mul t (yc - ya) T CyMAy ByMAy HT HvCAy)).
    apply (proj2 (HTy ByMAy)), HvBAy.
Qed.

Lemma characterization_of_collinearity_F : forall A B C,
  collinear A B C <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  (Ax - Bx) * (By - Cy) - (Ay - By) * (Bx - Cx) =F= 0.
Proof.
intros A B C.
destruct (coordinates_of_point_F A)
  as [[xa ya] [Ax [Ay [HAx [HAy HAc]]]]].
destruct (coordinates_of_point_F B)
  as [[xb yb] [Bx [By [HBx [HBy HBc]]]]].
destruct (coordinates_of_point_F C)
  as [[xc yc] [Cx [Cy [HCx [HCy HCc]]]]].
cbn [fst snd] in *; rewrite subF__eq0.
destruct (diffE Ax Bx (valF_col xa Ax HAx) (valF_col xb Bx HBx))
  as [AxMBx HAxMBx].
destruct (diffE By Cy (valF_col yb By HBy) (valF_col yc Cy HCy))
  as [ByMCy HByMCy].
destruct (prodE AxMBx ByMCy (diff_col Ax Bx AxMBx HAxMBx)
                (diff_col By Cy ByMCy HByMCy)) as [P1 HP1].
destruct (diffE Ay By (valF_col ya Ay HAy) (valF_col yb By HBy))
  as [AyMBy HAyMBy].
destruct (diffE Bx Cx (valF_col xb Bx HBx) (valF_col xc Cx HCx))
  as [BxMCx HBxMCx].
destruct (prodE AyMBy BxMCx (diff_col Ay By AyMBy HAyMBy)
                (diff_col Bx Cx BxMCx HBxMCx)) as [P2 HP2].
assert (Hv1 : ValF ((xa - xb) * (yb - yc)) P1).
  {
  apply (val_mul _ _ AxMBx ByMCy); [apply (val_sub _ _ Ax Bx)
  |apply (val_sub _ _ By Cy)|]; assumption.
  }
assert (Hv2 : ValF ((ya - yb) * (xb - xc)) P2).
  {
  apply (val_mul _ _ AyMBy BxMCx); [apply (val_sub _ _ Ay By)
  |apply (val_sub _ _ Bx Cx)|]; assumption.
  }
rewrite (eqF_iff_val _ _ P1 P2 Hv1 Hv2).
apply (characterization_of_collinearity O E E' SS U1 U2 A Ax Ay B Bx By
         C Cx Cy AxMBx AyMBy BxMCx ByMCy P1 P2); assumption.
Qed.

Lemma characterization_of_equality_F : forall A B,
  A = B <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  Ax =F= Bx /\ Ay =F= By.
Proof.
intros A B.
destruct (coordinates_of_point_F A)
  as [[xa ya] [Ax [Ay [HAx [HAy HAc]]]]].
destruct (coordinates_of_point_F B)
  as [[xb yb] [Bx [By [HBx [HBy HBc]]]]].
cbn [fst snd] in *.
rewrite (eqF_iff_val xa xb Ax Bx HAx HBx), (eqF_iff_val ya yb Ay By HAy HBy).
apply (eq_points_coordinates O E SS U1 U2); assumption.
Qed.

Lemma characterization_of_neq_F_bis : forall A B,
  A <> B <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  ~ (Ax =F= Bx) \/ ~ (Ay =F= By).
Proof.
intros A B; rewrite characterization_of_equality_F.
destruct (coordinates_of_point_F A) as [[xa ya] _].
destruct (coordinates_of_point_F B) as [[xb yb] _].
split; [|tauto].
intro HNeq; destruct (eq_dec_F xa xb); [right|left]; tauto.
Qed.

Lemma characterization_of_equality_F_aux : forall Ax Ay Bx By,
  Ax =F= Bx /\ Ay =F= By <->
  (Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= OF.
Proof.
intros xa ya xb yb.
destruct (valF_ex xa) as [Ax [HAx HvAx]].
destruct (valF_ex ya) as [Ay [HAy HvAy]].
destruct (valF_ex xb) as [Bx [HBx HvBx]].
destruct (valF_ex yb) as [By [HBy HvBy]].
destruct (diffE Ax Bx HAx HBx) as [Dx HDx].
destruct (prodE Dx Dx (diff_col Ax Bx Dx HDx) (diff_col Ax Bx Dx HDx))
  as [Dx2 HDx2].
destruct (diffE Ay By HAy HBy) as [Dy HDy].
destruct (prodE Dy Dy (diff_col Ay By Dy HDy) (diff_col Ay By Dy HDy))
  as [Dy2 HDy2].
destruct (sumE Dx2 Dy2 (prod_col Dx Dx Dx2 HDx2) (prod_col Dy Dy Dy2 HDy2))
  as [S HS].
assert (HvS : ValF ((xa - xb) * (xa - xb) + (ya - yb) * (ya - yb)) S).
  {
  apply (val_add _ _ Dx2 Dy2 S); [| |assumption].
  - apply (val_mul _ _ Dx Dx Dx2); [apply (val_sub _ _ Ax Bx)..|];
    assumption.
  - apply (val_mul _ _ Dy Dy Dy2); [apply (val_sub _ _ Ay By)..|];
    assumption.
  }
rewrite (eqF_iff_val xa xb Ax Bx HvAx HvBx),
        (eqF_iff_val ya yb Ay By HvAy HvBy), (eqF_iff_val _ OF S O HvS val_O).
assert (Hsq : forall D D2, Prod O E E' D D D2 -> D2 = O \/ Ps O E D2).
  {
  intros D D2 HD2; destruct (eq_dec_points O D) as [|HOD].
  - left; subst D; apply (prod_O_l_eq O E E' O), HD2.
  - right; apply (square_pos O E E' D); assumption.
  }
assert (Hpos : forall X2 Y2, Sum O E E' X2 Y2 O ->
          X2 = O \/ Ps O E X2 -> Y2 = O \/ Ps O E Y2 -> X2 = O).
  {
  intros X2 Y2 HS' [|HX] [HY|HY]; [assumption..|exfalso|exfalso];
    apply (O_not_positive O E).
  - subst Y2; rewrite (sum_A_O_eq O E E' ncolOEE' X2 O HS') in HX; assumption.
  - apply (sum_pos_pos O E E' X2 Y2); assumption.
  }
assert (HD : forall X Y D D2,
          Diff O E E' X Y D -> Prod O E E' D D D2 -> D2 = O -> X = Y).
  {
  intros X Y D D2 HD HD2 HD2O; subst D2; apply (diff_null_eq O E E').
  destruct (prod_null O E E' D D HD2) as [HDO|HDO]; subst D; assumption.
  }
split.
- intros [HX HY]; subst Bx By.
  rewrite (diff_uniqueness O E E' Ax Ax Dx O HDx
             (diff_null O E E' Ax ncolOEE' HAx)) in HDx2.
  rewrite (diff_uniqueness O E E' Ay Ay Dy O HDy
             (diff_null O E E' Ay ncolOEE' HAy)) in HDy2.
  rewrite (prod_O_l_eq O E E' O Dx2 HDx2), (prod_O_l_eq O E E' O Dy2 HDy2)
    in HS.
  symmetry; apply (sum_O_B_eq O E E' ncolOEE' O S HS).
- intro; subst S; split.
  + apply (HD Ax Bx Dx Dx2); [assumption..|].
    apply (Hpos Dx2 Dy2); [|apply (Hsq Dx)|apply (Hsq Dy)]; assumption.
  + apply (HD Ay By Dy Dy2); [assumption..|].
    apply (Hpos Dy2 Dx2); [apply sum_comm; [apply ncolOEE'|]
                          |apply (Hsq Dy)|apply (Hsq Dx)]; assumption.
Qed.

Opaque OF OneF AddF MulF SubF OppF InvF DivF PythF.

Lemma characterization_of_equality_F_bis : forall A B,
  A = B <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  (Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= OF.
Proof.
intros A B; rewrite characterization_of_equality_F.
destruct (coordinates_of_point_F A) as [[Ax Ay] _].
destruct (coordinates_of_point_F B) as [[Bx By] _].
apply characterization_of_equality_F_aux.
Qed.

Lemma characterization_of_neq_F : forall A B,
  A <> B <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  ~ ((Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= OF).
Proof.
intros A B; rewrite characterization_of_equality_F_bis.
destruct (coordinates_of_point_F A) as [[Ax Ay] _].
destruct (coordinates_of_point_F B) as [[Bx By] _].
reflexivity.
Qed.

Lemma characterization_of_midpoint_F : forall A B I,
  midpoint I A B <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Ic, _) := coordinates_of_point_F I in
  let (Ix, Iy) := Ic in
  Ix * 2 - (Ax + Bx) =F= 0 /\ Iy * 2 - (Ay + By) =F= 0.
Proof.
intros A B I; destruct (eq_dec_points A B) as [HAB|HAB].
- split; intro HMid; treat_equalities.
  + destruct (coordinates_of_point_F I) as [[Ix Iy] _].
    unfold TwoF; split; nsatz.
  + cut (A = I); [intro; treat_equalities; Midpoint|].
    rewrite characterization_of_equality_F; revert HMid.
    destruct (coordinates_of_point_F A) as [[Ax Ay] _].
    destruct (coordinates_of_point_F I) as [[Ix Iy] _].
    unfold TwoF; intros [HX HY]; assert (NU := neq20); split; nsatz.
- split; intro HMid.
  + destruct HMid as [HBet HCong].
    assert (HCol : collinear A B I) by Col; clear HBet.
    revert HAB HCong HCol.
    rewrite characterization_of_neq_F, characterization_of_congruence_F,
            characterization_of_collinearity_F.
    destruct (coordinates_of_point_F A) as [[Ax Ay] _].
    destruct (coordinates_of_point_F B) as [[Bx By] _].
    destruct (coordinates_of_point_F I) as [[Ix Iy] _].
    intros HAB HCong HCol.
    cut ((Ix * 2 - (Ax + Bx) =F= 0 /\ Iy * 2 - (Ay + By) =F= 0) \/
         (Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= 0); [tauto|].
    clear HAB; unfold TwoF; scnf; repeat rewrite <- mulF__eq0;
      [nsatz..|rtauto].
  + cut (congruent I A I B /\ collinear A I B).
      {
      intros [HCong HCol].
      destruct (l7_20 I A B HCol HCong); [contradiction|assumption].
      }
    clear HAB; rewrite characterization_of_congruence_F,
                       characterization_of_collinearity_F.
    revert HMid.
    destruct (coordinates_of_point_F A) as [[Ax Ay] _].
    destruct (coordinates_of_point_F B) as [[Bx By] _].
    destruct (coordinates_of_point_F I) as [[Ix Iy] _].
    unfold TwoF; intros [HX HY]; assert (NU := neq20); split; nsatz.
Qed.

Lemma characterization_of_right_triangle_F : forall A B C,
  rightAngle A B C <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  (Ax - Bx) * (Bx - Cx) + (Ay - By) * (By - Cy) =F= 0.
Proof.
intros A B C; unfold rightAngle.
destruct (symmetric_point_construction C B) as [D HM]; revert HM.
setoid_rewrite characterization_of_congruence_F.
setoid_rewrite characterization_of_midpoint_F.
destruct (coordinates_of_point_F A) as [[Ax Ay] _].
destruct (coordinates_of_point_F B) as [[Bx By] _].
destruct (coordinates_of_point_F C) as [[Cx Cy] _]; intro HM.
assert (NU := neqO_mul_neqO _ _ neq20 neq20).
split.
- clear HM D; intros [D [HM HCong]]; revert HM HCong.
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  intros [HMx HMy] HCong; unfold TwoF in *; nsatz.
- intro HPer; exists D; split; [assumption|]; revert HPer HM.
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  intros HPer [HMx HMy]; unfold TwoF in *; nsatz.
Qed.

Lemma characterization_of_parallelism_F_aux : forall A B C D,
  parallel A B C D <->
  A <> B /\ C <> D /\
  exists P, midpoint C A P /\ exists Q, midpoint Q B P /\ collinear C D Q.
Proof.
intros A B C D; split.
- intro HPar; assert_diffs; split; [assumption|split; [assumption|]].
  destruct (symmetric_point_construction A C) as [P HP].
  exists P; split; [assumption|].
  destruct (midpoint_existence B P) as [Q HQ].
  exists Q; split; [assumption|].
  assert (HPar' : parallel B A Q C)
    by (apply triangle_mid_par with P; Col).
  destruct (parallel_uniqueness A B C D C Q C); Col; Par.
- intros [HAB [HCD [P [HP [Q [HQ HCol]]]]]].
  assert (HPar : parallel B A Q C) by (apply triangle_mid_par with P; Col).
  apply par_col_par with Q; Col; Par.
Qed.

Lemma put_neg_in_goal : forall A B, A \/ B -> (~ A -> B).
Proof. tauto. Qed.

Ltac put_negs_in_goal :=
  repeat
  match goal with
    H: ~ ?X |- _ => revert H; apply put_neg_in_goal
  end.

(** We only need to prove discrimination results
as so far the only constant different from 0 or 1 which occurs is 2. *)
Ltac prove_discr_for_powers_of_2 :=
  simpl; try rewrite <- oppF_neq0; repeat apply neqO_mul_neqO; apply neq20.

Lemma characterization_of_parallelism_F_bis : forall A B C D,
  parallel A B C D <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  (Ax - Bx) * (Cy - Dy) - (Ay - By) * (Cx - Dx) =F= 0 /\
  (~ (Ax =F= Bx) \/ ~ (Ay =F= By)) /\ (~ (Cx =F= Dx) \/ ~ (Cy =F= Dy)).
Proof.
assert (Nsat2 : ~ (-(2) =F= 0))
  by prove_discr_for_powers_of_2.
assert (Nsat4 : ~ (2 * (1 + 1) =F= 0))
  by prove_discr_for_powers_of_2.
assert (Nsatm4 : ~ (-(2 * (1 + 1)) =F= 0))
  by prove_discr_for_powers_of_2.
assert (Nsat8 : ~ (2 * (2 * (1 + 1)) =F= 0))
  by prove_discr_for_powers_of_2.
intros A B C D; rewrite characterization_of_parallelism_F_aux.
split.
- intros [HAB [HCD [P [HP [Q [HQ HCol]]]]]].
  revert HAB HCD HP HQ HCol.
  setoid_rewrite characterization_of_neq_F_bis.
  setoid_rewrite characterization_of_midpoint_F.
  setoid_rewrite characterization_of_collinearity_F.
  destruct (coordinates_of_point_F A) as [[Ax Ay] _].
  destruct (coordinates_of_point_F B) as [[Bx By] _].
  destruct (coordinates_of_point_F C) as [[Cx Cy] _].
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  destruct (coordinates_of_point_F P) as [[Px Py] _].
  destruct (coordinates_of_point_F Q) as [[Qx Qy] _].
  intros HAB HCD [HPx HPy] [HQx HQy] HCol; split; [|split; assumption].
  rewrite <- neg_and_eqF in HAB, HCD.
  cut ((Ax - Bx) * (Cy - Dy) - (Ay - By) * (Cx - Dx) =F= 0 \/
       ((Ax =F= Bx) /\ (Ay =F= By)) \/
       ((Cx =F= Dx) /\ (Cy =F= Dy))); [tauto|].
  scnf; try (clear HAB HCD; repeat rewrite <- mulF__eq0; nsatz).
  clear HPx HPy HQx HQy HCol.
  destruct H as [[H1 H2] [H3 H4]];
    elim H1; clear H1; [auto|intro H1];
    elim H2; clear H2; [auto|intro H2];
    elim H3; clear H3; [auto|intro H3];
    elim H4; clear H4; [auto|intro H4; exfalso; rtauto].
- destruct (symmetric_point_construction A C) as [P HP].
  destruct (midpoint_existence B P) as [Q HQ]; revert HP HQ.
  setoid_rewrite characterization_of_neq_F_bis.
  setoid_rewrite characterization_of_midpoint_F.
  setoid_rewrite characterization_of_collinearity_F.
  destruct (coordinates_of_point_F A) as [[Ax Ay] _].
  destruct (coordinates_of_point_F B) as [[Bx By] _].
  destruct (coordinates_of_point_F C) as [[Cx Cy] _].
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  intros HP HQ [HPar [HAB HCD]]; split; [assumption|split; [assumption|]].
  exists P; revert HP HQ.
  destruct (coordinates_of_point_F P) as [[Px Py] _]; intros [HPx HPy] HQ.
  split; [split; assumption|]; exists Q; revert HQ.
  destruct (coordinates_of_point_F Q) as [[Qx Qy] _]; intros [HQx HQy].
  split; [split; assumption|].
  rewrite <- neg_and_eqF in HAB, HCD.
  cut ((Cx - Dx) * (Dy - Qy) - (Cy - Dy) * (Dx - Qx) =F= 0 \/
       ((Ax =F= Bx) /\ (Ay =F= By)) \/
       ((Cx =F= Dx) /\ (Cy =F= Dy))); [tauto|].
  assert (Nsatm2 : ~ (2 =F= 0)) by prove_discr_for_powers_of_2.
  scnf; clear HAB HCD; repeat rewrite <- mulF__eq0; try nsatz.
  decompose [and or] H; clear H; auto.
Qed.

Lemma characterization_of_parallelism_F : forall A B C D,
  parallel A B C D <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  (Ax - Bx) * (Cy - Dy) - (Ay - By) * (Cx - Dx) =F= 0 /\
  ~ ((Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= OF) /\
  ~ ((Cx - Dx) * (Cx - Dx) + (Cy - Dy) * (Cy - Dy) =F= OF).
Proof.
intros A B C D; rewrite characterization_of_parallelism_F_bis.
destruct (coordinates_of_point_F A) as [[Ax Ay] _].
destruct (coordinates_of_point_F B) as [[Bx By] _].
destruct (coordinates_of_point_F C) as [[Cx Cy] _].
destruct (coordinates_of_point_F D) as [[Dx Dy] _].
setoid_rewrite <- characterization_of_equality_F_aux.
setoid_rewrite <- neg_and_eqF; tauto.
Qed.

Lemma characterization_of_perpendicularity_F_bis : forall A B C D,
  perpendicular A B C D <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  (Ax - Bx) * (Cx - Dx) + (Ay - By) * (Cy - Dy) =F= OF /\
  (~ (Ax =F= Bx) \/ ~ (Ay =F= By)) /\ (~ (Cx =F= Dx) \/ ~ (Cy =F= Dy)).
Proof.
intros A B C D; split.
- intros [X [HAB [HCD [HC1 [HC2 HPer]]]]].
  assert (HPer1 : rightAngle A X C) by (apply HPer; Col).
  assert (HPer2 : rightAngle B X C) by (apply HPer; Col).
  assert (HPer3 : rightAngle A X D) by (apply HPer; Col).
  assert (HPer4 : rightAngle B X D) by (apply HPer; Col).
  clear HPer; revert HAB HCD HC1 HC2 HPer1 HPer2 HPer3 HPer4.
  setoid_rewrite characterization_of_neq_F_bis.
  setoid_rewrite characterization_of_collinearity_F.
  setoid_rewrite characterization_of_right_triangle_F.
  destruct (coordinates_of_point_F A) as [[Ax Ay] _].
  destruct (coordinates_of_point_F B) as [[Bx By] _].
  destruct (coordinates_of_point_F C) as [[Cx Cy] _].
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  destruct (coordinates_of_point_F X) as [[Xx Xy] _].
  intros HAB HCD HC1 HC2 HPer1 HPer2 HPer3 HPer4.
  split; [nsatz|split; assumption].
- intro HPerp.
  assert (HAB : A <> B).
    {
    revert HPerp; rewrite characterization_of_neq_F_bis.
    destruct (coordinates_of_point_F A) as [[Ax Ay] _].
    destruct (coordinates_of_point_F B) as [[Bx By] _].
    destruct (coordinates_of_point_F C) as [[Cx Cy] _].
    destruct (coordinates_of_point_F D) as [[Dx Dy] _].
    intros [_ [HAB _]]; assumption.
    }
  assert (HX : ~ parallel A B C D).
    {
    revert HPerp; rewrite characterization_of_parallelism_F_bis.
    rewrite characterization_of_neq_F in HAB; revert HAB.
    destruct (coordinates_of_point_F A) as [[Ax Ay] _].
    destruct (coordinates_of_point_F B) as [[Bx By] _].
    destruct (coordinates_of_point_F C) as [[Cx Cy] _].
    destruct (coordinates_of_point_F D) as [[Dx Dy] _].
    intros HAB [HPerp [_ HCD]] [HPar _]; apply HAB.
    cut ((Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= 0 \/
         ((Cx =F= Dx) /\ (Cy =F= Dy))); [tauto|].
    rewrite <- neg_and_eqF in HCD; scnf; [| |exfalso; rtauto];
      clear HCD; repeat rewrite <- mulF__eq0; nsatz.
    }
  clear HAB; apply not_par_inter_exists in HX.
  destruct HX as [X [HCol1 HCol2]]; revert HPerp HCol1 HCol2.
  unfold perpendicular, perpendicularAt.
  setoid_rewrite characterization_of_neq_F_bis.
  setoid_rewrite characterization_of_collinearity_F.
  setoid_rewrite characterization_of_right_triangle_F.
  destruct (coordinates_of_point_F A) as [[Ax Ay] _].
  destruct (coordinates_of_point_F B) as [[Bx By] _].
  destruct (coordinates_of_point_F C) as [[Cx Cy] _].
  destruct (coordinates_of_point_F D) as [[Dx Dy] _].
  intros [HPerp [HAB HCD]] HCol1 HCol2.
  exists X; repeat split; auto; intros U V; revert HCol1 HCol2.
  destruct (coordinates_of_point_F X) as [[Xx Xy] _]; intros HCol1 HCol2.
  destruct (coordinates_of_point_F U) as [[Ux Uy] _].
  destruct (coordinates_of_point_F V) as [[Vx Vy] _]; intros HCol3 HCol4.
  rewrite <- neg_and_eqF in HAB, HCD.
  cut ((Ux - Xx) * (Xx - Vx) + (Uy - Xy) * (Xy - Vy) =F= 0 \/
       ((Ax =F= Bx) /\ (Ay =F= By)) \/
       ((Cx =F= Dx) /\ (Cy =F= Dy))); [tauto|].
  scnf; try solve [clear HAB HCD; repeat rewrite <- mulF__eq0; nsatz].
  clear HPerp HCol1 HCol2 HCol3 HCol4.
  destruct H as [[H1 H2] [H3 H4]];
    elim H1; clear H1; [auto|intro H1];
    elim H2; clear H2; [auto|intro H2];
    elim H3; clear H3; [auto|intro H3];
    elim H4; clear H4; [auto|intro H4; exfalso; rtauto].
Qed.

Lemma characterization_of_perpendicularity_F : forall A B C D,
  perpendicular A B C D <->
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  (Ax - Bx) * (Cx - Dx) + (Ay - By) * (Cy - Dy) =F= OF /\
  ~ ((Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By) =F= OF) /\
  ~ ((Cx - Dx) * (Cx - Dx) + (Cy - Dy) * (Cy - Dy) =F= OF).
Proof.
intros A B C D; rewrite characterization_of_perpendicularity_F_bis.
destruct (coordinates_of_point_F A) as [[Ax Ay] _].
destruct (coordinates_of_point_F B) as [[Bx By] _].
destruct (coordinates_of_point_F C) as [[Cx Cy] _].
destruct (coordinates_of_point_F D) as [[Dx Dy] _].
setoid_rewrite <- characterization_of_equality_F_aux.
setoid_rewrite <- neg_and_eqF; tauto.
Qed.

Lemma field_prop : forall a b c d : F,
  ~ b =F= 0 -> ~ d =F= 0 -> a * d =F= b * c -> a / b =F= c / d.
Proof.
intros a b c d Hb Hd Habcd.
assert (Habcd' : a * d / d =F= b * c / d) by (rewrite Habcd; reflexivity).
setoid_replace (a * d / d) with a in Habcd' by (field; assumption).
rewrite Habcd'; field; split; assumption.
Qed.

Lemma field_prop_zero : forall a b, ~ b =F= 0 -> a / b =F= 0 -> a =F= 0.
Proof.
intros a b Hb Hab.
assert (Hab' : a / b * b =F= 0 * b) by (rewrite Hab; reflexivity).
setoid_replace (a / b * b) with a in Hab' by (field; assumption).
rewrite Hab'; ring.
Qed.

Lemma field_prop_1 : forall a b c, ~ b =F= 0 -> a / b =F= c -> a =F= c * b.
Proof.
intros a b c Hb Habc.
rewrite <- Habc; field; assumption.
Qed.

Ltac decompose_coordinates :=
  repeat
  match goal with
    H: _ |- context[ (coordinates_of_point_F ?X) ] =>
      let fx := fresh X "x" in
      let fy := fresh X "y" in
      destruct (coordinates_of_point_F X) as [[fx fy] _]
  end.

Ltac convert_to_algebra :=
  try setoid_rewrite characterization_of_betweenness_F;
  try setoid_rewrite characterization_of_congruence_F;
  try setoid_rewrite characterization_of_midpoint_F;
  try setoid_rewrite characterization_of_collinearity_F;
  try setoid_rewrite characterization_of_right_triangle_F;
  try setoid_rewrite characterization_of_perpendicularity_F;
  try setoid_rewrite characterization_of_parallelism_F;
  try setoid_rewrite characterization_of_equality_F;
  try setoid_rewrite characterization_of_neq_F.

Ltac express_disj_as_a_single_poly := repeat rewrite <- mulF__eq0.

Lemma centroid_theorem : forall A B C A1 B1 C1 G,
  midpoint A1 B C ->
  midpoint B1 A C ->
  midpoint C1 A B ->
  collinear A A1 G ->
  collinear B B1 G ->
  collinear C C1 G \/ collinear A B C.
Proof.
intros A B C A1 B1 C1 G; convert_to_algebra; decompose_coordinates.
intros [HA1x HA1y] [HB1x HB1y] [HC1x HC1y] HCol1 HCol2; unfold TwoF in *.
express_disj_as_a_single_poly; nsatz.
Qed.

(** We deduce the axioms of the area method. *)

Definition vect := (F * F)%type.

Definition cross_product (u v : vect) : F :=
  fst u * snd v - snd u * fst v.

Definition scalar_product (u v : vect) : F :=
  fst u * fst v + snd u * snd v.

Definition ratio A B C D :=
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let (Dc, _) := coordinates_of_point_F D in
  let (Dx, Dy) := Dc in
  let VAB := (Bx - Ax, By - Ay) in
  let VCD := (Dx - Cx, Dy - Cy) in
  scalar_product VAB VCD / scalar_product VCD VCD.

Definition signed_area A B C :=
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let VAB := (Bx - Ax, By - Ay) in
  let VAC := (Cx - Ax, Cy - Ay) in
  1 / 2 * cross_product VAB VAC.

(** We introduce this definition to simplify the automatic proofs. *)

Definition twice_signed_area A B C :=
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  let (Cc, _) := coordinates_of_point_F C in
  let (Cx, Cy) := Cc in
  let VAB := (Bx - Ax, By - Ay) in
  let VAC := (Cx - Ax, Cy - Ay) in
  cross_product VAB VAC.

Lemma signed_area_cyclic :
  forall A B C, signed_area A B C =F= signed_area B C A.
Proof.
intros A B C; unfold signed_area; decompose_coordinates.
unfold cross_product; simpl; field; prove_discr_for_powers_of_2.
Qed.

Lemma signed_area_perm :
  forall A B C, signed_area A B C =F= - signed_area B A C.
Proof.
intros A B C; unfold signed_area; decompose_coordinates.
unfold cross_product; simpl; field; prove_discr_for_powers_of_2.
Qed.

Lemma signed_area_sum : forall A B C D,
  signed_area A B C =F=
  signed_area A B D + signed_area A D C + signed_area D B C.
Proof.
intros A B C D; unfold signed_area; decompose_coordinates.
unfold cross_product; simpl; field; prove_discr_for_powers_of_2.
Qed.

Lemma co_side : forall A B C P,
  A <> C ->
  ~ twice_signed_area P A C =F= 0 ->
  twice_signed_area A B C =F= 0 ->
  ratio A B A C =F= twice_signed_area P A B / twice_signed_area P A C.
Proof.
intros A B C P HAC; setoid_rewrite characterization_of_neq_F in HAC.
unfold twice_signed_area, ratio; decompose_coordinates.
unfold cross_product, scalar_product; simpl; intros HPAC HABC.
assert (HEq : ((Bx - Ax) * (Cx - Ax) + (By - Ay) * (Cy - Ay)) *
              ((Ax - Px) * (Cy - Py) - (Ay - Py) * (Cx - Px)) =F=
              ((Ax - Px) * (By - Py) - (Ay - Py) * (Bx - Px)) *
              ((Cx - Ax) * (Cx - Ax) + (Cy - Ay) * (Cy - Ay))).
  {
  put_negs_in_goal; express_disj_as_a_single_poly.
  assert (HEq : - Bx * Cy =F=
                - Bx * Ay - Ax * Cy + Ax * By + Ay * Cx - By * Cx)
    by nsatz.
  ring [HEq].
  }
apply field_prop; [|assumption|rewrite HEq; ring].
intro HD; apply HAC; rewrite <- HD; ring.
Qed.

Definition square_dist A B :=
  let (Ac, _) := coordinates_of_point_F A in
  let (Ax, Ay) := Ac in
  let (Bc, _) := coordinates_of_point_F B in
  let (Bx, By) := Bc in
  (Ax - Bx) * (Ax - Bx) + (Ay - By) * (Ay - By).

Definition twice_signed_area4 A B C D :=
  twice_signed_area A B C + twice_signed_area A C D.
Definition Py A B C := square_dist A B + square_dist B C - square_dist A C.
Definition Py4 A B C D := Py A B D - Py C B D.
Definition AM_Cong A B C D := Py A B A =F= Py C D C.
Definition AM_Col A B C := twice_signed_area A B C =F= 0.
Definition AM_Per A B C := Py A B C =F= 0.
Definition AM_Perp A B C D := Py4 A C B D =F= 0.
Definition AM_Par A B C D := twice_signed_area4 A C B D =F= 0.
Definition AM_on_foot Y P U V := AM_Perp Y P U V /\ AM_Col Y U V /\ U <> V.

Lemma Cong_AM_Cong : forall A B C D, AM_Cong A B C D <-> congruent A B C D.
Proof.
intros A B C D; rewrite characterization_of_congruence_F.
unfold AM_Cong, Py, square_dist; decompose_coordinates.
assert (NU := neq20); split; intro HEq; nsatz.
Qed.

Lemma Col_AM_Col : forall A B C, AM_Col A B C <-> collinear A B C.
Proof.
intros A B C; unfold AM_Col; rewrite characterization_of_collinearity_F.
unfold twice_signed_area, cross_product; decompose_coordinates; simpl.
split; intro HEq; rewrite <- HEq; ring.
Qed.

Lemma Per_AM_Per : forall A B C, AM_Per A B C <-> rightAngle A B C.
Proof.
intros A B C; rewrite characterization_of_right_triangle_F.
unfold AM_Per, Py, square_dist; decompose_coordinates.
assert (NU : ~ (- (2) =F= 0)) by prove_discr_for_powers_of_2.
split; intro HEq; nsatz.
Qed.

Lemma Perp_AM_Perp : forall A B C D,
  (AM_Perp A B C D /\ A <> B /\ C <> D) <-> perpendicular A B C D.
Proof.
intros A B C D; rewrite characterization_of_perpendicularity_F.
repeat rewrite characterization_of_neq_F.
unfold AM_Perp, Py4, Py, square_dist; decompose_coordinates.
assert (NU : ~ (- (2) =F= 0)) by prove_discr_for_powers_of_2.
split; intros [HPerp [HAB HCD]]; split; [nsatz|split; assumption
                                        |nsatz|split; assumption].
Qed.

Lemma AM_Par_ratio_AM_Par : forall P Q C D,
  AM_Par P Q C D -> ratio P Q C D =F= 1 -> C <> D -> AM_Par D Q P C.
Proof.
intros P Q C D HPar HRatio HCD.
setoid_rewrite characterization_of_neq_F in HCD.
unfold AM_Par, twice_signed_area4, twice_signed_area, ratio in *.
decompose_coordinates.
unfold cross_product, scalar_product in *; simpl in *.
assert (HEq : (Qx - Px) * (Dx - Cx) + (Qy - Py0) * (Dy - Cy) =F=
              (Dx - Cx) * (Dx - Cx) + (Dy - Cy) * (Dy - Cy)).
  {
  apply field_prop_1 in HRatio; [rewrite HRatio; ring|].
  intro HD; apply HCD; rewrite <- HD; ring.
  }
put_negs_in_goal; express_disj_as_a_single_poly; clear HRatio; nsatz.
Qed.

Lemma Par_AM_Par : forall A B C D,
  (A <> B /\ C <> D /\ AM_Par A B C D) <-> parallel A B C D.
Proof.
intros A B C D; unfold AM_Par, twice_signed_area4, twice_signed_area.
rewrite characterization_of_parallelism_F.
repeat rewrite characterization_of_neq_F.
decompose_coordinates; unfold cross_product; simpl.
split.
- intros [HAB [HCD HPar]]; split; [nsatz|split; assumption].
- intros [HPar [HAB HCD]]; split; [assumption|split; [assumption|nsatz]].
Qed.

Lemma AM_lower_dim : exists A B C, ~ AM_Col A B C.
Proof.
exists O, E, E'; rewrite Col_AM_Col; apply ncolOEE'.
Qed.

Lemma signed_area_AAB : forall A B, signed_area A A B =F= 0.
Proof.
intros A B; unfold signed_area, cross_product; decompose_coordinates; simpl.
field; prove_discr_for_powers_of_2.
Qed.

Lemma signed_area_ABA : forall A B, signed_area A B A =F= 0.
Proof.
intros A B; unfold signed_area, cross_product; decompose_coordinates; simpl.
field; prove_discr_for_powers_of_2.
Qed.

Lemma signed_area_ABB : forall A B, signed_area A B B =F= 0.
Proof.
intros A B; unfold signed_area, cross_product; decompose_coordinates; simpl.
field; prove_discr_for_powers_of_2.
Qed.

Lemma twice_signed_area_AAB : forall A B, twice_signed_area A A B =F= 0.
Proof.
intros A B; unfold twice_signed_area, cross_product; decompose_coordinates.
simpl; ring.
Qed.

Lemma twice_signed_area_ABA : forall A B, twice_signed_area A B A =F= 0.
Proof.
intros A B; unfold twice_signed_area, cross_product; decompose_coordinates.
simpl; ring.
Qed.

Lemma twice_signed_area_ABB : forall A B, twice_signed_area A B B =F= 0.
Proof.
intros A B; unfold twice_signed_area, cross_product; decompose_coordinates.
simpl; ring.
Qed.

Lemma twice_signed_area_cyclic :
  forall A B C, twice_signed_area A B C =F= twice_signed_area B C A.
Proof.
intros A B C; unfold twice_signed_area; decompose_coordinates.
unfold cross_product; simpl; ring.
Qed.

Lemma twice_signed_area_perm :
  forall A B C, twice_signed_area A B C =F= - twice_signed_area B A C.
Proof.
intros A B C; unfold twice_signed_area; decompose_coordinates.
unfold cross_product; simpl; ring.
Qed.

Lemma AM_Perp_AM_Perp_AM_Par : forall A B C D U V,
  C <> D -> AM_Perp A B C D -> AM_Perp U V C D -> AM_Par A B U V.
Proof.
intros A B C D U V HCD HPerp1 HPerp2.
destruct (eq_dec_points A B) as [|HAB].
- subst B; unfold AM_Par, twice_signed_area4.
  rewrite twice_signed_area_AAB, twice_signed_area_ABA; ring.
- destruct (eq_dec_points U V) as [|HUV].
  + subst V; unfold AM_Par, twice_signed_area4.
    rewrite twice_signed_area_perm, twice_signed_area_cyclic; ring.
  + assert (HP1 : perpendicular A B C D) by (apply Perp_AM_Perp; auto).
    assert (HP2 : perpendicular U V C D) by (apply Perp_AM_Perp; auto).
    assert (HPar : parallel A B U V)
      by (apply par_perp2__par with C D C D; Par; Perp).
    apply Par_AM_Par; auto.
Qed.

Lemma Py_triv_ABB : forall A B, Py A B B =F= 0.
Proof.
intros A B; unfold Py, square_dist; decompose_coordinates; simpl; ring.
Qed.

Lemma AM_Perp_triv1 : forall A B C, AM_Perp A B C C.
Proof.
intros A B C; unfold AM_Perp, Py4; rewrite 2 Py_triv_ABB; ring.
Qed.

Lemma AM_Perp_triv2 : forall A B C, AM_Perp A A B C.
Proof.
intros A B C; unfold AM_Perp, Py4; ring.
Qed.

Lemma AM_perp_AM_Par_AM_perp : forall A B C D U V,
  A <> B -> AM_Perp A B C D -> AM_Par A B U V -> AM_Perp U V C D.
Proof.
intros A B C D U V HAB HPerp HPar.
destruct (eq_dec_points C D) as [|HCD]; [subst D; apply AM_Perp_triv1|].
destruct (eq_dec_points U V) as [|HUV]; [subst V; apply AM_Perp_triv2|].
assert (HP1 : perpendicular A B C D) by (apply Perp_AM_Perp; auto).
assert (HP2 : parallel A B U V) by (apply Par_AM_Par; auto).
assert (HP3 : perpendicular U V C D)
  by (apply par_perp__perp with A B; assumption).
apply Perp_AM_Perp; auto.
Qed.

Lemma perp_triangle_area : forall A B C,
  A <> C -> AM_Per A B C ->
  twice_signed_area A B C * twice_signed_area A B C =F=
  square_dist A B * square_dist B C.
Proof.
intros A B C; rewrite Per_AM_Per, characterization_of_right_triangle_F,
                      characterization_of_neq_F.
unfold twice_signed_area, AM_Per, Py, square_dist, cross_product.
decompose_coordinates; simpl; intros HAC HPer.
put_negs_in_goal; express_disj_as_a_single_poly; nsatz.
Qed.

Lemma triangle_area : forall A B C H,
  AM_on_foot H A B C ->
  twice_signed_area A B C * twice_signed_area A B C =F=
  square_dist A H * square_dist B C.
Proof.
intros A B C H.
unfold AM_on_foot, AM_Col, AM_Perp, Py4, Py, square_dist, twice_signed_area,
       cross_product.
rewrite characterization_of_neq_F; decompose_coordinates; simpl.
intros [HPerp [HCol HBC]]; put_negs_in_goal; express_disj_as_a_single_poly.
assert (NU := neq20); nsatz.
Qed.

(** We do not need that collinear A B C. *)

Lemma chasles_ratios : forall A B C P Q,
  P <> Q -> ratio A B P Q + ratio B C P Q =F= ratio A C P Q.
Proof.
intros A B C P Q; rewrite characterization_of_neq_F.
unfold ratio, scalar_product; decompose_coordinates; simpl.
intro HPQ; field; intro HD; apply HPQ; rewrite <- HD; ring.
Qed.

Lemma ratio_zero : forall A B C D,
  C <> D -> AM_Par A B C D -> ratio A B C D =F= 0 -> A = B.
Proof.
intros A B C D.
rewrite characterization_of_neq_F, characterization_of_equality_F.
unfold AM_Par, ratio, twice_signed_area4, twice_signed_area, scalar_product,
       cross_product.
decompose_coordinates; simpl; intros HCD HPar HRatio.
apply field_prop_zero in HRatio; [|intro HD; apply HCD; rewrite <- HD; ring].
split; put_negs_in_goal; express_disj_as_a_single_poly; nsatz.
Qed.

Lemma axiom_A2b : forall A B P P' r,
  A <> B -> collinear A B P -> ratio A P A B =F= r ->
  collinear A B P' -> ratio A P' A B =F= r ->
  P = P'.
Proof.
intros A B P P' r.
rewrite characterization_of_neq_F, characterization_of_equality_F.
rewrite 2 characterization_of_collinearity_F.
unfold ratio, scalar_product in *; simpl in *; decompose_coordinates.
intros HAB HCol1 HR1 HCol2 HR2.
assert (HNZ : ~ (Bx - Ax) * (Bx - Ax) + (By - Ay) * (By - Ay) =F= 0)
  by (intro HD; apply HAB; rewrite <- HD; ring).
apply field_prop_1 in HR1; [|assumption].
apply field_prop_1 in HR2; [|assumption].
clear HNZ; split; put_negs_in_goal; express_disj_as_a_single_poly; nsatz.
Qed.

Ltac decompose_coordinates' :=
  repeat
  match goal with
    H: _ |- context[ (coordinates_of_point_F ?X) ] =>
      let fx := fresh X "x" in
      let fy := fresh X "y" in
      let HX := fresh "H" X in
      destruct (coordinates_of_point_F X) as [[fx fy] HX]
  end.

Lemma axiom_A2a : forall A B r,
  A <> B -> exists P, AM_Col A B P /\ ratio A P A B =F= r.
Proof.
intros A B r; rewrite characterization_of_neq_F.
unfold ratio, scalar_product; simpl.
destruct (valF_ex (fst (proj1_sig (coordinates_of_point_F A)) +
                   r * (fst (proj1_sig (coordinates_of_point_F B)) -
                        fst (proj1_sig (coordinates_of_point_F A)))))
  as [X [HX HvX]].
destruct (valF_ex (snd (proj1_sig (coordinates_of_point_F A)) +
                   r * (snd (proj1_sig (coordinates_of_point_F B)) -
                        snd (proj1_sig (coordinates_of_point_F A)))))
  as [Y [HY HvY]].
destruct (point_of_coordinates O E SS U1 U2 X Y orthonormal_grid HX HY)
  as [P HCd].
assert (HP : CdF P (fst (proj1_sig (coordinates_of_point_F A)) +
                    r * (fst (proj1_sig (coordinates_of_point_F B)) -
                         fst (proj1_sig (coordinates_of_point_F A))))
                   (snd (proj1_sig (coordinates_of_point_F A)) +
                    r * (snd (proj1_sig (coordinates_of_point_F B)) -
                         snd (proj1_sig (coordinates_of_point_F A)))))
  by (exists X, Y; split; [|split]; assumption).
clear HvX HvY.
intro HAB; exists P; revert HAB HP.
unfold AM_Col, twice_signed_area, cross_product.
destruct (coordinates_of_point_F A) as [[Ax Ay] HA]; simpl.
destruct (coordinates_of_point_F B) as [[Bx By] HB]; simpl.
intros HAB HP; decompose_coordinates'; simpl in *.
destruct (Cd_Cd_EqF P _ _ _ _ HP HP0) as [HPx HPy].
split; rewrite <- HPx, <- HPy; [ring|field].
intro HD; apply HAB; rewrite <- HD; ring.
Qed.

Definition AM_CongAL A B C D E F :=
  Py A B C * twice_signed_area D E F =F= Py D E F * twice_signed_area A B C.

(** This shows that we have a notion of congruence of line angles,
    every angle is congruent to its supplement. *)

Lemma supplement_AM_CongA : forall A B M C,
  midpoint M A B -> AM_CongAL A M C B M C.
Proof.
intros A B M C; unfold AM_CongAL, twice_signed_area, Py, square_dist.
rewrite characterization_of_midpoint_F; decompose_coordinates.
unfold cross_product; simpl; intros [HMx HMy].
assert (NU : ~ (2 * 2 =F= 0)) by prove_discr_for_powers_of_2.
unfold TwoF in *; nsatz.
Qed.

Lemma exists_equilateral_triangle : forall A B,
  exists C, congruent A B A C /\ congruent A B B C.
Proof.
intros A B.
destruct (exists_cong_per A B A B) as [P HP].
destruct (exists_cong_per A P A B) as [Q HQ].
destruct (midpoint_existence A Q) as [R HR].
destruct (midpoint_existence A B) as [I HI].
destruct (exists_cong_per A I A R) as [C HC].
exists C; spliter; generalize dependent A; intro A.
assert (NU : ~ (2 * 2 =F= 0)) by prove_discr_for_powers_of_2.
assert (NUm : ~ (-(2 * 2) =F= 0)) by prove_discr_for_powers_of_2.
assert (NUm' : ~ (-(2 * (2 * 2)) =F= 0)) by prove_discr_for_powers_of_2.
convert_to_algebra; decompose_coordinates; intros; spliter; split;
  unfold TwoF in *; nsatz.
Qed.

(*
(** This is Euclid Book I, Prop 35 *)
Lemma parallelograms_same_base :
 forall A B C D E F,
 parallelogram A B C D ->
 parallelogram E B C F ->
 collinear A E F ->
 collinear D E F ->
 signed_area4 A B C D =F= signed_area4 E B C F.
Proof.
intros.
unfold signed_area4.
convert_to_algebra.
decompose_coordinates; intros; spliter.
*)

(*
(** This is Euclid Book I, Prop 36 *)
Lemma parallelograms_equal_bases :
 forall A B C D E F G H,
 A<>B ->
 B<>C ->
 E<>F ->
 F<>G ->
 parallelogram A B C D ->
 parallelogram E F G H ->
 congruent B C F G ->
 collinear A E H ->
 collinear D E H ->
 signed_area4 A B C D =F= signed_area4 E F G H.
Proof.
intros.

apply plg_par in H4;[idtac|auto|auto].
apply plg_par in H5;[idtac|auto|auto].
spliter.
revert H4 H10 H5 H9 H6 H7 H9.
setoid_rewrite characterization_of_parallelism_F.
setoid_rewrite characterization_of_collinearity_F.
setoid_rewrite characterization_of_congruence_F.
unfold signed_area4, signed_area, cross_product.
decompose_coordinates;simpl.
intros;spliter.
put_negs_in_goal;
express_disj_as_a_single_poly.
right.
right.
right.
right.
nsatz.

setoid_rewrite characterization_of_parallelism_F.
*)

(** This is Euclid Book I, Prop 37 *)

Lemma triangles_same_base : forall A B C D,
  parallel A D B C -> signed_area A B C =F= signed_area D B C.
Proof.
intros A B C D; unfold signed_area.
setoid_rewrite characterization_of_parallelism_F.
decompose_coordinates; unfold cross_product; simpl.
intros [HPar _]; nsatz.
Qed.

(*
(** This is Euclid Book I, Prop 38 *)

Lemma triangles_equal_bases :
 forall A B C D E F,
 parallel A D B C ->
 collinear B C E ->
 collinear B C F ->
 congruent B C E F ->
 signed_area A B C =F= signed_area D E F.
Proof.
intros A B C D E F.

unfold signed_area.
setoid_rewrite characterization_of_parallelism_F.
setoid_rewrite characterization_of_collinearity_F.
setoid_rewrite characterization_of_congruence_F.
decompose_coordinates;simpl.
unfold cross_product;simpl.
intros;spliter.
put_negs_in_goal;
express_disj_as_a_single_poly.
*)

(*
(** This is Euclid Book I, Prop 39 *)

Lemma triangle_equal_parallel:
 forall A B C D,
 signed_area A B C =F= signed_area D B C ->
 sameSide B C A D ->
 parallel A D B C.
Proof.
*)

End T18.