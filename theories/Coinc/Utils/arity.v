From Stdlib Require Import Arith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Sorting.
From Stdlib Require Import Eqdep_dec.

Ltac elim_eq_rect :=
  match goal with
  | |- ?t =>
    match t with
    | context [eq_rect _ _ _ _ ?p] =>
      let P := fresh "P" in
      set (P := p); simpl in P;
      (case P; clear P) ||
      (clearbody P; rewrite (UIP_refl_nat _ P); clear P)
    | context [eq_rect _ _ _ _ ?p _] =>
      let P := fresh "P" in
      set (P := p); simpl in P;
      (case P; clear P) ||
      (clearbody P; rewrite (UIP_refl_nat _ P); clear P)
    end
  end.

Lemma minus_n_0 : forall n, n-0 = n.
Proof. induction n; trivial. Defined.

Lemma plus_0_n : forall n, 0+n = n.
Proof. induction n; trivial. Defined.

Lemma plus_n_0 : forall n, n+0 = n.
Proof. induction n; [easy|simpl; rewrite IHn; easy]. Defined.

Lemma plus_n_1 : forall n, n+1 = S n.
Proof. induction n; [easy|simpl; rewrite IHn; easy]. Defined.

Lemma minus_n1_n2_0 : forall n1 n2, n1+n2-0 = n1+n2.
Proof. induction n1; induction n2; trivial. Defined.

Fixpoint arity (T:Type) (n:nat) :=
 match n with
 | 0   => Prop
 | S p => T -> arity T p
 end.

(** Warning: cartesianPower T 0 represents T but it is never used *)

Fixpoint cartesianPowerAux (T:Type) (n:nat) :=
 match n with
 | 0   => T
 | S p => (T * cartesianPowerAux T p)%type
 end.

Definition cartesianPower T n := cartesianPowerAux T (n-1).

Definition headCP {T:Type} {n:nat} (cp : cartesianPower T (S n)) : T.
Proof. induction n; [exact cp|exact (fst cp)]. Defined.

Definition headCPbis {T:Type} {n:nat} (cp : cartesianPower T (S n))
                     : cartesianPower T 1.
Proof. induction n; [exact cp|exact (fst cp)]. Defined.

Definition tailCP {T:Type} {n:nat} (cp : cartesianPower T (S (S n)))
                  : (cartesianPower T (S n)).
Proof. induction n; [exact (snd cp)|exact (snd cp)]. Defined.

Definition tailDefaultCP {T:Type} {n:nat} (cp : cartesianPower T (S n))
                         (Default : cartesianPower T n)
                         : (cartesianPower T n).
Proof. induction n; [exact Default|exact (tailCP cp)]. Defined.

Definition allButLastCP {T:Type} {n:nat} (cp : cartesianPower T (S (S n)))
                        : (cartesianPower T (S n)).
Proof.
induction n; [exact (headCP cp)|].
split; [exact (headCP cp)|].
unfold cartesianPower in IHn; simpl in *; rewrite minus_n_0 in IHn.
apply IHn; exact (tailCP cp).
Defined.

Lemma allButLastCPTl {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S (S n)))),
  allButLastCP (tailCP cp) = tailCP (allButLastCP cp).
Proof. intro cp; induction n; simpl; reflexivity. Qed.

Definition lastCP {T:Type} {n:nat} (cp : cartesianPower T (S n)) : T.
Proof. induction n; [exact cp|apply IHn; exact (tailCP cp)]. Defined.

Lemma lastCPTl {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))), lastCP cp = lastCP (tailCP cp).
Proof. intro cp; induction n; simpl; reflexivity. Qed.

Lemma CP_ind {T:Type} {n : nat} : forall (cp cp' : cartesianPower T (S (S n))),
  headCP cp = headCP cp' -> tailCP cp = tailCP cp' -> cp = cp'.
Proof.
intros cp cp' Hhd Htl.
induction n; simpl in *; apply injective_projections; assumption.
Qed.

Lemma CPPair {T : Type} :
  forall (cp : cartesianPower T 2),
  cp = (fst cp, snd cp).
Proof. intro cp; apply CP_ind; simpl; reflexivity. Qed.

Definition tailCPbis {T:Type} {n:nat} m1 m2 (cp : cartesianPower T m1) :
  (S (S n)) = m1 -> (S n) = m2 -> (cartesianPower T m2).
Proof. intros Hm1 Hm2; subst; exact (tailCP cp). Defined.

Definition consHeadCP {T:Type} {n:nat} (t : T) (cp : cartesianPower T n)
                      : (cartesianPower T (S n)).
Proof.
induction n; [exact t|].
clear IHn; split; [exact t|].
unfold cartesianPower in cp; simpl in cp; rewrite minus_n_0 in cp; exact cp.
Defined.

Lemma consHeadCPHd {T:Type} {n:nat} :
  forall (cp : cartesianPower T n) t,
  headCP (consHeadCP t cp) = t.
Proof. intro cp; induction n; simpl; reflexivity. Qed.

Lemma consHeadCPTl {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) t,
  tailCP (consHeadCP t cp) = cp.
Proof. intro cp; induction n; simpl; reflexivity. Qed.

Lemma consHeadCPOK {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  cp = consHeadCP (headCP cp) (tailCP cp).
Proof.
intro cp; induction n; [simpl; apply CPPair|].
apply CP_ind; [simpl; reflexivity|rewrite consHeadCPTl; reflexivity].
Qed.

Definition consTailCP {T:Type} {n:nat} (cp : cartesianPower T n) (t : T)
                      : (cartesianPower T (S n)).
Proof.
induction n; [exact t|].
induction n; [exact (cp, t)|].
clear IHn0; split; [exact (headCP cp)|exact (IHn (tailCP cp))].
Defined.

Lemma consTailCPTl {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) t,
  tailCP (consTailCP cp t) = consTailCP (tailCP cp) t.
Proof. intro cp; induction n; simpl; reflexivity. Qed.

Lemma consTailCPOK {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  cp = consTailCP (allButLastCP cp) (lastCP cp).
Proof.
intro cp; induction n; [simpl; apply CPPair|].
apply CP_ind; [simpl; reflexivity|].
assert (HEq := IHn (tailCP cp)).
rewrite <- lastCPTl, allButLastCPTl, <- consTailCPTl in HEq; exact HEq.
Qed.

Lemma consTailCPAbl {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) t,
  allButLastCP (consTailCP cp t) = cp.
Proof.
intros cp t; induction n; [simpl; reflexivity|].
apply CP_ind; [simpl; reflexivity|].
rewrite <- IHn, <- consTailCPTl, allButLastCPTl; reflexivity.
Qed.

Lemma consTailCPTlD {T:Type} {n:nat} :
  forall (cp : cartesianPower T n) t,
  tailDefaultCP (consHeadCP t cp) cp = cp.
Proof.
intros cp t; induction n; [simpl; reflexivity|].
induction n; simpl; reflexivity.
Qed.

Lemma consHdTlTlHd {T:Type} {n:nat} :
  forall (F L : T) (X : cartesianPower T n),
  consHeadCP F (consTailCP X L) = consTailCP (consHeadCP F X) L.
Proof.
induction n; [intros F L X; unfold consHeadCP, consTailCP; simpl; reflexivity|].
clear IHn.
induction n; intros F L X; [unfold consHeadCP, consTailCP; simpl; reflexivity|].
apply CP_ind; [simpl; reflexivity|].
rewrite (consHeadCPOK X), consHeadCPTl, consTailCPTl, consHeadCPTl; reflexivity.
Qed.

Lemma consTlHdHdTl {T:Type} {n:nat} :
  forall (A B C : T) (X : cartesianPower T n),
  consHeadCP A (consHeadCP B (consTailCP X C)) =
  consTailCP (consHeadCP A (consHeadCP B X)) C.
Proof.
induction n; [intros A B C X; unfold consHeadCP, consTailCP; simpl; easy|].
clear IHn.
induction n; intros A B C X; [unfold consHeadCP, consTailCP; simpl; easy|].
apply CP_ind; [simpl; reflexivity|].
rewrite (consHeadCPOK X), consHeadCPTl, consTailCPTl, consHeadCPTl, <- IHn.
apply CP_ind; [simpl; reflexivity|].
do 2 (rewrite consHeadCPTl).
apply CP_ind; [simpl; reflexivity|].
rewrite consHeadCPTl, consTailCPTl.
induction n; [simpl; reflexivity|rewrite consHeadCPTl; reflexivity].
Qed.

Definition CPToList {T:Type} {n:nat} (cp : cartesianPower T n) : list T.
Proof.
induction n; [exact nil|].
clear IHn; induction n; [exact (cons cp nil)|].
apply cons; [exact (headCP cp)|apply IHn; exact (tailCP cp)].
Defined.

Definition InCP {T:Type} {n:nat} p (cp : cartesianPower T n) :=
  In p (CPToList cp).

Lemma InCPOK {T:Type} {n:nat} : forall p (cp : cartesianPower T (S (S n))),
  InCP p cp <-> ((p = headCP cp) \/ InCP p (tailCP cp)).
Proof.
intros p cp; unfold InCP; induction n; simpl; split; intros [HIn|HIn];
[left; subst|right|left; subst|right|left; subst|right|left; subst|right]; auto.
Qed.

Lemma lastCPIn {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)), InCP (lastCP cp) cp.
Proof.
unfold InCP; intro cp; induction n; simpl; [tauto|].
assert (HIn := IHn (tailCP cp)); tauto.
Qed.

Definition nthCP {T:Type} {m:nat} (n : nat) (cp : cartesianPower T m)
                 (Default : T) := nth (n-1) (CPToList cp) Default.

Lemma CPToListOK {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  CPToList cp = cons (headCP cp) (CPToList (tailCP cp)).
Proof. reflexivity. Qed.

Lemma CPLHdTlOK {T:Type} {n:nat} : forall (cp : cartesianPower T (S (S n))),
  CPToList cp = ((headCP cp) :: nil) ++ CPToList (tailCP cp).
Proof. induction n; intro cp; simpl; reflexivity. Qed.

Lemma consTailOK {T:Type} {n:nat} : forall (cp : cartesianPower T (S n)) t,
  CPToList (consTailCP cp t) = CPToList cp ++ t :: nil.
Proof.
induction n; intros cp t; [simpl; reflexivity|].
rewrite CPToListOK.
change (headCP (consTailCP cp t) :: CPToList (tailCP (consTailCP cp t)))
  with (headCP cp :: CPToList (consTailCP (tailCP cp) t)).
rewrite IHn; simpl; reflexivity.
Qed.

Lemma InNth {T:Type} {n:nat} :
  forall (cp : cartesianPower T n) (t Default : T),
  InCP t cp -> (exists id, id >= 1 /\ id <= n /\ t = nthCP id cp Default).
Proof.
induction n; intros cp t Default HIn; [unfold InCP in HIn; simpl in HIn; easy|].
induction n.
- exists 1; split; [auto|split; [auto|]].
  unfold nthCP, InCP in *; simpl in *.
  destruct HIn as [HIn|[]]; symmetry; exact HIn.
- clear IHn0.
  apply InCPOK in HIn; destruct HIn as [HIn|HIn].
  + exists 1; unfold nthCP; simpl; intuition auto with arith.
  + destruct (IHn (tailCP cp) t Default HIn) as [id [Hge [Hle HEq]]].
    unfold nthCP in *.
    exists (S id); split; [auto with arith|split; [auto with arith|]].
    rewrite CPLHdTlOK, app_nth2; simpl; rewrite minus_n_0; assumption.
Qed.

Lemma nthFirst {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) (t Default : T),
  t = nthCP 1 cp Default -> t = headCP cp.
Proof. unfold nthCP; induction n; simpl; intros cp t Default Hnth; easy. Qed.

Lemma lengthOfCPToList {T:Type} {n:nat} :
  forall (cp : cartesianPower T n), n = length (CPToList cp).
Proof.
intros cp; induction n; [easy|].
clear IHn; induction n; [easy|apply eq_S, IHn].
Defined.

Lemma consTailCPLast {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) t,
  lastCP (consTailCP cp t) = t.
Proof.
intros cp t; induction n; [simpl; reflexivity|].
rewrite lastCPTl; apply IHn.
Qed.

Lemma nthLast {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) (Default : T),
  lastCP cp = nthCP (S n) cp Default.
Proof.
unfold nthCP; induction n; intros cp Default; [simpl; reflexivity|].
rewrite lastCPTl, (IHn (tailCP cp) Default).
simpl; rewrite minus_n_0; reflexivity.
Qed.

Lemma nthCircPerm1 {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (t Default : T),
  t = nthCP 1 cp Default ->
  t = nthCP (S (S n)) (consTailCP (tailCP cp) (headCP cp)) Default.
Proof.
intros cp t Default Hnth.
apply nthFirst in Hnth; rewrite Hnth; clear Hnth.
unfold nthCP; rewrite consTailOK, app_nth2.
- rewrite <- lengthOfCPToList; simpl; rewrite Nat.sub_diag; reflexivity.
- rewrite <- lengthOfCPToList; simpl; auto with arith.
Qed.

Lemma nthCircPerm1Eq {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (Default : T),
  nthCP 1 cp Default =
  nthCP (S (S n)) (consTailCP (tailCP cp) (headCP cp)) Default.
Proof. intros cp Default; apply nthCircPerm1; reflexivity. Qed.

Lemma nthCircPerm2 {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (t Default : T) id,
  t = nthCP (S (S id)) cp Default -> id <= n ->
  t = nthCP (S id) (consTailCP (tailCP cp) (headCP cp)) Default.
Proof.
induction n; intros cp t Default id Hnth HIn.
- simpl in *.
  destruct id as [|id]; [|destruct (Nat.nle_succ_0 id HIn)].
  unfold nthCP in *; simpl in *; assumption.
- unfold nthCP in *.
  rewrite consTailOK.
  rewrite CPLHdTlOK, app_nth2 in Hnth; [|simpl; auto with arith].
  change (S (S id) - 1 - length (headCP cp :: nil)) with (S id - 1) in Hnth.
  rewrite app_nth1; [assumption|].
  rewrite <- lengthOfCPToList.
  simpl; rewrite minus_n_0.
  apply Nat.lt_succ_r; assumption.
Qed.

Lemma nthCircPerm2Eq {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (Default : T) id,
  id <= n ->
  nthCP (S (S id)) cp Default =
  nthCP (S id) (consTailCP (tailCP cp) (headCP cp)) Default.
Proof. intros cp Default id Hle; apply nthCircPerm2; easy. Qed.

Lemma nthCPTlOK {T:Type} {m:nat} :
  forall (cp : cartesianPower T (S (S m))) (Default : T) n,
  nthCP (S n) (tailCP cp) Default = nthCP (S (S n)) cp Default.
Proof.
induction m; intros cp Default n;
  [induction n; unfold nthCP; simpl; reflexivity|].
destruct (le_lt_dec n (S m)) as [Hnm|Hnm].
- rewrite (nthCircPerm2Eq cp Default n Hnm).
  unfold nthCP.
  rewrite consTailOK, app_nth1; [reflexivity|].
  rewrite <- lengthOfCPToList.
  simpl; rewrite minus_n_0.
  apply Nat.lt_succ_r; assumption.
- unfold nthCP.
  rewrite nth_overflow, nth_overflow; [reflexivity|..].
  + rewrite <- lengthOfCPToList; simpl; auto with arith.
  + rewrite <- lengthOfCPToList; simpl; rewrite minus_n_0; auto with arith.
Qed.

Lemma nthEqOK {T:Type} {m:nat} :
  forall (cp1 cp2 : cartesianPower T (S m)) (Default : T),
  (forall n, nthCP n cp1 Default = nthCP n cp2 Default) -> cp1 = cp2.
Proof.
induction m; intros cp1 cp2 Default Hnth.
- assert (Hnth1 := Hnth 1).
  unfold nthCP in Hnth1; simpl in Hnth1; assumption.
- apply CP_ind.
  + assert (Hnth1 := Hnth 1).
    unfold nthCP in Hnth1; simpl in Hnth1; assumption.
  + apply IHm with Default.
    intro n; destruct n as [|n].
    * assert (Hnth2 := Hnth 2).
      unfold nthCP in *.
      do 2 (rewrite CPLHdTlOK in Hnth2).
      simpl; assumption.
    * do 2 (rewrite nthCPTlOK).
      apply Hnth.
Qed.

Lemma consTailPerm  {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  Permutation.Permutation (CPToList cp)
                          (CPToList (consTailCP (tailCP cp) (headCP cp))).
Proof.
intro cp.
rewrite CPLHdTlOK, consTailOK.
apply Permutation.Permutation_app_comm.
Qed.

Definition ListToCP {T : Type} (l : list T) (Default : T)
                    : cartesianPower T (length l).
Proof.
induction l.
exact Default.
induction l.
exact a.
clear IHl0.
split.
exact a.
unfold cartesianPower in IHl.
simpl in IHl.
rewrite minus_n_0 in IHl.
exact IHl.
Defined.

Fixpoint circPermNCP {T:Type} {m:nat} (n : nat)
                     (cp : cartesianPower T (S (S m))) :=
  match n with
  | 0 => cp
  | S p => circPermNCP p (consTailCP (tailCP cp) (headCP cp))
  end.

Lemma circPermNCP0 {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  cp = circPermNCP 0 cp.
Proof.
simpl; reflexivity.
Qed.

Lemma circPermNCPOK {T:Type} {m:nat} :
  forall (n : nat) (cp : cartesianPower T (S (S m))),
  circPermNCP (S n) cp = circPermNCP n (consTailCP (tailCP cp) (headCP cp)).
Proof.
unfold circPermNCP; reflexivity.
Qed.

Lemma nthCircPermNAny {T:Type} {m:nat} :
  forall (cp : cartesianPower T (S (S m))) (Default : T) id n,
  id + n <= S m ->
  nthCP (S id + n) cp Default = nthCP (S id) (circPermNCP n cp) Default.
Proof.
intros cp Default id n Hle; revert cp; induction n; intro cp;
  [rewrite plus_n_0; simpl; reflexivity|].
rewrite circPermNCPOK.
assert (Hle' : id + n <= m)
  by (apply le_S_n; transitivity (id + S n); auto with arith).
rewrite <- IHn; [|auto with arith].
rewrite <- plus_n_Sm.
apply nthCircPerm2Eq; assumption.
Qed.

Lemma circPermNIdFirst {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (Default : T),
  nthCP 1 cp Default = nthCP 1 (circPermNCP (S (S n)) cp) Default.
Proof.
intros cp Default.
rewrite nthCircPerm1Eq.
assert (HEq := nthCircPermNAny (consTailCP (tailCP cp) (headCP cp))
                               Default 0 (S n) (le_n (S n))).
change (1 + S n) with (S (S n)) in HEq.
rewrite HEq; symmetry; rewrite circPermNCPOK; reflexivity.
Qed.

Lemma circPermNConsTlOK {T:Type} {m:nat} :
  forall (n : nat) (cp : cartesianPower T (S (S m))),
  consTailCP (tailCP (circPermNCP n cp)) (headCP (circPermNCP n cp)) =
  circPermNCP n (consTailCP (tailCP cp) (headCP cp)).
Proof.
intros n; induction n; intro cp; [simpl; reflexivity|].
symmetry; rewrite circPermNCPOK, <- IHn, <- circPermNCPOK; reflexivity.
Qed.

Lemma circPermPerm {T:Type} {m:nat} :
  forall (n : nat) (cp : cartesianPower T (S (S m))),
  circPermNCP (S (S (S n))) cp = circPermNCP 1 (circPermNCP (S (S n)) cp).
Proof.
intros n cp.
rewrite circPermNCPOK.
symmetry; rewrite circPermNCPOK, <- circPermNCP0.
apply circPermNConsTlOK.
Qed.

Lemma nthCP01 {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) Default,
  nthCP 0 cp Default = nthCP 1 cp Default.
Proof.
reflexivity.
Qed.

Lemma circPermNIdAux {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))) (Default : T),
  cp = circPermNCP (S (S n)) cp.
Proof.
intros cp Default.
apply nthEqOK with Default.
intro m.
destruct (le_lt_dec m (S (S n))) as [Hmn|Hmn].
- revert cp; induction m; intro cp;
    [do 2 (rewrite nthCP01); apply circPermNIdFirst|].
  clear IHm.
  revert cp; induction m; intro cp; [apply circPermNIdFirst|].
  rewrite nthCircPerm2Eq; [|do 2 (apply le_S_n); assumption].
  rewrite IHm; [|auto with arith]; clear IHm.
  rewrite <- circPermNCPOK, circPermPerm.
  rewrite <- nthCircPermNAny; [|rewrite plus_n_1; auto with arith].
  rewrite plus_n_1; reflexivity.
- destruct m as [|m]; [destruct (Nat.nlt_0_r (S (S n)) Hmn)|].
  unfold nthCP.
  rewrite nth_overflow, nth_overflow; [reflexivity|..];
    rewrite <- lengthOfCPToList; simpl; rewrite minus_n_0;
    apply Nat.lt_succ_r; assumption.
Qed.

Lemma circPermNId {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  cp = circPermNCP (S (S n)) cp.
Proof.
intro cp.
apply circPermNIdAux, (headCP cp).
Qed.

Lemma circPermNConsOK {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S n)) (t1 t2 : T),
  circPermNCP (S n) (consTailCP (consTailCP cp t1) t2) =
  consHeadCP t1 (consHeadCP t2 cp).
Proof.
induction n; intros cp t1 t2; [simpl; reflexivity|].
clear IHn.
rewrite (circPermNId (consHeadCP t1 (consHeadCP t2 cp))).
symmetry; rewrite 2 circPermNCPOK.
reflexivity.
Qed.

Lemma listInd {T : Type} : forall n (l l' : list T) Default,
  length l = (S n) ->
  length l' = (S n) ->
  hd Default l = hd Default l' ->
  tl l = tl l' ->
  l = l'.
Proof.
intros n [|a l] [|a' l'] Default Hl Hl' Hhd Htl; simpl in *;
  [discriminate..|subst; reflexivity].
Qed.

Lemma CPLHd {T : Type} :
  forall (a : T) l Default,
  hd Default (CPToList (ListToCP (a :: l) Default)) = a.
Proof.
intros a [|b l] Default; simpl; reflexivity.
Qed.

Lemma ListToCPTl {T : Type} :
  forall (a a0 : T) l (Ha0l : (S (length l)) = length (a0  :: l))
         Haa0l Default,
  tailCPbis (length (a :: a0 :: l)) (length (a :: l))
            (ListToCP (a :: a0 :: l) Default) Haa0l Ha0l =
  ListToCP (a0 :: l) Default.
Proof.
intros a a0 l Ha0l Haa0l Default.
simpl in *.
unfold tailCPbis, tailCP.
repeat (elim_eq_rect; simpl).
induction l; simpl; reflexivity.
Qed.

Lemma CPToListTl1 {T : Type} :
  forall (a a0 : T) l (cp : cartesianPower T (length (a :: a0 :: l))),
  tl (CPToList cp) = CPToList (tailCP cp).
Proof.
simpl; reflexivity.
Qed.

Lemma CPToListTl2 {T : Type} {n : nat} :
  forall (cp : cartesianPower T (S (S n))),
  tl (CPToList cp) = CPToList (tailCP cp).
Proof.
intro cp; induction n; [simpl; reflexivity|].
apply listInd with (S n) (fst cp); [| |simpl; reflexivity..].
- apply eq_add_S; rewrite (lengthOfCPToList cp); simpl; reflexivity.
- rewrite (lengthOfCPToList (tailCP cp)); reflexivity.
Qed.

Lemma CPCPL {T : Type} :
  forall (a : T) l (cp1 : cartesianPower T (length (a :: l)))
  (cp2 : cartesianPower T (S(length l))),
  cp1 = cp2 -> CPToList cp1 = CPToList cp2.
Proof.
intros a l cp1 cp2 H; subst; reflexivity.
Qed.

Lemma CPLCP {T : Type} {n : nat} :
  forall (cp1 cp2 : cartesianPower T (S n)),
  CPToList cp1 = CPToList cp2 -> cp1 = cp2.
Proof.
induction n; intros cp1 cp2 HCPL; [simpl in *; injection HCPL; auto|].
do 2 (rewrite CPToListOK in HCPL).
injection HCPL; intros Htl Hhd.
apply CP_ind; [assumption|apply IHn, Htl].
Qed.

Lemma CPLRec {T : Type} :
  forall (a : T) l Default,
  (a :: (CPToList (ListToCP l Default))) = CPToList (ListToCP (a :: l) Default).
Proof.
intros a l Default.
assert (Hl : length (a :: CPToList (ListToCP l Default)) = S (length l))
  by (simpl; apply eq_S, eq_sym, lengthOfCPToList).
assert (Hal := eq_sym (lengthOfCPToList (ListToCP (a :: l) Default))).
apply listInd with (length l) Default;
  [assumption..|rewrite CPLHd; reflexivity|].
change (tl (a :: CPToList (ListToCP l Default)))
  with (CPToList (ListToCP l Default)).
destruct l as [|a0 l]; [simpl; reflexivity|].
rewrite (CPToListTl1 a a0 l (ListToCP (a :: a0 :: l) Default)).
apply (CPCPL a0 l (ListToCP (a0 :: l) Default)
             (tailCP (ListToCP (a :: a0 :: l) Default))).
assert (Ha0l : (S (length l)) = length (a0  :: l)) by (simpl; reflexivity).
assert (Haa0l : (S (S (length l))) = length (a :: a0  :: l))
  by (simpl; reflexivity).
rewrite <- (ListToCPTl a a0 l Ha0l Haa0l Default).
unfold tailCPbis.
repeat (elim_eq_rect; simpl); reflexivity.
Qed.

Lemma CPLOK {T : Type} : forall (l : list T) Default,
  CPToList (ListToCP l Default) = l.
Proof.
intros l Default; induction l; [simpl; reflexivity|].
rewrite <- CPLRec, IHl; reflexivity.
Qed.

Definition fixLastCP {T:Type} {n:nat}
                     (appPred : cartesianPower T (S (S n)) -> Prop) (t : T)
                     : cartesianPower T (S n) -> Prop.
Proof.
intro cp.
apply appPred.
exact (consTailCP cp t).
Defined.

Lemma fixLastCPOK {T:Type} {n:nat} :
  forall (appPred : cartesianPower T (S (S n)) -> Prop)
         (cp : cartesianPower T (S n)) (t : T),
  appPred (consTailCP  cp t) = (fixLastCP appPred t) cp.
Proof.
intros appPred cp; unfold fixLastCP; reflexivity.
Qed.

Definition app {T:Type} {n:nat} (pred : arity T n) (cp : cartesianPower T n)
               : Prop.
Proof.
induction n; [apply pred|clear IHn].
induction n; [exact (pred cp)|exact (IHn (pred (headCP cp)) (tailCP cp))].
Defined.

Definition app_n_1 {T:Type} {n:nat} (pred : arity T (S n))
                   (cp : cartesianPower T n) (x : T) : Prop.
Proof.
induction n; [exact (pred x)|clear IHn].
induction n; [exact (pred cp x)|exact (IHn (pred (headCP cp)) (tailCP cp))].
Defined.

Lemma app_n_1_app {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T)
         (cpp : cartesianPower T (S n)) (cpt : cartesianPower T (S (S n))),
    app_n_1 pred cpp x -> allButLastCP cpt = cpp -> lastCP cpt = x ->
    app pred cpt.
Proof.
intros pred x cpp cpt Happ Habl Hlast.
induction n; [simpl in *; rewrite Habl, Hlast; apply Happ|].
apply IHn with (tailCP cpp); clear IHn.
- unfold app_n_1 in *.
  assert (Hfst : (fst cpt) = fst (cpp))
    by (rewrite <- Habl; simpl; reflexivity).
  simpl in *; rewrite Hfst; apply Happ.
- rewrite <- Habl.
  induction n; [simpl; reflexivity|apply CP_ind; simpl; reflexivity].
- rewrite <- Hlast.
  induction n; simpl; reflexivity.
Qed.

Lemma app_app_n_1 {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T) (cpp : cartesianPower T (S n))
         (cpt : cartesianPower T (S (S n))),
  app pred cpt -> allButLastCP cpt = cpp -> lastCP cpt = x ->
  app_n_1 pred cpp x.
Proof.
intros pred x cpp cpt Happ Habl Hlast.
induction n; [simpl in *; rewrite <- Habl, <- Hlast; apply Happ|].
apply IHn with (tailCP cpt); clear IHn.
- unfold app in *.
  assert (Hfst : (fst cpt) = fst (cpp))
    by (rewrite <- Habl; simpl; reflexivity).
  simpl in *; rewrite <- Hfst; apply Happ.
- rewrite <- Habl.
  induction n; [simpl; reflexivity|apply CP_ind; simpl; reflexivity].
- rewrite <- Hlast.
  induction n; simpl; reflexivity.
Qed.

Lemma app_n_1_app_eq {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T) (cpp : cartesianPower T (S n))
         (cpt : cartesianPower T (S (S n))),
  allButLastCP cpt = cpp -> lastCP cpt = x ->
  (app pred cpt <-> app_n_1 pred cpp x).
Proof.
intros pred x cpp cpt Habl Hlast; split; intro Happ;
  [apply (app_app_n_1 pred x cpp cpt Happ Habl Hlast)
  |apply (app_n_1_app pred x cpp cpt Happ Habl Hlast)].
Qed.

Definition app_1_n {T:Type} {n:nat} (pred : arity T (S n)) (x : T)
                   (cp : cartesianPower T n) : Prop.
Proof.
induction n; [exact (pred x)|clear IHn].
induction n; [exact (pred x cp)|clear IHn].
assert (newPred : arity T (S n)) by (exact (pred x (headCP cp))).
exact (app newPred (tailCP cp)).
Defined.

Lemma app_1_n_app {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T) (cpp : cartesianPower T (S n))
         (cpt : cartesianPower T (S (S n))),
  app_1_n pred x cpp -> headCP cpt = x -> tailCP cpt = cpp ->
  app pred cpt.
Proof.
intros pred x cpp cpt Happ Hhd Htl.
induction n; simpl in *; rewrite Hhd, Htl; apply Happ.
Qed.

Lemma app_app_1_n {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T) (cpp : cartesianPower T (S n))
         (cpt : cartesianPower T (S (S n))),
  app pred cpt -> headCP cpt = x -> tailCP cpt = cpp ->
  app_1_n pred x cpp.
Proof.
intros pred x cpp cpt Happ Hhd Htl.
induction n; simpl in *; rewrite <- Hhd, <- Htl; apply Happ.
Qed.

Lemma app_1_n_app_eq {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x : T) (cpp : cartesianPower T (S n))
         (cpt : cartesianPower T (S (S n))),
  headCP cpt = x -> tailCP cpt = cpp ->
  (app pred cpt <-> app_1_n pred x cpp).
Proof.
intros pred x cpp cpt Hhd Htl; split; intro Happ;
  [apply (app_app_1_n pred x cpp cpt Happ Hhd Htl)
  |apply (app_1_n_app pred x cpp cpt Happ Hhd Htl)].
Qed.

Definition app_2_n {T:Type} {n:nat} (pred : arity T (S (S n))) (x1 x2 : T)
                   (cp : cartesianPower T n) : Prop.
Proof. exact (app (pred x1 x2) cp). Defined.

Lemma app_2_n_app {T:Type} {n:nat} :
  forall (pred : arity T (S (S (S n)))) (x1 x2 : T)
  (cpp : cartesianPower T (S n)) (cpt : cartesianPower T (S (S (S n)))),
  app_2_n pred x1 x2 cpp -> headCP cpt = x1 -> headCP (tailCP cpt) = x2 ->
  tailCP (tailCP cpt) = cpp ->
  app pred cpt.
Proof.
intros pred x1 x2 cpp cpt Happ Hhd1 Hhd2 Htl.
induction n; simpl in *; rewrite Hhd1, Hhd2, Htl; apply Happ.
Qed.

Lemma app_2_n_app_default {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x1 x2 : T)
  (cpp Default : cartesianPower T n) (cpt : cartesianPower T (S (S n))),
  app_2_n pred x1 x2 cpp -> headCP cpt = x1 ->
  headCP (tailCP cpt) = x2 ->
  tailDefaultCP (tailCP cpt) Default = cpp ->
  app pred cpt.
Proof.
intros pred x1 x2 cpp Default cpt Happ Hhd1 Hhd2 Htl.
induction n; simpl in *; rewrite Hhd1, Hhd2; [|rewrite Htl]; apply Happ.
Qed.

Lemma app_app_2_n {T:Type} {n:nat} :
  forall (pred : arity T (S (S (S n)))) (x1 x2 : T)
  (cpp : cartesianPower T (S n)) (cpt : cartesianPower T (S (S (S n)))),
  app pred cpt -> headCP cpt = x1 -> headCP (tailCP cpt) = x2 ->
  tailCP (tailCP cpt) = cpp ->
  app_2_n pred x1 x2 cpp.
Proof.
intros pred x1 x2 cpp cpt Happ Hhd1 Hhd2 Htl.
induction n; simpl in *; rewrite <- Hhd1, <- Hhd2, <- Htl; apply Happ.
Qed.

Lemma app_app_2_n_default {T:Type} {n:nat} :
  forall (pred : arity T (S (S n))) (x1 x2 : T)
  (cpp Default : cartesianPower T n) (cpt : cartesianPower T (S (S n))),
  app pred cpt -> headCP cpt = x1 -> headCP (tailCP cpt) = x2 ->
  tailDefaultCP (tailCP cpt) Default = cpp ->
  app_2_n pred x1 x2 cpp.
Proof.
intros pred x1 x2 cpp Default cpt Happ Hhd1 Hhd2 Htl.
induction n; simpl in *; rewrite <- Hhd1, <- Hhd2, <- Htl; apply Happ.
Qed.

Lemma app_2_n_app_eq {T:Type} {n:nat} :
  forall (pred : arity T (S (S (S n)))) (x1 x2 : T)
  (cpp : cartesianPower T (S n)) (cpt : cartesianPower T (S (S (S n)))),
  headCP cpt = x1 -> headCP (tailCP cpt) = x2 -> tailCP (tailCP cpt) = cpp ->
  (app pred cpt <-> app_2_n pred x1 x2 cpp).
Proof.
intros pred x1 x2 cpp cpt Hhd1 Hhd2 Htl; split; intro Happ;
  [apply (app_app_2_n pred x1 x2 cpp cpt Happ Hhd1 Hhd2 Htl)
  |apply (app_2_n_app pred x1 x2 cpp cpt Happ Hhd1 Hhd2 Htl)].
Qed.

Lemma PermOKAux {T : Type} {m : nat} :
  forall (appPred : (cartesianPower T (S (S m))) -> Prop) n,
  (forall (A : T) (X : cartesianPower T (S m)),
     appPred (consHeadCP A X) -> appPred (consTailCP X A)) ->
  forall (X : cartesianPower T (S (S m))),
          appPred X -> appPred (circPermNCP n X).
Proof.
intros appPred n HPerm.
induction n; [simpl; auto|].
intros X HappPred.
assert (Happ : appPred (circPermNCP n X)) by (apply IHn; assumption).
rewrite consHeadCPOK in Happ; apply HPerm in Happ.
rewrite circPermNCPOK, <- circPermNConsTlOK; assumption.
Qed.

Lemma CPToListConsHd {T:Type} {n:nat} :
  forall (t : T) (cp : cartesianPower T n),
  CPToList (consHeadCP t cp) = t :: CPToList cp.
Proof.
intros t cp; destruct n; [reflexivity|].
rewrite CPToListOK, consHeadCPHd, consHeadCPTl; reflexivity.
Qed.

Lemma CPSplit2 {T:Type} {n:nat} :
  forall (cp : cartesianPower T (S (S n))),
  exists a b (X : cartesianPower T n), cp = consHeadCP a (consHeadCP b X).
Proof.
intro cp; destruct n.
- exists (fst cp), (snd cp), (fst cp); apply CPPair.
- exists (headCP cp), (headCP (tailCP cp)), (tailCP (tailCP cp)).
  rewrite <- consHeadCPOK; apply consHeadCPOK.
Qed.

Lemma PermOK {T : Type} {n : nat} :
  forall (cp1 cp2 : cartesianPower T (S (S n)))
         (appPred : (cartesianPower T (S (S n))) -> Prop),
  (forall (A : T) (X : cartesianPower T (S n)),
    appPred (consHeadCP A X) -> appPred (consTailCP X A)) ->
  (forall (A B : T) (X : cartesianPower T n),
    appPred (consHeadCP A (consHeadCP B X)) ->
    appPred (consHeadCP B (consHeadCP A X))) ->
  appPred cp1 ->
  Permutation.Permutation (CPToList cp1) (CPToList cp2) ->
  appPred cp2.
Proof.
intros cp1 cp2 appPred pred_perm_1 pred_perm_2 Hpred HPerm.
set (P := fun l => forall cp : cartesianPower T (S (S n)),
                   CPToList cp = l -> appPred cp).
assert (HRot1 : forall x l, P (x :: l) -> P (l ++ x :: nil)).
  {
  intros x l HP cp Hcp.
  rewrite (consTailCPOK cp) in Hcp |- *; rewrite consTailOK in Hcp.
  apply app_inj_tail in Hcp; destruct Hcp as [Hl Hx].
  rewrite Hx; apply pred_perm_1, HP.
  rewrite CPToListConsHd, Hl; reflexivity.
  }
assert (HRot : forall l1 l2, P (l1 ++ l2) -> P (l2 ++ l1)).
  {
  intro l1; induction l1 as [|x l1 IHl1]; intros l2 HP;
    [rewrite app_nil_r; exact HP|].
  assert (HP' := HRot1 x (l1 ++ l2) HP).
  rewrite <- app_assoc in HP'; apply IHl1 in HP'.
  rewrite <- app_assoc in HP'; exact HP'.
  }
assert (HSwap : forall a b l, P (a :: b :: l) -> P (b :: a :: l)).
  {
  intros a b l HP cp Hcp.
  destruct (CPSplit2 cp) as [a' [b' [X HX]]]; rewrite HX in Hcp |- *.
  rewrite 2 CPToListConsHd in Hcp.
  injection Hcp; intros Hl Ha Hb; subst a' b'.
  apply pred_perm_2, HP; rewrite 2 CPToListConsHd, Hl; reflexivity.
  }
assert (HP : Morphisms.Proper (Morphisms.respectful
                                 (Permutation.Permutation (A:=T))
                                 Basics.impl) P).
  {
  apply Permutation.Permutation_morph_transp.
  intros a b l1 l2 HP.
  apply HRot in HP; apply (HSwap a b (l2 ++ l1)) in HP.
  apply (HRot (b :: a :: l2) l1) in HP; exact HP.
  }
apply (HP (CPToList cp1) (CPToList cp2) HPerm); [|reflexivity].
intros cp Hcp; rewrite (CPLCP cp cp1 Hcp); exact Hpred.
Qed.

Lemma lengthNilOK {A : Type} : forall (l : list A),
  length l = 0 -> l = nil.
Proof.
intros [|a l] Hlength; [reflexivity|discriminate].
Qed.

Lemma NoDupOK {A : Type} : forall (l l' : list A),
  incl l l' ->
  length l = length l' ->
  NoDup l ->
  Permutation.Permutation l l'.
Proof.
intro l; induction l as [|a l IHl]; intros l' Hincl Hlength HNoDup.
- simpl in Hlength.
  rewrite (lengthNilOK l' (eq_sym Hlength)).
  apply Permutation.perm_nil.
- destruct l' as [|a' l']; [simpl in Hlength; discriminate|].
  assert (HIn := Hincl a (in_eq a l)).
  apply in_split in HIn.
  destruct HIn as [l1 [l2 Hl']].
  rewrite Hl' in *.
  apply Permutation.Permutation_cons_app, IHl.
  + intros e HIn.
    assert (HIn' := Hincl e (in_cons a e l HIn)).
    apply in_app_or in HIn'.
    destruct HIn' as [HIn'|[HIn'|HIn']]; [apply in_or_app; auto| |].
    * subst; apply (NoDup_remove_2 nil l e) in HNoDup; contradiction.
    * apply in_or_app; auto.
  + rewrite length_app; rewrite length_app in Hlength.
    simpl in Hlength; rewrite <- plus_n_Sm in Hlength.
    apply eq_add_S; assumption.
  + apply (NoDup_remove_1 nil l a); assumption.
Qed.

Lemma NoDup_dec {A : Type} : forall (l : list A),
  (forall x y : A, {x = y} + {x <> y}) ->
  NoDup l \/ ~ NoDup l.
Proof.
intros l HDec.
induction l as [|a l IHl]; [left; apply NoDup_nil|].
destruct IHl as [HNoDup|HDup].
- destruct (in_dec HDec a l) as [HIn|HIn].
  + right; intro HNoDup'.
    apply (NoDup_remove_2 nil l a) in HNoDup'; contradiction.
  + left; apply NoDup_cons; assumption.
- right; intro HNoDup; apply HDup.
  apply (NoDup_remove_1 nil l a); assumption.
Qed.

Lemma NotNoDupDup {A : Type} : forall (l : list A),
  (forall x y : A, {x = y} + {x <> y}) ->
  ~ NoDup l->
  exists e l1 l2, l = l1 ++ e :: l2 /\ In e (l1 ++ l2).
Proof.
intros l HDec.
induction l as [|a l IHl]; intro HDup; [destruct (HDup (NoDup_nil A))|].
destruct (in_dec HDec a l) as [HIn|HIn]; [exists a, nil, l; auto|].
destruct (NoDup_dec l HDec) as [HNoDup|HDup'];
  [exfalso; apply HDup, NoDup_cons; assumption|].
destruct (IHl HDup') as [e [l1 [l2 [HEq HIn']]]].
exists e, (a :: l1), l2; simpl; split; [rewrite HEq; reflexivity|].
right; assumption.
Qed.

Definition pred_conj_aux {T:Type} {n:nat} (pred : arity T (S n)) (m : nat)
                         (cp : cartesianPower T (S m))
                         (cpwd : cartesianPower T n) : Prop.
Proof.
induction m.
exact (app_1_n pred cp cpwd).
exact ((app_1_n pred (headCP cp) cpwd) /\ IHm (tailCP cp)).
Defined.

Lemma pcaHdTl {T:Type} {n:nat} : forall (pred : arity T (S n)) m cp cpwd,
  pred_conj_aux pred (S m) cp cpwd =
  (app_1_n pred (headCP cp) cpwd /\ pred_conj_aux pred m (tailCP cp) cpwd).
Proof.
unfold pred_conj_aux, nat_rect; reflexivity.
Qed.

Definition pred_conj {T:Type} {n:nat} (pred : arity T (S n))
                     (cp : cartesianPower T (S n))
                     (cpwd : cartesianPower T n) : Prop.
Proof.
exact (pred_conj_aux pred n cp cpwd).
Defined.