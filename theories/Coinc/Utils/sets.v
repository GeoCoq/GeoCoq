From Stdlib Require Export MSets.
From Stdlib Require Import Arith.
From Stdlib Require Import NArith.
From Stdlib Require Import Notations.
From Stdlib Require Import Sorting.
From Stdlib Require Import Lia.
Require Export GeoCoq.Coinc.tactics_axioms.

(** We choose to use lists as it is as fast as AVLs for a limited number of
    points but they are easier to debug. *)

Module S := MSetList.Make PositiveOrderedTypeBits.

Module SWP := WPropertiesOn PositiveOrderedTypeBits S.

Module SetOfSetsOfPositiveOrderedType <: OrderedType.

  Definition t := S.t.

  Definition eq := S.Equal.

  Lemma eq_equiv : Equivalence eq.
  Proof.
  split; [intros x; reflexivity
         |intros x y Hxy; symmetry; exact Hxy
         |intros x y z Hxy Hyz; etransitivity; eassumption].
  Qed.

  Definition eqb := S.equal.

  Definition eqb_eq := S.equal_spec.

  Include HasEqBool2Dec.

  Definition lt := S.lt.

  #[global] Instance lt_compat : Proper (eq==>eq==>iff) lt.
  Proof. apply S.lt_compat. Qed.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof. apply S.lt_strorder. Qed.

  Definition compare := S.compare.

  Definition compare_spec := S.compare_spec.

End SetOfSetsOfPositiveOrderedType.

Module SS := MSetList.Make SetOfSetsOfPositiveOrderedType.

Definition fstpp (pair : (positive * positive)) :=
  match pair with
    |(a,b) => Pos.min a b
  end.

Definition sndpp (pair : (positive * positive)) :=
  match pair with
    |(a,b) => Pos.max a b
  end.

Module SetOfPairsOfPositiveOrderedType <: OrderedType.

  Definition t:= (positive * positive).

  Definition eq (t1 t2 : t) :=
    Pos.eq (fstpp(t1)) (fstpp(t2)) /\ Pos.eq (sndpp(t1)) (sndpp(t2)).

  Lemma eq_equiv : Equivalence eq.
  Proof.
  split; repeat intros []; split; congruence.
  Qed.

  Definition eqb (t1 t2 : t) :=
    Pos.eqb (fstpp(t1)) (fstpp(t2)) && Pos.eqb (sndpp(t1)) (sndpp(t2)).

  Lemma eqb_eq : forall t1 t2, eqb t1 t2 = true <-> eq t1 t2.
  Proof.
  intros t1 t2; unfold eqb, eq.
  rewrite andb_true_iff, 2 Pos.eqb_eq; reflexivity.
  Qed.

  Include HasEqBool2Dec.

  Definition lt (t1 t2 : t) :=
    let ft1 := fstpp(t1) in
    let ft2 := fstpp(t2) in
    let st1 := sndpp(t1) in
    let st2 := sndpp(t2) in
    if Pos.eqb ft1 ft2 then Pos.lt st1 st2
                       else Pos.lt ft1 ft2.

  Lemma lt_irrefl : Irreflexive lt.
  Proof.
  intros x Hx; unfold lt in Hx; rewrite Pos.eqb_refl in Hx.
  apply (Pos.lt_irrefl _ Hx).
  Qed.

  Lemma lt_antiref : forall x, ~ lt x x.
  Proof.
  apply lt_irrefl.
  Qed.

  Lemma lt_trans : Transitive lt.
  Proof.
  intros x y z; unfold lt.
  destruct (Pos.eqb_spec (fstpp x) (fstpp y)) as [Hxy|Hxy];
    destruct (Pos.eqb_spec (fstpp y) (fstpp z)) as [Hyz|Hyz];
    destruct (Pos.eqb_spec (fstpp x) (fstpp z)) as [Hxz|Hxz]; intros H1 H2;
    solve [congruence
          |eapply Pos.lt_trans; eassumption
          |exfalso; apply (Pos.lt_irrefl (fstpp x)); rewrite Hxz at 2;
           eapply Pos.lt_trans; eassumption].
  Qed.

  #[global] Instance lt_compat : Proper (eq==>eq==>iff) lt.
  Proof.
  intros x y [HXYF HXYS] x' y' [HX'Y'F HX'Y'S]; unfold lt, Pos.eq in *.
  rewrite HXYF, HXYS, HX'Y'F, HX'Y'S; reflexivity.
  Qed.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof.
  apply Build_StrictOrder; [apply lt_irrefl|apply lt_trans].
  Qed.

  Definition compare t1 t2 :=
    let ft1 := fstpp(t1) in
    let ft2 := fstpp(t2) in
    let st1 := sndpp(t1) in
    let st2 := sndpp(t2) in
    match (Pos.compare ft1 ft2) with
      | Lt => Lt
      | Eq => Pos.compare st1 st2
      | Gt => Gt
    end.

  Lemma compare_spec : forall t1 t2, CompSpec eq lt t1 t2 (compare t1 t2).
  Proof.
  intros t1 t2; unfold compare, eq, lt; cbv zeta.
  destruct (Pos.compare_spec (fstpp t1) (fstpp t2)) as [HF|HF|HF]; simpl.
  - destruct (Pos.compare_spec (sndpp t1) (sndpp t2)) as [HS|HS|HS].
    + apply CompEq; exact (conj HF HS).
    + apply CompLt; cbv beta; rewrite HF, Pos.eqb_refl; exact HS.
    + apply CompGt; cbv beta; rewrite HF, Pos.eqb_refl; exact HS.
  - apply CompLt; cbv beta.
    destruct (Pos.eqb_spec (fstpp t1) (fstpp t2)) as [Heq|_];
      [rewrite Heq in HF; destruct (Pos.lt_irrefl _ HF)|exact HF].
  - apply CompGt; cbv beta.
    destruct (Pos.eqb_spec (fstpp t2) (fstpp t1)) as [Heq|_];
      [rewrite Heq in HF; destruct (Pos.lt_irrefl _ HF)|exact HF].
  Qed.

End SetOfPairsOfPositiveOrderedType.

Module SP := MSetList.Make SetOfPairsOfPositiveOrderedType.

Module SPWP := WPropertiesOn SetOfPairsOfPositiveOrderedType SP.

Module SetOfSetsOfPairsOfPositiveOrderedType <: OrderedType.

  Definition t := SP.t.

  Definition eq := SP.Equal.

  Definition eq_equiv := SP.eq_equiv.

  Definition eqb := SP.equal.

  Definition eqb_eq := SP.equal_spec.

  Definition lt := SP.lt.

  #[global] Instance lt_compat : Proper (eq==>eq==>iff) lt.
  Proof. apply SP.lt_compat. Qed.

  #[global] Instance lt_strorder : StrictOrder lt.
  Proof. apply SP.lt_strorder. Qed.

  Definition compare := SP.compare.

  Definition compare_spec := SP.compare_spec.

  Definition eq_dec := SP.eq_dec.

End SetOfSetsOfPairsOfPositiveOrderedType.

Module SSP := MSetList.Make SetOfSetsOfPairsOfPositiveOrderedType.

Module PosOrder <: TotalLeBool.

  Definition t := positive.

  Definition leb := Pos.leb.

  Lemma leb_total : forall p1 p2,
    leb p1 p2 = true \/ leb p2 p1 = true.
  Proof.
  intros p1 p2; unfold leb; rewrite 2 Pos.leb_le.
  destruct (Pos.lt_total p1 p2) as [Hlt|[Heq|Hlt]]; [left|left|right]; lia.
  Qed.

  Lemma leb_dec : forall p1 p2,
    leb p1 p2 = true \/ leb p1 p2 = false.
  Proof.
  intros p1 p2; destruct (leb p1 p2); [left|right]; reflexivity.
  Qed.

End PosOrder.

Module Import PosSort := Sort PosOrder.

Definition OCPAux {n : nat} (cp : cartesianPower positive (S (S n))) :=
  (PosSort.sort (CPToList cp)).

Lemma OCPALengthOK {n : nat} :
  forall (cp : cartesianPower positive (S (S n))),
  (length (OCPAux cp)) = (S (S n)).
Proof.
intro cp.
unfold OCPAux.
assert (HPerm := Permuted_sort (CPToList cp)).
apply Permutation.Permutation_length in HPerm.
rewrite <- HPerm.
apply eq_sym.
apply lengthOfCPToList.
Defined.

Lemma OCPSortedTl :
  forall (l : list positive),
  StronglySorted (fun x x0 : positive => is_true (x <=? x0)%positive) l ->
  StronglySorted (fun x x0 : positive => is_true (x <=? x0)%positive) (tl l).
Proof.
intros [|a l] HSorted; simpl; [apply SSorted_nil|].
apply StronglySorted_inv in HSorted; destruct HSorted as [HSorted _].
exact HSorted.
Qed.

Lemma PermSorted : forall (l l' : list positive),
  Permutation.Permutation l l' ->
  StronglySorted (fun x x0 : positive => is_true (x <=? x0)%positive) l ->
  StronglySorted (fun x x0 : positive => is_true (x <=? x0)%positive) l' ->
  l = l'.
Proof.
intro l; induction l as [|a l IHl]; intros [|b l'] HPerm Hl Hl'.
- reflexivity.
- apply Permutation.Permutation_nil_cons in HPerm; contradiction.
- apply Permutation.Permutation_sym, Permutation.Permutation_nil_cons in HPerm.
  contradiction.
- assert (Hab : a = b).
    {
    assert (HIna : In a (b :: l'))
      by (apply Permutation.Permutation_in with (a :: l);
          [assumption|apply in_eq]).
    assert (HInb : In b (a :: l))
      by (apply Permutation.Permutation_in with (b :: l');
          [apply Permutation.Permutation_sym; assumption|apply in_eq]).
    destruct HIna as [|HIna]; [symmetry; assumption|].
    destruct HInb as [|HInb]; [assumption|].
    apply StronglySorted_inv in Hl; destruct Hl as [_ Hl].
    apply StronglySorted_inv in Hl'; destruct Hl' as [_ Hl'].
    rewrite Forall_forall in Hl, Hl'.
    apply Pos.le_antisym; apply Pos.leb_le; [apply Hl, HInb|apply Hl', HIna].
    }
  subst b; f_equal.
  apply IHl; [apply Permutation.Permutation_cons_inv with a; assumption
             |apply (OCPSortedTl (a :: l) Hl)
             |apply (OCPSortedTl (a :: l') Hl')].
Qed.

Definition OCP {n : nat} (cp : cartesianPower positive (S (S n)))
               : cartesianPower positive (S (S n)).
Proof.
assert (H := OCPALengthOK cp).
rewrite <- H.
exact (ListToCP (OCPAux cp) (fst cp)).
Defined.

Lemma OCPSortedAux {n : nat} :
  forall (cp : cartesianPower positive (S (S n))),
  StronglySorted (fun x x0 : positive => is_true (x <=? x0)%positive)
                 (CPToList (OCP cp)).
Proof.
intros cp; unfold OCP, OCPAux.
elim_eq_rect; simpl.
rewrite CPLOK.
apply StronglySorted_sort.
intros x1 x2 x3; unfold is_true.
rewrite 3 Pos.leb_le; apply Pos.le_trans.
Qed.

Lemma OCPPerm {n : nat} :
  forall (cp : cartesianPower positive (S (S n))),
  Permutation.Permutation (CPToList cp) (CPToList (OCP cp)).
Proof.
intro cp; unfold OCP, OCPAux.
elim_eq_rect; simpl.
rewrite CPLOK.
apply Permuted_sort.
Qed.

Lemma CPLOCPTlOK {n : nat} :
  forall (cp : cartesianPower positive (S (S (S n)))),
  headCP cp = headCP (OCP cp) ->
  CPToList (OCP (tailCP cp)) = CPToList (tailCP (OCP cp)).
Proof.
intros cp Hhd.
apply PermSorted; [|apply OCPSortedAux|].
- assert (HPerm := OCPPerm cp).
  rewrite (CPToListOK cp), (CPToListOK (OCP cp)), <- Hhd in HPerm.
  apply Permutation.Permutation_cons_inv with (headCP cp).
  apply Permutation.perm_trans with (headCP cp :: CPToList (tailCP cp));
    [|assumption].
  apply Permutation.perm_skip, Permutation.Permutation_sym, OCPPerm.
- rewrite <- CPToListTl2.
  apply OCPSortedTl, OCPSortedAux.
Qed.

Lemma OCPTlOK {n : nat} :
  forall (cp : cartesianPower positive (S (S (S n)))),
  headCP cp = headCP (OCP cp) ->
  OCP (tailCP cp) = tailCP (OCP cp).
Proof.
intros cp Hhd.
apply CPLOCPTlOK in Hhd.
apply CPLCP; assumption.
Qed.

Lemma InCPOCP {n : nat} : forall p (cp : cartesianPower positive (S (S n))),
  InCP p cp <-> InCP p (OCP cp).
Proof.
intros p cp.
assert (HPerm := OCPPerm cp).
unfold InCP; split; intro HIn;
  [apply Permutation.Permutation_in with (CPToList cp)
  |apply Permutation.Permutation_in with (CPToList (OCP cp));
   [apply Permutation.Permutation_sym|]]; assumption.
Qed.

Section Set_of_tuple_of_positive.

  Context {Ar : Arity}.

  Fixpoint eqList (l1 l2 : list positive) :=
    match l1, l2 with
      | nil, nil => True
      | (hd1 :: tl1), (hd2 :: tl2) => (Pos.eq hd1 hd2) /\ (eqList tl1 tl2)
      | _, _ => False
    end.

  Lemma eqListRefl : forall l, eqList l l.
  Proof.
  intro l; induction l; simpl; [trivial|split; [reflexivity|assumption]].
  Qed.

  Lemma eqListSym : forall l l', eqList l l' -> eqList l' l.
  Proof.
  intro l; induction l as [|a l IHl]; intros [|b l']; simpl; try tauto.
  intros [Hab Hl]; split; [symmetry; exact Hab|apply IHl, Hl].
  Qed.

  Lemma eqListTrans : forall l1 l2 l3,
    eqList l1 l2 -> eqList l2 l3 -> eqList l1 l3.
  Proof.
  intro l1; induction l1 as [|a l1 IHl1]; intros [|b l2] [|c l3]; simpl;
    try tauto.
  intros [Hab Hl12] [Hbc Hl23].
  split; [transitivity b; assumption|apply IHl1 with l2; assumption].
  Qed.

  Definition tST := cartesianPower positive (S (S n)).

  Definition eqST (cp1 cp2 : tST) :=
    eqList (PosSort.sort (CPToList cp1)) (PosSort.sort (CPToList cp2)).

  Lemma eqListSortOCP : forall (cp : tST),
    eqList (CPToList (OCP cp)) (PosSort.sort (CPToList cp)).
  Proof.
  intro cp; unfold OCP, OCPAux.
  elim_eq_rect; simpl.
  rewrite CPLOK.
  apply eqListRefl.
  Qed.

  Fixpoint eqbList (l1 l2 : list positive) :=
    match l1, l2 with
      | nil         , nil          => true
      | (hd1 :: tl1), (hd2 :: tl2) => (Pos.eqb hd1 hd2) && (eqbList tl1 tl2)
      | _           , _            => false
    end.

  Lemma eqbListEqList : forall l1 l2, eqbList l1 l2 = true <-> eqList l1 l2.
  Proof.
  intro l1; induction l1 as [|a l1 IHl1]; intros [|b l2]; simpl;
    try (split; intro H; solve [trivial|discriminate|contradiction]).
  rewrite andb_true_iff, Pos.eqb_eq, IHl1; reflexivity.
  Qed.

  Definition eqbST (cp1 cp2 : tST) :=
    eqbList (PosSort.sort (CPToList cp1)) (PosSort.sort (CPToList cp2)).

  Lemma eqbST_eqST : forall cp1 cp2, eqbST cp1 cp2 = true <-> eqST cp1 cp2.
  Proof. intros cp1 cp2; unfold eqbST, eqST; apply eqbListEqList. Qed.

  Fixpoint ltList (l1 l2 : list positive) :=
    match l1, l2 with
      | nil, nil => False
      | (hd1 :: tl1), (hd2 :: tl2) => if (Pos.ltb hd1 hd2) then True
                                      else if (Pos.ltb hd2 hd1) then False
                                           else (ltList tl1 tl2)
      | nil, _ => True
      | _, nil => False
    end.

  Lemma lengthOne : forall (l : list positive),
    length l = 1 -> exists a, l = a :: nil.
  Proof.
  intros [|a [|b l]] Hl; simpl in Hl;
    [discriminate|exists a; reflexivity|discriminate].
  Qed.

  Lemma lengthAtLeastOne : forall (l : list positive) n,
    length l = (S n) -> exists a0 l0, l = a0 :: l0.
  Proof.
  intros [|a l] n Hl; [discriminate|exists a, l; reflexivity].
  Qed.

  Lemma ltListTrans_aux : forall x y z,
    ltList x y -> ltList y z -> ltList x z.
  Proof.
  intro x; induction x as [|hx tx IHx]; intros [|hy ty] [|hz tz]; simpl;
    try tauto.
  specialize (IHx ty tz).
  destruct (Pos.ltb_spec hx hy); destruct (Pos.ltb_spec hy hx);
    destruct (Pos.ltb_spec hy hz); destruct (Pos.ltb_spec hz hy);
    destruct (Pos.ltb_spec hx hz); destruct (Pos.ltb_spec hz hx);
    solve [tauto|intros; exfalso; lia].
  Qed.

  Lemma ltListTrans : forall m x y z,
    length x = (S m) ->
    length y = (S m) ->
    length z = (S m) ->
    ltList x y -> ltList y z -> ltList x z.
  Proof.
  intros m x y z _ _ _; apply ltListTrans_aux.
  Qed.

  Lemma sortOK : forall m l, length l = m -> length (sort l) = m.
  Proof.
  intros m l Hl.
  assert (H := Permuted_iter_merge l nil).
  apply Permutation.Permutation_length in H.
  unfold flatten_stack in H; simpl in H.
  rewrite <- Hl, H; unfold sort; reflexivity.
  Qed.

  Definition ltST (cp1 cp2 : tST) :=
    ltList (PosSort.sort (CPToList cp1)) (PosSort.sort (CPToList cp2)).

  Lemma ltTrans : Transitive ltST.
  Proof.
  intros x y z; apply ltListTrans_aux.
  Qed.

  Lemma ltListIrrefl : forall l, ltList l l -> False.
  Proof.
  intro l; induction l as [|a l IHl]; simpl; [tauto|].
  rewrite Pos.ltb_irrefl; exact IHl.
  Qed.

  Lemma eqListOK : forall l1 l2, eqList l1 l2 -> l1 = l2.
  Proof.
  intro l1; induction l1 as [|a l1 IHl1]; intros [|b l2]; simpl;
    try solve [intros; reflexivity|tauto].
  intros [Hab Hl]; unfold Pos.eq in Hab; subst b; f_equal; apply IHl1, Hl.
  Qed.

  Fixpoint compareList (l1 l2 : list positive) :=
    match l1, l2 with
    | nil, nil => Eq
    | (hd1 :: tl1), (hd2 :: tl2) => match Pos.compare hd1 hd2 with
                                    | Lt => Lt
                                    | Eq => compareList tl1 tl2
                                    | Gt => Gt
                                    end
    | nil, _ => Lt
    | _, nil => Gt
    end.

  Lemma compareListSpec : forall l1 l2,
    CompSpec eqList ltList l1 l2 (compareList l1 l2).
  Proof.
  intro l1; induction l1 as [|a l1 IHl1]; intros [|b l2]; simpl;
    try (constructor; simpl; trivial).
  destruct (Pos.compare_spec a b) as [Hab|Hab|Hab].
  - subst b; destruct (IHl1 l2); constructor; simpl;
      rewrite ?Pos.ltb_irrefl; [split; [reflexivity|]|..]; assumption.
  - constructor; simpl; rewrite (proj2 (Pos.ltb_lt a b) Hab); trivial.
  - constructor; simpl; rewrite (proj2 (Pos.ltb_lt b a) Hab); trivial.
  Qed.

  Definition compareST (cp1 cp2 : tST) :=
    compareList (PosSort.sort (CPToList cp1)) (PosSort.sort (CPToList cp2)).

  Lemma compare_spec : forall cp1 cp2,
    CompSpec eqST ltST cp1 cp2 (compareST cp1 cp2).
  Proof.
  intros cp1 cp2; unfold eqST, ltST, compareST.
  apply compareListSpec.
  Qed.

  Definition STelt := tST.

  Definition STt := list tST.

  Definition STempty : STt := nil.

  Lemma eqST_dec : forall x y, {eqST x y} + {~ eqST x y}.
  Proof.
  intros x y; case_eq (eqbST x y); intro HEq;
    [left; apply eqbST_eqST, HEq|right; intro HEqST].
  apply eqbST_eqST in HEqST; rewrite HEq in HEqST; discriminate.
  Qed.

  Definition STadd (x : STelt) (s : STt) := cons x s.

  Fixpoint STexists_ (f : STelt -> bool) (s : STt) :=
    match s with
      | nil      => false
      | hd :: tl => f hd || STexists_ f tl
    end.

  Fixpoint STmem elt l :=
    match l with
      | nil      => false
      | hd :: tl => if eqST_dec hd elt then true else STmem elt tl
    end.

  Lemma STempty_b : forall y : STelt, STmem y STempty = false.
  Proof. intros y. reflexivity. Qed.

  Lemma STexists_mem_4 :
    forall f (s : STt),
      STexists_ f s = true ->
      exists x : STelt ,  STmem x s = true /\ f x = true.
  Proof.
  intros f s HEx; induction s as [|a s IHs]; simpl in *; [discriminate|].
  case_eq (f a); intro Hfa; rewrite Hfa in *; simpl in *.
  - exists a; split; [|exact Hfa].
    destruct (eqST_dec a a) as [|HNEq]; [reflexivity|].
    exfalso; apply HNEq; unfold eqST; apply eqListRefl.
  - destruct (IHs HEx) as [x [Hmem Hfx]]; exists x.
    destruct (eqST_dec a x); split; trivial.
  Qed.

  Lemma STadd_iff : forall (s : STt) (x y : STelt),
    STmem y (STadd x s) = true <-> (eqST x y \/ STmem y s = true).
  Proof. intros s x y; simpl; elim (eqST_dec x y);intro;intuition. Qed.

End Set_of_tuple_of_positive.