From Stdlib Require Import Recdef.
From Stdlib Require Import NArith.
From Stdlib Require Import Sorting.
Require Import GeoCoq.Coinc.Permutations.
Require Import GeoCoq.Coinc.Utils.general_tactics.
Require Import GeoCoq.Coinc.Utils.sets.

Module SSWP := WPropertiesOn SetOfSetsOfPositiveOrderedType SS.

Module SSWEqP := WEqPropertiesOn SetOfSetsOfPositiveOrderedType SS.

Module Import PosSort := Sort PosOrder.

Section Coinc_refl.

Context {AR : Arity}.

Definition pick_variety_auxCP {m : nat} (s : SS.elt)
                              (cp : cartesianPower positive (S (S m))) : bool.
Proof.
induction m.
exact ((S.mem (fst cp) s) && (S.mem (snd cp) s)).
exact ((S.mem (fst cp) s) && (IHm (tailCP cp))).
Defined.

Definition pick_variety_aux (s : SS.elt) (t : tST) := pick_variety_auxCP s t.

Lemma pick_variety_auxCP_forallT {m : nat} :
  forall s (cp : cartesianPower positive (S (S m))),
  pick_variety_auxCP s cp = true <-> (forall p, InCP p cp -> S.mem p s = true).
Proof.
induction m; intros s cp; [unfold InCP|]; simpl; split.
- intro Hmem; apply andb_true_iff in Hmem; destruct Hmem as [Hmem1 Hmem2].
  intros p [HIn|[HIn|[]]]; subst; assumption.
- intro HIn; apply andb_true_iff; split;
    [apply (HIn (fst cp))|apply (HIn (snd cp))]; auto.
- intro Hmem; apply andb_true_iff in Hmem; destruct Hmem as [Hmem1 Hmem2].
  intros p HIn; apply InCPOK in HIn.
  destruct HIn as [HIn|HIn]; [subst; simpl; auto|].
  destruct (IHm s (tailCP cp)) as [IHm1 _]; apply IHm1; auto.
- destruct (IHm s (tailCP cp)) as [_ IHm2]; clear IHm.
  intro HIn; apply andb_true_iff; split;
    [apply (HIn (fst cp))|apply IHm2; intros p HIn'; apply HIn];
    apply InCPOK; auto.
Qed.

Lemma pick_variety_auxCP_existsF {m : nat} :
  forall s (cp : cartesianPower positive (S (S m))),
  pick_variety_auxCP s cp = false <->
  (exists p, InCP p cp /\ S.mem p s = false).
Proof.
induction m; intros s cp; [unfold InCP|]; simpl; split.
- intro Hmem; apply andb_false_iff in Hmem; destruct Hmem as [Hmem|Hmem];
    [exists (fst cp)|exists (snd cp)]; auto.
- intros [p [HIn Hmem]]; apply andb_false_iff.
  do 2 (try (elim HIn; clear HIn; intro HIn; subst)); intuition.
- intro Hmem; apply andb_false_iff in Hmem.
  destruct (IHm s (tailCP cp)) as [IHm1 _]; clear IHm.
  destruct Hmem as [Hmem|Hmem]; [exists (fst cp); unfold InCP; simpl; auto|].
  destruct (IHm1 Hmem) as [p [HIn Hmem']].
  exists p; split; [apply InCPOK|]; auto.
- destruct (IHm s (tailCP cp)) as [_ IHm2]; clear IHm.
  intros [p [HIn Hmem]]; apply InCPOK in HIn; apply andb_false_iff.
  destruct HIn as [HIn|HIn]; subst; [auto|].
  right; apply IHm2; exists p; auto.
Qed.

Lemma pick_variety_auxCP_Equal {m : nat} :
  forall s1 s2 (cp : cartesianPower positive (S (S m))),
  S.Equal s1 s2 -> pick_variety_auxCP s1 cp = pick_variety_auxCP s2 cp.
Proof.
induction m; intros s1 s2 cp HEq.
- simpl; rewrite (SWP.Dec.F.mem_m (eq_refl (fst cp)) HEq),
                 (SWP.Dec.F.mem_m (eq_refl (snd cp)) HEq).
  reflexivity.
- change (S.mem (fst cp) s1 && pick_variety_auxCP s1 (tailCP cp) =
          S.mem (fst cp) s2 && pick_variety_auxCP s2 (tailCP cp)).
  rewrite (SWP.Dec.F.mem_m (eq_refl (fst cp)) HEq),
          (IHm s1 s2 (tailCP cp) HEq).
  reflexivity.
Qed.

Lemma proper_00 :
  forall s,
  Proper
  ((fun (t1 t2 : tST) =>
     eqST t1 t2) ==> eq)
  (fun t : tST => pick_variety_aux s t).
Proof.
unfold pick_variety_aux, eqST.
intros s t1 t2 HEq.
assert (HEq' : CPToList (OCP t1) = CPToList (OCP t2)).
  {
  apply eqListOK.
  apply eqListTrans with (PosSort.sort (CPToList t1));
    [apply eqListSortOCP|].
  apply eqListTrans with (PosSort.sort (CPToList t2));
    [assumption|apply eqListSym, eqListSortOCP].
  }
clear HEq.
case_eq (pick_variety_auxCP s t1); intro Ht1.
- assert (HIn1 := proj1 (pick_variety_auxCP_forallT s t1) Ht1).
  symmetry; apply (proj2 (pick_variety_auxCP_forallT s t2)).
  intros p HIn; apply HIn1, InCPOCP; apply InCPOCP in HIn.
  unfold InCP in *; rewrite HEq'; assumption.
- assert (HIn1 := proj1 (pick_variety_auxCP_existsF s t1) Ht1).
  symmetry; apply (proj2 (pick_variety_auxCP_existsF s t2)).
  destruct HIn1 as [p [HIn Hmem]]; exists p; split; [|assumption].
  apply InCPOCP; apply InCPOCP in HIn.
  unfold InCP in *; rewrite <- HEq'; assumption.
Qed.

Definition pick_variety (s : SS.elt) (st : STt) :=
  STexists_ (fun t => pick_variety_aux s t) st.

Lemma proper_0 :
  Proper (S.Equal ==> eq ==> eq) pick_variety.
Proof.
intros x1 y1 HXY1 x2 y2 HXY2; subst x2.
unfold pick_variety, pick_variety_aux.
induction y2 as [|t st IHst]; [reflexivity|cbn [STexists_]].
rewrite (pick_variety_auxCP_Equal x1 y1 t HXY1), IHst; reflexivity.
Qed.

Lemma proper_1 : forall s1 st,
  Proper (S.Equal ==> eq)
  (fun s2 : SS.elt => pick_variety (S.inter s1 s2) st).
Proof.
intros s1 st x y HXY.
apply proper_0; [apply SWP.inter_equal_2, HXY|reflexivity].
Qed.

Definition exists_witness (f : SS.elt -> bool) (s : SS.t) : option SS.elt :=
  SS.choose (SS.filter f s).

Lemma exists_witness_ok : forall e f s,
  Proper (S.Equal ==> eq) f ->
  exists_witness f s = Some e -> SS.In e s.
Proof.
intros e f s HP HEW; unfold exists_witness in HEW.
apply SSWEqP.MP.Dec.F.mem_2.
apply SSWEqP.choose_mem_1 in HEW.
rewrite SSWEqP.filter_mem in HEW; [|assumption].
apply andb_true_iff in HEW; destruct HEW as [HIn _]; exact HIn.
Qed.

Definition pick_varieties_aux (s1 : SS.elt) (ss : SS.t) (st : STt)
                              : (option (SS.elt * SS.elt)) :=
  match ((exists_witness (fun s2 => let i := S.inter s1 s2 in
                                    pick_variety i st)) ss) with
    | None => None
    | Some s2 => Some(s1,s2)
  end.

Definition pick_varieties (ss : SS.t) (st : STt)
                          : (option (SS.elt * SS.elt)) :=
  match (exists_witness (fun s =>
                           match (pick_varieties_aux s (SS.remove s ss) st) with
                             | None => false
                             | _ => true
                           end) ss) with
    | None => None
    | Some s1 => pick_varieties_aux s1 (SS.remove s1 ss) st
  end.

Definition eqop (p1 p2 : option SS.elt) :=
  match p1,p2 with
    | None, None => True
    | Some s1, Some s2 => True
    | _, _ => False
  end.

Lemma proper_2 : forall (f1 f2 : SS.elt -> bool) (s1 s2 : SS.t),
  Proper (S.Equal ==> eq) f1 ->
  Proper (S.Equal ==> eq) f2 ->
  (forall x, f1 x = f2 x) ->
  SS.Equal s1 s2 ->
  eqop (exists_witness f1 s1) (exists_witness f2 s2).
Proof.
intros f1 f2 s1 s2 Hf1 Hf2 Hf Hs; unfold eqop, exists_witness.
assert (HEq : SS.Equal (SS.filter f1 s1) (SS.filter f2 s2))
  by (apply SSWEqP.MP.Dec.F.filter_ext; assumption).
case_eq (SS.choose (SS.filter f1 s1)); case_eq (SS.choose (SS.filter f2 s2));
  [intros; exact I| | |intros; exact I].
- intros HCN e HCS.
  apply SS.choose_spec1 in HCS; apply SS.choose_spec2 in HCN.
  rewrite HEq in HCS; apply SSWEqP.MP.empty_is_empty_1 in HCN.
  rewrite HCN in HCS; rewrite <- SSWEqP.MP.Dec.F.empty_iff; eassumption.
- intros e HCS HCN.
  apply SS.choose_spec1 in HCS; apply SS.choose_spec2 in HCN.
  rewrite HEq in HCN; apply SSWEqP.MP.empty_is_empty_1 in HCN.
  rewrite HCN in HCS; rewrite <- SSWEqP.MP.Dec.F.empty_iff; eassumption.
Qed.

Definition eqopp (p1 p2 : option (SS.elt * SS.elt)) :=
  match p1,p2 with
    | None, None => True
    | Some s1, Some s2 => True
    | _, _ => False
  end.

Lemma proper_3 :
  Proper (S.Equal ==> SS.Equal ==> eq ==> eqopp) pick_varieties_aux.
Proof.
intros x1 y1 HXY1 x2 y2 HXY2 x3 y3 HXY3; subst x3.
unfold pick_varieties_aux.
assert (HEq : eqop (exists_witness (fun s2 : SS.elt =>
                                      pick_variety (S.inter x1 s2) y3) x2)
                   (exists_witness (fun s2 : SS.elt =>
                                      pick_variety (S.inter y1 s2) y3) y2)).
  {
  apply proper_2; [apply proper_1|apply proper_1| |assumption].
  intro x; apply proper_0; [apply SWP.inter_equal_1, HXY1|reflexivity].
  }
revert HEq.
destruct (exists_witness (fun s2 : SS.elt =>
                            pick_variety (S.inter x1 s2) y3) x2);
  destruct (exists_witness (fun s2 : SS.elt =>
                              pick_variety (S.inter y1 s2) y3) y2);
  simpl; tauto.
Qed.

Lemma pick_varieties_ok_1 : forall s1 s2 ss st,
  pick_varieties ss st = Some(s1,s2) ->
  SS.In s1 ss.
Proof.
intros s1 s2 ss st H; unfold pick_varieties in H.
case_eq (exists_witness (fun s : SS.elt =>
                           match pick_varieties_aux s (SS.remove s ss) st with
                           | Some _ => true
                           | None => false
                           end) ss);
  [|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_varieties_aux in H.
case_eq (exists_witness (fun s2 : SS.elt => pick_variety (S.inter e1 s2) st)
                        (SS.remove e1 ss));
  [|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
eapply exists_witness_ok; [|exact HEW1].
intros x y HXY; cbv beta.
assert (HEq : eqopp (pick_varieties_aux x (SS.remove x ss) st)
                    (pick_varieties_aux y (SS.remove y ss) st))
  by (apply proper_3; [|apply SSWP.Dec.F.remove_m|];
      [assumption..|reflexivity|reflexivity]).
revert HEq.
destruct (pick_varieties_aux x (SS.remove x ss) st);
  destruct (pick_varieties_aux y (SS.remove y ss) st);
  simpl; intro HEq; [reflexivity|destruct HEq|destruct HEq|reflexivity].
Qed.

Lemma pick_varieties_ok_2 : forall s1 s2 ss st,
  pick_varieties ss st = Some(s1,s2) ->
  SS.In s2 (SS.remove s1 ss).
Proof.
intros s1 s2 ss st H; unfold pick_varieties in H.
case_eq (exists_witness (fun s : SS.elt =>
                           match pick_varieties_aux s (SS.remove s ss) st with
                           | Some _ => true
                           | None => false
                           end) ss);
  [|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_varieties_aux in H.
case_eq (exists_witness (fun s2 : SS.elt => pick_variety (S.inter e1 s2) st)
                        (SS.remove e1 ss));
  [|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
apply exists_witness_ok
  with (fun s2 : SS.elt => pick_variety (S.inter s1 s2) st);
  [apply proper_1|exact HEW2].
Qed.

Function identify_varieties (ss : SS.t) (st : STt) {measure SS.cardinal ss}
                                 : SS.t :=
  let varieties := pick_varieties ss st in
    match varieties with
      |None => ss
      |Some (s1,s2) => let auxsetofsets := SS.remove s2 (SS.remove s1 ss) in
                       let auxset := S.union s1 s2 in
                       let newss := SS.add auxset auxsetofsets in
                         identify_varieties newss st
    end.
Proof.
intros.
assert (S(SS.cardinal (SS.remove s1 ss)) = SS.cardinal ss).
apply SSWP.remove_cardinal_1.
apply pick_varieties_ok_1 with s2 st.
assumption.
assert (S(S(SS.cardinal (SS.remove s2 (SS.remove s1 ss)))) =
        S(SS.cardinal (SS.remove s1 ss))).
apply eq_S.
apply SSWP.remove_cardinal_1.
apply pick_varieties_ok_2 with st.
assumption.
assert (HR1 : S(S(SS.cardinal (SS.remove s2 (SS.remove s1 ss)))) =
              SS.cardinal ss).
transitivity (S(SS.cardinal (SS.remove s1 ss))); assumption.
elim (SSWP.In_dec (S.union s1 s2) (SS.remove s2 (SS.remove s1 ss)));
  intro HDec.
- assert (HR2 : SS.cardinal (SS.add (S.union s1 s2)
                                    (SS.remove s2 (SS.remove s1 ss))) =
                SS.cardinal (SS.remove s2 (SS.remove s1 ss))).
  apply SSWP.add_cardinal_1; assumption.
  rewrite HR2.
  rewrite <- HR1.
  apply le_S;apply le_n.
- assert (HR2 : SS.cardinal (SS.add (S.union s1 s2)
                                    (SS.remove s2 (SS.remove s1 ss))) =
                S( SS.cardinal (SS.remove s2 (SS.remove s1 ss)))).
  apply SSWP.add_cardinal_2; assumption.
  rewrite HR2.
  rewrite <- HR1.
  apply le_n.
Defined.

Definition memCPAux m (cp : cartesianPower positive (S (S m)))
                    (s : SS.elt) : bool.
Proof.
induction m.
exact (S.mem (fst cp) s && S.mem (snd cp) s).
exact (S.mem (fst cp) s && (IHm (snd cp))).
Defined.

Lemma memCPAuxHdTl : forall m cp s,
  memCPAux (S m) cp s = S.mem (fst cp) s && memCPAux m (tailCP cp) s.
Proof.
induction m; unfold memCPAux, nat_rect; reflexivity.
Qed.

Lemma memCPAuxProperOK : forall m,
  Proper (eq ==> S.Equal==> eq) (memCPAux m).
Proof.
intros m cp1 cp2 Hcp s1 s2 Hs; subst cp2; rename cp1 into cp.
unfold memCPAux.
assert (H : forall p, S.mem p s1 = S.mem p s2)
  by (intro p; apply SWP.Dec.F.mem_m; trivial).
induction m; simpl; rewrite H; [rewrite H|rewrite IHm]; reflexivity.
Qed.

Lemma memCPAuxOK : forall m cp s e,
  memCPAux m cp s = true -> InCP e cp -> S.mem e s = true.
Proof.
induction m; intros cp s e Hmem HIn.
- unfold memCPAux, InCP in *; simpl in *.
  rewrite andb_true_iff in Hmem; destruct Hmem as [Hmem1 Hmem2].
  do 2 (destruct HIn as [HIn|HIn]; [subst; assumption|]); contradiction.
- apply InCPOK in HIn.
  simpl in Hmem; rewrite andb_true_iff in Hmem.
  destruct Hmem as [Hmem1 Hmem2].
  destruct HIn as [HIn|HIn]; [subst; assumption|].
  apply IHm with (tailCP cp); assumption.
Qed.

Lemma memMemCPAuxOK : forall m cp s,
  (forall e, InCP e cp -> S.mem e s = true) -> memCPAux m cp s = true.
Proof.
induction m; intros cp s HIn.
- unfold memCPAux; simpl; rewrite andb_true_iff.
  split; apply HIn; unfold InCP; simpl; auto.
- rewrite memCPAuxHdTl, andb_true_iff.
  split; [apply HIn; unfold InCP; simpl; auto|].
  apply IHm; intros e HIn'; apply HIn, InCPOK; right; assumption.
Qed.

Lemma memCPAuxTlOK : forall m cp s,
  memCPAux (S m) cp s = true ->
  memCPAux m (tailCP cp) s = true.
Proof.
intros m cp s Hmemcp.
apply memMemCPAuxOK; intros e HIn.
apply memCPAuxOK with (S m) cp; [assumption|].
apply InCPOK; right; assumption.
Qed.

Definition memCP (cp : cartesianPower positive (S (S (S n))))
                 (s : SS.elt) := memCPAux (S n) cp s.

Lemma memCPProper : Proper (eq ==> S.Equal==> eq) memCP.
Proof. apply memCPAuxProperOK. Qed.

Lemma memMemCPOK : forall cp s,
  (forall e, InCP e cp -> S.mem e s = true) -> memCP cp s = true.
Proof. apply memMemCPAuxOK. Qed.

Lemma memCPConsHd : forall p s x,
  S.mem p s = true ->
  memCPAux n x s = true ->
  memCP (consHeadCP p x) s = true.
Proof.
intros p s x Hmem Hmemcp.
apply memMemCPOK; intros e HIn.
apply InCPOK in HIn; simpl in HIn.
destruct HIn as [HIn|HIn]; [subst; assumption|].
apply memCPAuxOK with n x; assumption.
Qed.

Definition test_coinc (ss : SS.t) (st : STt)
                      (cp : cartesianPower positive (S (S (S n)))) : bool :=
  let newss := identify_varieties ss st  in
    SS.exists_ (fun s => memCP cp s) newss.

Lemma pick_variety_aux_memCPAux1 :
  forall s1 s2 m (cp : cartesianPower positive (S (S m))),
  pick_variety_auxCP (S.inter s1 s2) cp = true ->
  memCPAux m cp s1 = true.
Proof.
intros s1 s2 m cp.
induction m; simpl; do 2 (rewrite andb_true_iff); intro Hhtspa.
- do 2 (rewrite SWP.FM.inter_b in Hhtspa).
  do 2 (rewrite andb_true_iff in Hhtspa).
  tauto.
- destruct Hhtspa as [Hmem Hhtspa].
  rewrite SWP.FM.inter_b, andb_true_iff in Hmem.
  destruct Hmem as [Hmem _].
  split; [assumption|apply IHm; assumption].
Qed.

Lemma pick_variety_aux_memCPAux2 :
  forall s1 s2 m (cp : cartesianPower positive (S (S m))),
  pick_variety_auxCP (S.inter s1 s2) cp = true ->
  memCPAux m cp s2 = true.
Proof.
intros s1 s2 m cp.
induction m; simpl; do 2 (rewrite andb_true_iff); intro Hhtspa.
- do 2 (rewrite SWP.FM.inter_b in Hhtspa).
  do 2 (rewrite andb_true_iff in Hhtspa).
  tauto.
- destruct Hhtspa as [Hmem Hhtspa].
  rewrite SWP.FM.inter_b, andb_true_iff in Hmem.
  destruct Hmem as [_ Hmem].
  split; [assumption|apply IHm; assumption].
Qed.

Definition interp_CP {m : nat} (cp : cartesianPower positive (S m))
                     (interp: positive -> COINCpoint)
                     : cartesianPower COINCpoint (S m).
Proof.
induction m.
exact (interp cp).
clear IHm.
induction m.
split.
exact (interp (headCP cp)).
exact (interp (tailCP cp)).
split.
exact (interp (headCP cp)).
exact (IHm (tailCP cp)).
Defined.

Lemma interp_CPHdOK {m : nat} :
  forall (cp : cartesianPower positive (S m)) interp,
  interp_CP (headCPbis cp) interp = headCP (interp_CP cp interp).
Proof.
induction m; [|induction m]; unfold interp_CP, nat_rect; simpl; reflexivity.
Qed.

Lemma interp_CPTlOK {m : nat} :
  forall (cp : cartesianPower positive (S (S m))) interp,
  interp_CP (tailCP cp) interp = tailCP (interp_CP cp interp).
Proof.
induction m; unfold interp_CP, nat_rect; simpl; reflexivity.
Qed.

Lemma interp_CPOK {m : nat} :
  forall (cp : cartesianPower positive (S m)) (interp: positive -> COINCpoint),
  CPToList (interp_CP cp interp) = map interp (CPToList cp).
Proof.
induction m; intros cp interp; [reflexivity|].
induction m; [reflexivity|clear IHm0].
rewrite CPToListOK, <- interp_CPHdOK, <- interp_CPTlOK, IHm.
reflexivity.
Qed.

Context {COP : Coinc_predicates AR}.

Definition ss_ok (ss : SS.t) (interp: positive -> COINCpoint) :=
  forall s, SS.mem s ss = true ->
  forall cp, memCP cp s = true ->
    app coinc (interp_CP cp interp).

Lemma consHdInterpOK :
  forall (cp : cartesianPower positive 1) (x : tST) interp,
  consHeadCP (interp_CP cp interp) (interp_CP x interp) =
  interp_CP (consHeadCP cp x) interp.
Proof.
intros cp x interp.
apply CP_ind; simpl; reflexivity.
Qed.

Lemma ss_ok_inter_ok1 :
  forall ss interp s1 s2 x (p : cartesianPower positive 1),
  ss_ok ss interp ->
  SS.In s1 ss ->
  pick_variety_aux (S.inter s1 s2) x = true ->
  S.mem p s1 = true ->
  app_1_n coinc (interp_CP p interp) (interp_CP x interp).
Proof.
intros ss interp s1 s2 x p HSSOK HIn HInter Hmem.
apply app_app_1_n
  with (consHeadCP (interp_CP p interp) (interp_CP x interp));
  [|reflexivity|reflexivity].
assert (Hmemcp : memCPAux n x s1 = true)
  by (apply pick_variety_aux_memCPAux1 with s2; assumption).
rewrite consHdInterpOK; apply HSSOK with s1;
  [apply SSWEqP.MP.Dec.F.mem_1, HIn|apply memCPConsHd; assumption].
Qed.

Lemma ss_ok_inter_ok2 :
  forall ss interp s1 s2 x (p : cartesianPower positive 1),
  ss_ok ss interp ->
  SS.In s2 ss ->
  pick_variety_aux (S.inter s1 s2) x = true ->
  S.mem p s2 = true ->
  app_1_n coinc (interp_CP p interp) (interp_CP x interp).
Proof.
intros ss interp s1 s2 x p HSSOK HIn HInter Hmem.
apply app_app_1_n
  with (consHeadCP (interp_CP p interp) (interp_CP x interp));
  [|reflexivity|reflexivity].
assert (Hmemcp : memCPAux n x s2 = true)
  by (apply pick_variety_aux_memCPAux2 with s1; assumption).
rewrite consHdInterpOK; apply HSSOK with s2;
  [apply SSWEqP.MP.Dec.F.mem_1, HIn|apply memCPConsHd; assumption].
Qed.

Lemma mca_pick_variety_aux_pca : forall m cp s1 s2 ss x interp,
  ss_ok ss interp ->
  SS.In s1 ss ->
  SS.In s2 ss ->
  memCPAux (S m) cp (S.union s1 s2) = true ->
  pick_variety_aux (S.inter s1 s2) x = true ->
  pred_conj_aux coinc (S (S m)) (interp_CP cp interp) (interp_CP x interp).
Proof.
induction m; intros cp s1 s2 ss x interp HSSOK HIn1 HIn2 Hmemcp Hhtspa;
  assert (HP : forall p : cartesianPower positive 1,
                 S.mem p (S.union s1 s2) = true ->
                 app_1_n coinc (interp_CP p interp) (interp_CP x interp))
    by (intros p Hp; rewrite SWP.FM.union_b, orb_true_iff in Hp;
        destruct Hp as [Hp|Hp];
        [apply ss_ok_inter_ok1 with ss s1 s2
        |apply ss_ok_inter_ok2 with ss s1 s2]; assumption).
- unfold pred_conj_aux, nat_rect.
  split; [|split]; apply HP, memCPAuxOK with 1 cp;
    [assumption|unfold InCP; simpl; auto..].
- rewrite pcaHdTl; split.
  + apply HP, memCPAuxOK with (S (S m)) cp;
      [assumption|unfold InCP; simpl; auto].
  + rewrite <- interp_CPTlOK; apply IHm with s1 s2 ss; try assumption.
    apply memCPAuxTlOK, Hmemcp.
Qed.

Definition st_ok (st : STt) (interp: positive -> COINCpoint) :=
  forall t, STmem t st = true -> app wd (interp_CP t interp).

Context {COT : Coinc_theory AR COP}.

Lemma identify_varieties_ok : forall ss st interp,
  ss_ok ss interp -> st_ok st interp ->
  ss_ok (identify_varieties ss st) interp.
Proof.
intros ss st interp HSS HST.
apply (let P interp ss st newss :=
       ss_ok ss interp -> st_ok st interp -> ss_ok newss interp in
         identify_varieties_ind (P interp)); [| |assumption..].
- intros ss0 st0 varieties e H H0; assumption.
- clear HSS HST ss st.
  intros ss st varieties s1 s2 Hs1s2 auxsetofsets auxset newss H HSS HST.
  assert (Hs1 := pick_varieties_ok_1 s1 s2 ss st Hs1s2).
  assert (Hs2 := pick_varieties_ok_2 s1 s2 ss st Hs1s2).
  apply SSWEqP.MP.Dec.F.remove_3 in Hs2.
  apply H; [|assumption]; clear H.
  intros s Hmem cp Hmemcp.
  unfold newss in Hmem; clear newss.
  elim (SS.E.eq_dec auxset s); intro HEq.
  + assert (HEq' : memCP cp auxset = memCP cp s)
      by (apply memCPProper; trivial).
    rewrite <- HEq in *; rewrite <- HEq' in *; clear HEq HEq' s.
    unfold varieties in Hs1s2; clear varieties.
    unfold pick_varieties in Hs1s2.
    case_eq (exists_witness
            (fun s : SS.elt =>
             match pick_varieties_aux s (SS.remove s ss) st with
             | Some _ => true
             | None => false
             end) ss); [|intro HEW; rewrite HEW in *; discriminate].
    intros e1 HEW; rewrite HEW in *; clear HEW.
    unfold pick_varieties_aux in *.
    case_eq (exists_witness
            (fun s2 : SS.elt => pick_variety (S.inter e1 s2) st)
            (SS.remove e1 ss)); [|intro HEW; rewrite HEW in *; discriminate].
    intros e2 HEW; rewrite HEW in *.
    injection Hs1s2; intros He2s2 He1s1.
    rewrite He2s2, He1s1 in *; clear He2s2 He1s1 Hs1s2 e2 e1.
    case_eq (pick_variety (S.inter s1 s2) st).
    * clear HEW; intro HEW; unfold pick_variety in HEW.
      apply STexists_mem_4 in HEW.
      destruct HEW as [x [HmemST1 HmemST2]].
      apply HST in HmemST1.
      apply coinc_n with (interp_CP x interp); [|assumption].
      unfold pred_conj.
      apply mca_pick_variety_aux_pca with s1 s2 ss; assumption.
    * intro HEW2; unfold exists_witness in *; apply SS.choose_spec1 in HEW.
      apply SSWEqP.MP.Dec.F.filter_2 in HEW; [|apply proper_1].
      rewrite HEW2 in *; discriminate.
  + rewrite SSWP.Dec.F.add_neq_b in Hmem; [|assumption].
    apply HSS with s; [|assumption].
    unfold auxsetofsets in *.
    apply SSWEqP.MP.Dec.F.mem_2 in Hmem.
    do 2 (apply SSWEqP.MP.Dec.F.remove_3 in Hmem).
    apply SSWEqP.MP.Dec.F.mem_1, Hmem.
Qed.

Lemma test_coinc_ok : forall ss st interp cp,
  ss_ok ss interp -> st_ok st interp ->
  test_coinc ss st cp = true ->
  app coinc (interp_CP cp interp).
Proof.
intros ss st interp cp HSS HST HTC; unfold test_coinc in *.
assert (HSS2 : ss_ok (identify_varieties ss st) interp)
  by (apply identify_varieties_ok; assumption).
apply SSWEqP.MP.Dec.F.exists_2 in HTC.
- destruct HTC as [s [HIn Hmem]].
  apply HSS2 with s; [apply SSWEqP.MP.Dec.F.mem_1, HIn|exact Hmem].
- intros x y Hxy; apply memCPProper; trivial.
Qed.

Lemma ss_ok_empty : forall interp,
  ss_ok SS.empty interp.
Proof.
intros interp ss Hmem1 cp Hmem2.
rewrite SSWEqP.MP.Dec.F.empty_b in Hmem1.
discriminate.
Qed.

Lemma st_ok_empty : forall interp,
  st_ok STempty interp.
Proof.
intros interp t Ht.
rewrite STempty_b in Ht.
discriminate.
Qed.

Definition CPToSS {m:nat} (cp : cartesianPower positive m) : SS.elt.
Proof.
induction m.
exact S.empty.
induction m.
exact (S.add cp S.empty).
exact (S.add (headCP cp) (IHm (tailCP cp))).
Defined.

Lemma CPToSSHdTl {m:nat} : forall (cp : cartesianPower positive (S (S m))),
  CPToSS cp = S.add (headCP cp) (CPToSS (tailCP cp)).
Proof. simpl; reflexivity. Qed.

Lemma memCPToSSOK {m : nat} : forall e (cp : cartesianPower positive (S m)),
  S.mem e (CPToSS cp) = true ->
  InCP e cp.
Proof.
induction m; intros e cp Hmem.
- unfold InCP; simpl in *; left.
  rewrite <- SWP.singleton_equal_add in Hmem.
  apply SWP.Dec.F.mem_2, SWP.Dec.F.singleton_1 in Hmem; assumption.
- apply InCPOK.
  rewrite CPToSSHdTl, SWP.Dec.F.add_b, <- SWP.Dec.F.singleton_b in Hmem.
  apply orb_true_iff in Hmem; destruct Hmem as [Hmem|Hmem].
  + left; apply SWP.Dec.F.mem_2, SWP.Dec.F.singleton_1 in Hmem; auto.
  + right; apply IHm, Hmem.
Qed.

Lemma CPToSSOKAux {m m' : nat} :
  forall (cp : cartesianPower positive (S (S m)))
         (cp' : cartesianPower positive (S (S m'))) e s,
  S.Equal (CPToSS cp) s ->
  memCPAux m' cp' s = true ->
  InCP e cp' ->
  InCP e cp.
Proof.
intros cp cp' e s HEq Hmem HIn.
apply memCPToSSOK; rewrite (SWP.Dec.F.mem_m (eq_refl e) HEq).
apply memCPAuxOK with m' cp'; assumption.
Qed.

Lemma CPToSSOK : forall (cp cp' : cartesianPower positive (S (S (S n)))) s,
  S.Equal (CPToSS cp) s ->
  memCP cp' s = true ->
  incl (CPToList cp') (CPToList cp).
Proof.
intros cp cp' s HEq Hmem e HIn.
apply (CPToSSOKAux cp cp' e s HEq Hmem HIn).
Qed.

Lemma CoappDupPerm {m : nat} :
  forall (cp : cartesianPower positive m),
  ~ List.NoDup (CPToList cp) ->
  exists e, exists l,
  Permutation.Permutation (CPToList (ListToCP (e :: e :: l) e)) (CPToList cp).
Proof.
intros cp HDup.
apply NotNoDupDup in HDup; [|apply Pos.eq_dec].
destruct HDup as [e [l1 [l2 [HEq HIn]]]].
apply in_split in HIn.
destruct HIn as [l3 [l4 HEq']].
assert (HPerm := Permutation.Permutation_middle l1 l2 e).
rewrite <- HEq, HEq' in HPerm; clear HEq HEq' l1 l2.
assert (HPerm' := Permutation.Permutation_middle l3 l4 e).
apply (Permutation.perm_skip e) in HPerm'.
assert (HPerm'' := Permutation.perm_trans HPerm' HPerm).
rewrite <- CPLOK with (e :: e :: l3 ++ l4) e in HPerm''.
exists e, (l3 ++ l4); assumption.
Qed.

Lemma CoappDupAux {m : nat} :
  forall (cp : cartesianPower positive (S (S (S m)))),
  ~ List.NoDup (CPToList cp) ->
  exists e, exists (l : list positive), exists m',
  exists (cp' : cartesianPower positive (S (S (S m')))),
  Permutation.Permutation (CPToList cp') (CPToList cp) /\
  headCP cp' = e /\ headCP (tailCP cp') = e.
Proof.
intros cp HDup.
apply CoappDupPerm in HDup.
destruct HDup as [e [l HPerm]].
assert (Hl := Permutation.Permutation_length HPerm).
rewrite CPLOK, <- lengthOfCPToList in Hl.
destruct l as [|a l]; [simpl in Hl; discriminate|].
exists e, (a :: l), (length l), (ListToCP (e :: e :: a :: l) e).
split; [assumption|split; reflexivity].
Qed.

Lemma CoappDup : forall cp interp,
  ~ List.NoDup (CPToList cp) ->
  app coinc (interp_CP cp interp).
Proof.
intros cp interp HDup.
apply CoappDupAux in HDup.
destruct HDup as [e [l [m' [cp' [HPerm [Hfst Hsnd]]]]]].
assert (Hmn := Permutation.Permutation_length HPerm).
apply Permutation.Permutation_map
  with positive COINCpoint interp (CPToList cp') (CPToList cp) in HPerm.
do 2 (rewrite <- interp_CPOK in HPerm).
do 2 (rewrite <- lengthOfCPToList in Hmn).
do 3 (apply eq_add_S in Hmn).
subst.
apply PermCoincOK with (interp_CP cp' interp); [|assumption]; clear HPerm.
apply app_2_n_app
  with (interp (headCP cp')) (interp (headCP (tailCP cp')))
       (interp_CP (tailCP (tailCP cp')) interp).
- rewrite Hsnd; apply coinc_bd.
- rewrite <- interp_CPHdOK; reflexivity.
- rewrite <- interp_CPTlOK, <- interp_CPHdOK; reflexivity.
- do 2 (rewrite <- interp_CPTlOK); reflexivity.
Qed.

Lemma collect_coincs :
forall cp ss interp,
  app coinc (interp_CP cp interp) ->
  ss_ok ss interp -> ss_ok (SS.add (CPToSS cp) ss) interp.
Proof.
intros cp ss interp HCoapp HSS s Hs cp' Hmem.
apply SSWEqP.MP.Dec.F.mem_2, SSWEqP.MP.Dec.F.add_iff in Hs.
destruct Hs as [Hs|Hs].
- destruct (NoDup_dec (CPToList cp') Pos.eq_dec) as [HDup|HDup];
    [|apply CoappDup; assumption].
  assert (Hincl := CPToSSOK cp cp' s Hs Hmem).
  assert (Hlength : length (CPToList cp') = length (CPToList cp))
    by (do 2 (rewrite <- lengthOfCPToList); reflexivity).
  assert (HPerm := NoDupOK (CPToList cp') (CPToList cp) Hincl Hlength HDup).
  apply Permutation.Permutation_map
    with positive COINCpoint interp (CPToList cp') (CPToList cp) in HPerm.
  do 2 (rewrite <- interp_CPOK in HPerm).
  apply Permutation.Permutation_sym in HPerm.
  apply PermCoincOK with (interp_CP cp interp); assumption.
- apply HSS with s; [apply SSWEqP.MP.Dec.F.mem_1|]; assumption.
Qed.

Lemma collect_wds :
  forall cp st interp,
  app wd (interp_CP cp interp) ->
  st_ok st interp -> st_ok (STadd cp st) interp.
Proof.
intros cp st interp HWd HST cp' Hmem.
apply STadd_iff in Hmem.
destruct Hmem as [Hmem|Hmem]; [|apply HST, Hmem].
assert (Hcp := sets.PosSort.Permuted_sort (CPToList cp)).
assert (Hcp' := sets.PosSort.Permuted_sort (CPToList cp')).
apply eqListOK in Hmem; rewrite Hmem in Hcp.
apply PermWdOK with (interp_CP cp interp); [assumption|].
do 2 (rewrite interp_CPOK).
apply Permutation.Permutation_map.
transitivity (PosSort.sort (CPToList cp'));
  [|apply Permutation.Permutation_sym]; assumption.
Qed.

Definition list_assoc_inv :=
  (fix list_assoc_inv_rec (A:Type) (B:Set)
                          (eq_dec:forall e1 e2:B, {e1 = e2} + {e1 <> e2})
                          (lst : list (prodT A B)) {struct lst} : B -> A -> A :=
  fun (key:B) (default:A) =>
    match lst with
      | nil => default
      | cons (pairT v e) l =>
        match eq_dec e key with
          | left _ => v
          | right _ => list_assoc_inv_rec A B eq_dec l key default
        end
    end).

Lemma positive_dec : forall (p1 p2:positive), {p1=p2}+{~p1=p2}.
Proof.
decide equality.
Defined.

Definition interp (lvar : list (COINCpoint * positive)) (Default : COINCpoint)
                  : positive -> COINCpoint :=
  fun p => list_assoc_inv COINCpoint positive positive_dec lvar p Default.

End Coinc_refl.

Ltac add_to_distinct_list x xs :=
  match xs with
    | nil     => constr:(x::xs)
    | x::_    => fail 1
    | ?y::?ys => let zs := add_to_distinct_list x ys in constr:(y::zs)
  end.

Ltac collect_points_list Tpoint xs :=
  match goal with
    | N : Tpoint |- _ => let ys := add_to_distinct_list N xs in
                           collect_points_list Tpoint ys
    | _               => xs
  end.

Ltac collect_points Tpoint := collect_points_list Tpoint (@nil Tpoint).

Ltac number_aux Tpoint lvar cpt :=
  match constr:(lvar) with
    | nil          => constr:(@nil (prodT Tpoint positive))
    | cons ?H ?T => let scpt := eval vm_compute in (Pos.succ cpt) in
                    let lvar2 := number_aux Tpoint T scpt in
                      constr:(cons (@pairT  Tpoint positive H cpt) lvar2)
  end.

Ltac number Tpoint lvar := number_aux Tpoint lvar (1%positive).

Ltac build_numbered_points_list Tpoint :=
  let lvar := collect_points Tpoint in number Tpoint lvar.

Ltac List_assoc Tpoint elt lst :=
  match constr:(lst) with
    | nil => fail
    | (cons (@pairT Tpoint positive ?X1 ?X2) ?X3) =>
      match constr:(elt = X1) with
        | (?X1 = ?X1) => constr:(X2)
        | _ => List_assoc Tpoint elt X3
      end
  end.

Definition Tagged P : Prop := P.

Lemma PropToTagged : forall P : Prop, P -> Tagged P.
Proof. trivial. Qed.