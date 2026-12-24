From Stdlib Require Import Recdef.
From Stdlib Require Import NArith.
From Stdlib Require Import Lia.
Require Import GeoCoq.Coinc.Utils.sets.

Module SSPWP := WPropertiesOn SetOfSetsOfPairsOfPositiveOrderedType SSP.

Module SSPWEqP := WEqPropertiesOn SetOfSetsOfPairsOfPositiveOrderedType SSP.

Lemma proper_0 : Proper (SP.Equal ==> eq) (fun s => negb (SP.is_empty s)).
Proof.
intros x y Hxy; f_equal; apply SPWP.Dec.F.is_empty_m, Hxy.
Qed.

Lemma proper_1 : forall s1,
  Proper (SP.Equal ==> eq)
  (fun s2 : SSP.elt => negb (SP.is_empty (SP.inter s1 s2))).
Proof.
intros s1 x y HXY; apply proper_0, SPWP.inter_equal_2, HXY.
Qed.

Definition exists_witness (f : SSP.elt -> bool) (s : SSP.t) : option SSP.elt :=
  SSP.choose (SSP.filter f s).

Lemma exists_witness_ok : forall e f s,
  Proper (SP.Equal ==> eq) f ->
  exists_witness f s = Some e -> SSP.In e s.
Proof.
intros e f s HP HEW; unfold exists_witness in HEW.
apply SSPWEqP.MP.Dec.F.mem_2.
apply SSPWEqP.choose_mem_1 in HEW.
rewrite SSPWEqP.filter_mem in HEW; [|assumption].
apply andb_true_iff in HEW; destruct HEW as [HIn _]; exact HIn.
Qed.

Definition pick_lengths_aux (s1 : SSP.elt) (ss : SSP.t)
                            : (option (SSP.elt * SSP.elt)) :=
  match (exists_witness (fun s2 => negb (SP.is_empty (SP.inter s1 s2))) ss) with
  | None    => None
  | Some s2 => Some(s1,s2)
  end.

Definition pick_lengths (ss : SSP.t) : (option (SSP.elt * SSP.elt)) :=
  match (exists_witness (fun s =>
                           match (pick_lengths_aux s (SSP.remove s ss)) with
                           | None => false
                           | _    => true
                           end) ss) with
  | None    => None
  | Some s1 => pick_lengths_aux s1 (SSP.remove s1 ss)
  end.

Definition eqop (p1 p2 : option SSP.elt) :=
  match p1,p2 with
    | None, None => True
    | Some s1, Some s2 => True
    | _, _ => False
  end.

Lemma proper_2_aux : Proper (SSP.Equal ==> eqop) SSP.choose.
Proof.
intros x y Hxy; unfold eqop.
case_eq (SSP.choose x); case_eq (SSP.choose y);
  [intros; exact I| | |intros; exact I].
- intros HCN e HCS.
  apply SSP.choose_spec1 in HCS; apply SSP.choose_spec2 in HCN.
  rewrite Hxy in HCS; apply SSPWEqP.MP.empty_is_empty_1 in HCN.
  rewrite HCN in HCS; apply SSPWEqP.MP.Dec.F.empty_iff in HCS; exact HCS.
- intros e HCS HCN.
  apply SSP.choose_spec1 in HCS; apply SSP.choose_spec2 in HCN.
  rewrite Hxy in HCN; apply SSPWEqP.MP.empty_is_empty_1 in HCN.
  rewrite HCN in HCS; apply SSPWEqP.MP.Dec.F.empty_iff in HCS; exact HCS.
Qed.

Lemma proper_2 : forall (f1 f2 : SSP.elt -> bool) (s1 s2 : SSP.t),
  Proper (SP.Equal ==> eq) f1 ->
  (forall x, f1 x = f2 x) ->
  SSP.Equal s1 s2 ->
  eqop (exists_witness f1 s1) (exists_witness f2 s2).
Proof.
intros f1 f2 s1 s2 Hf1 Hf Hs.
apply proper_2_aux, SSPWEqP.MP.Dec.F.filter_ext; assumption.
Qed.

Definition eqopp (p1 p2 : option (SSP.elt * SSP.elt)) :=
  match p1,p2 with
  | None   , None    => True
  | Some s1, Some s2 => True
  | _      , _       => False
  end.

Lemma proper_3 : Proper (SP.Equal ==> SSP.Equal ==> eqopp) pick_lengths_aux.
Proof.
intros x1 y1 HXY1 x2 y2 HXY2; unfold pick_lengths_aux.
assert (HEq : eqop (exists_witness (fun s2 : SSP.elt =>
                                      negb (SP.is_empty (SP.inter x1 s2))) x2)
                   (exists_witness (fun s2 : SSP.elt =>
                                      negb (SP.is_empty (SP.inter y1 s2))) y2)).
  {
  apply proper_2; [apply proper_1| |assumption].
  intro x; apply proper_0, SPWP.inter_equal_1, HXY1.
  }
revert HEq.
destruct (exists_witness (fun s2 : SSP.elt =>
                            negb (SP.is_empty (SP.inter x1 s2))) x2);
destruct (exists_witness (fun s2 : SSP.elt =>
                            negb (SP.is_empty (SP.inter y1 s2))) y2);
simpl; tauto.
Qed.

Lemma pick_lengths_ok_1 : forall s1 s2 ss,
  pick_lengths ss = Some(s1,s2) ->
  SSP.In s1 ss.
Proof.
intros s1 s2 ss H; unfold pick_lengths in H.
case_eq (exists_witness (fun s : SSP.elt =>
                           match pick_lengths_aux s (SSP.remove s ss) with
                           | Some _ => true
                           | None   => false
                           end) ss);
[|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_lengths_aux in H.
case_eq (exists_witness (fun s2 : SSP.elt =>
                           negb (SP.is_empty (SP.inter e1 s2)))
                        (SSP.remove e1 ss));
[|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
eapply exists_witness_ok; [|exact HEW1].
intros x y HXY; cbv beta.
assert (HEq : eqopp (pick_lengths_aux x (SSP.remove x ss))
                    (pick_lengths_aux y (SSP.remove y ss)))
  by (apply proper_3; [|apply SSPWP.Dec.F.remove_m]; easy).
revert HEq.
destruct (pick_lengths_aux x (SSP.remove x ss));
destruct (pick_lengths_aux y (SSP.remove y ss));
simpl; intro HEq; [reflexivity|destruct HEq|destruct HEq|reflexivity].
Qed.

Lemma pick_lengths_ok_2 : forall s1 s2 ss,
  pick_lengths ss = Some(s1,s2) ->
  SSP.In s2 (SSP.remove s1 ss).
Proof.
intros s1 s2 ss H; unfold pick_lengths in H.
case_eq (exists_witness (fun s : SSP.elt =>
                           match pick_lengths_aux s (SSP.remove s ss) with
                           | Some _ => true
                           | None   => false
                           end) ss);
[|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_lengths_aux in H.
case_eq (exists_witness (fun s2 : SSP.elt =>
                           negb (SP.is_empty (SP.inter e1 s2)))
                        (SSP.remove e1 ss));
[|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
apply exists_witness_ok
  with (fun s2 : SSP.elt => negb (SP.is_empty (SP.inter s1 s2)));
[apply proper_1|exact HEW2].
Qed.

Function identify_lengths (ss : SSP.t) {measure SSP.cardinal ss}
                        : SSP.t :=
  let lengths := pick_lengths ss in
    match lengths with
      |None         => ss
      |Some (s1,s2) => let auxsetofsets := SSP.remove s2 (SSP.remove s1 ss) in
                       let auxset := SP.union s1 s2 in
                       let newss := SSP.add auxset auxsetofsets in
                         identify_lengths newss
    end.
Proof.
intros.
assert (S(SSP.cardinal (SSP.remove s1 ss)) = SSP.cardinal ss).
apply SSPWP.remove_cardinal_1.
apply pick_lengths_ok_1 with s2.
assumption.
assert (S(S(SSP.cardinal (SSP.remove s2 (SSP.remove s1 ss)))) =
        S(SSP.cardinal (SSP.remove s1 ss))).
apply eq_S.
apply SSPWP.remove_cardinal_1.
apply pick_lengths_ok_2.
assumption.
assert (HR1 : S(S(SSP.cardinal (SSP.remove s2 (SSP.remove s1 ss)))) =
              SSP.cardinal ss).
transitivity (S(SSP.cardinal (SSP.remove s1 ss))); assumption.
elim (SSPWP.In_dec (SP.union s1 s2) (SSP.remove s2 (SSP.remove s1 ss)));
intro HDec.
- assert (HR2 : SSP.cardinal (SSP.add (SP.union s1 s2)
                                      (SSP.remove s2 (SSP.remove s1 ss))) =
                SSP.cardinal (SSP.remove s2 (SSP.remove s1 ss)));
  [apply SSPWP.add_cardinal_1; easy|rewrite HR2, <- HR1; apply le_S, le_n].
- assert (HR2 : SSP.cardinal (SSP.add (SP.union s1 s2)
                                      (SSP.remove s2 (SSP.remove s1 ss))) =
                S(SSP.cardinal (SSP.remove s2 (SSP.remove s1 ss))));
  [apply SSPWP.add_cardinal_2; easy|rewrite HR2, <- HR1; apply le_n].
Defined.

Definition test_cong (ss : SSP.t) p1 p2 p3 p4 : bool :=
  let newss := identify_lengths ss in
    SSP.exists_ (fun s => SP.mem (p1,p2) s && SP.mem (p3,p4) s) newss.

Lemma pair_eq_cases : forall a b p q,
  SP.E.eq (a, b) (p, q) -> (a = p /\ b = q) \/ (a = q /\ b = p).
Proof.
intros a b p q [Hf Hs]; unfold fstpp, sndpp, Pos.eq in *; lia.
Qed.

Section Cong_refl.

Context {CONGpoint : Type}
        {CTCong    : CONGpoint -> CONGpoint -> CONGpoint -> CONGpoint -> Prop}
        {CT        : Cong_theory CONGpoint CTCong}.

Lemma CTcong_right_comm : forall A B C D, CTCong A B C D -> CTCong A B D C.
Proof.
intros A B C D HCong.
apply CTcong_sym, CTcong_left_comm, CTcong_sym, HCong.
Qed.

Lemma CTcong_comm : forall A B C D, CTCong A B C D -> CTCong B A D C.
Proof.
intros A B C D HCong.
apply CTcong_left_comm, CTcong_right_comm, HCong.
Qed.

Lemma CTcong_pseudo_refl : forall A B, CTCong A B B A.
Proof.
intros A B.
apply CTcong_left_comm, CTcong_refl.
Qed.

Lemma CTcong_seg : forall A B C D X Y Z W,
  CTCong A B C D ->
  (X = A /\ Y = B \/ X = B /\ Y = A \/ X = C /\ Y = D \/ X = D /\ Y = C) ->
  (Z = A /\ W = B \/ Z = B /\ W = A \/ Z = C /\ W = D \/ Z = D /\ W = C) ->
  CTCong X Y Z W.
Proof.
intros A B C D X Y Z W HCong [[]|[[]|[[]|[]]]] [[]|[[]|[[]|[]]]]; subst;
solve [apply CTcong_refl|apply CTcong_pseudo_refl
      |assumption
      |apply CTcong_left_comm; assumption
      |apply CTcong_right_comm; assumption
      |apply CTcong_comm; assumption|apply CTcong_sym; assumption
      |apply CTcong_left_comm, CTcong_sym; assumption
      |apply CTcong_right_comm, CTcong_sym; assumption
      |apply CTcong_comm, CTcong_sym; assumption].
Qed.

Definition ss_ok (ss : SSP.t) (interp: positive -> CONGpoint) :=
  forall s, SSP.mem s ss = true ->
  forall p1 p2 p3 p4, SP.mem (p1,p2) s && SP.mem (p3,p4) s = true ->
    CTCong (interp p1) (interp p2) (interp p3) (interp p4).

Lemma identify_lengths_ok : forall ss interp,
  ss_ok ss interp -> ss_ok (identify_lengths ss) interp.
Proof.
intros ss interp HSS.
apply (let P ss newss :=
       ss_ok ss interp -> ss_ok newss interp in
         identify_lengths_ind P); [|clear HSS ss|assumption].
- intros ss0 lengths e H; assumption.
- intros ss suitablepairofsets s1 s2 Hs1s2 auxsetofsets auxset newss H HSS.
  assert (Hs1 := pick_lengths_ok_1 s1 s2 ss Hs1s2).
  assert (Hs2 := pick_lengths_ok_2 s1 s2 ss Hs1s2).
  apply SSPWEqP.MP.Dec.F.remove_3 in Hs2.
  apply H; clear H.
  intros s Hmem p1 p2 p3 p4 Hmemp.
  unfold newss in Hmem; clear newss.
  elim (SSP.E.eq_dec auxset s); intro HEq.
  + rewrite <- HEq in *; clear HEq Hmem s.
    unfold suitablepairofsets in Hs1s2; clear suitablepairofsets.
    unfold pick_lengths in Hs1s2.
    case_eq (exists_witness
            (fun s : SSP.elt =>
             match pick_lengths_aux s (SSP.remove s ss) with
             | Some _ => true
             | None   => false
             end) ss);
    [|intro HEW; rewrite HEW in Hs1s2; discriminate Hs1s2].
    intros e1 HEW; rewrite HEW in *; clear HEW.
    unfold pick_lengths_aux in *.
    case_eq (exists_witness
            (fun s2 : SSP.elt => negb (SP.is_empty (SP.inter e1 s2)))
            (SSP.remove e1 ss));
      [|intro HEW; rewrite HEW in Hs1s2; discriminate Hs1s2].
    intros e2 HEW; rewrite HEW in *.
    injection Hs1s2; intros He2s2 He1s1.
    rewrite He2s2, He1s1 in *; clear He2s2 He1s1 Hs1s2 e2 e1.
    apply SSP.choose_spec1, SSPWEqP.MP.Dec.F.filter_2 in HEW; [|apply proper_1].
    apply eq_sym, negb_sym, not_true_iff_false in HEW.
    rewrite SP.is_empty_spec, SPWP.cardinal_Empty in HEW.
    apply SPWP.cardinal_inv_2b in HEW.
    destruct HEW as [(e1,e2) He].
    apply SP.inter_spec in He.
    destruct He as [Hes1 Hes2].
    rewrite andb_true_iff in Hmemp.
    destruct Hmemp as [Hmemp1 Hmemp2].
    cut (forall p q, SP.mem (p, q) auxset = true ->
              CTCong (interp e1) (interp e2) (interp p) (interp q)).
    * intro Haux.
      apply CTcong_trans with (interp e1) (interp e2);
        [apply CTcong_sym|]; apply Haux; assumption.
    * intros p q Hmemp.
      apply SPWP.Dec.F.mem_2, SPWP.Dec.F.union_1 in Hmemp.
      rewrite SSPWP.Dec.F.mem_iff in *.
      rewrite 2 SPWP.Dec.F.mem_iff in *.
      destruct Hmemp; [apply (HSS s1 Hs1)|apply (HSS s2 Hs2)];
        apply andb_true_iff; split; assumption.
  + rewrite SSPWP.Dec.F.add_neq_b in Hmem; [|assumption].
    apply SSPWEqP.MP.Dec.F.mem_2 in Hmem.
    do 2 (apply SSPWEqP.MP.Dec.F.remove_3 in Hmem).
    apply SSPWEqP.MP.Dec.F.mem_1 in Hmem.
    apply (HSS s); assumption.
Qed.

Lemma test_cong_ok : forall ss interp p1 p2 p3 p4,
  ss_ok ss interp ->
  test_cong ss p1 p2 p3 p4 = true ->
  CTCong (interp p1) (interp p2) (interp p3) (interp p4).
Proof.
intros ss interp p1 p2 p3 p4 HSS HTC; unfold test_cong in HTC.
assert (HSS2 : ss_ok (identify_lengths ss) interp)
  by (apply identify_lengths_ok, HSS).
apply SSPWEqP.MP.Dec.F.exists_2 in HTC.
- destruct HTC as [s [HIn Hmem]].
  apply HSS2 with s; [apply SSPWEqP.MP.Dec.F.mem_1, HIn|exact Hmem].
- intros x y Hxy.
  assert (HmemEq : forall p q, SP.mem (p,q) x = SP.mem (p,q) y)
    by (intros; apply SPWP.Dec.F.mem_m; [unfold Pos.eq|]; auto).
  rewrite 2 HmemEq; reflexivity.
Qed.

Lemma ss_ok_empty : forall interp,
  ss_ok SSP.empty interp.
Proof.
intros interp ss Hmem1.
rewrite SSPWEqP.MP.Dec.F.empty_b in Hmem1.
discriminate.
Qed.

Lemma collect_congs :
  forall (A B C D : CONGpoint) (HCong : CTCong A B C D) pa pb pc pd ss
         (interp :  positive -> CONGpoint),
  interp pa = A ->
  interp pb = B ->
  interp pc = C ->
  interp pd = D ->
  ss_ok ss interp ->
  ss_ok (SSP.add (SP.add (pa,pb) (SP.add (pc,pd) SP.empty)) ss) interp.
Proof.
intros A B C D HCong pa pb pc pd ss interp HA HB HC HD HSS s Hs p1 p2 p3 p4
  Hmem.
apply SSPWEqP.MP.Dec.F.mem_2, SSPWEqP.MP.Dec.F.add_iff in Hs.
rewrite andb_true_iff in Hmem; destruct Hmem as [Hmem1 Hmem2].
destruct Hs as [HsE|HIn].
- assert (HSeg : forall p q, SP.mem (p, q) s = true ->
                   interp p = A /\ interp q = B \/
                   interp p = B /\ interp q = A \/
                   interp p = C /\ interp q = D \/
                   interp p = D /\ interp q = C).
    {
    intros p q Hpq.
    assert (HmemR : SP.mem (p, q) (SP.add (pa, pb) (SP.add (pc, pd) SP.empty)) =
                    SP.mem (p, q) s)
      by (apply SPWP.Dec.F.mem_m; [unfold Pos.eq|]; auto).
    rewrite <- HmemR in Hpq; apply SPWP.Dec.F.mem_2 in Hpq.
    rewrite 2 SPWP.Dec.F.add_iff, SPWP.Dec.F.empty_iff in Hpq.
    destruct Hpq as [Hpq|[Hpq|[]]]; apply pair_eq_cases in Hpq;
    destruct Hpq as [[Hp Hq]|[Hp Hq]]; subst p q;
    rewrite ?HA, ?HB, ?HC, ?HD; tauto.
    }
  apply CTcong_seg with A B C D; [exact HCong|apply HSeg..]; assumption.
- apply (HSS s); [apply SSPWEqP.MP.Dec.F.mem_1, HIn|].
  rewrite Hmem1, Hmem2; reflexivity.
Qed.

Definition list_assoc_inv :=
  (fix list_assoc_inv_rec (A:Type) (B:Set)
                          (eq_dec:forall e1 e2:B, {e1 = e2} + {e1 <> e2})
                          (lst : list (prodT A B)) {struct lst} : B -> A -> A :=
  fun (key:B) (default:A) =>
    match lst with
    | nil                => default
    | cons (pairT v e) l =>
        match eq_dec e key with
        | left _  => v
        | right _ => list_assoc_inv_rec A B eq_dec l key default
        end
    end).

Lemma positive_dec : forall (p1 p2:positive), {p1=p2}+{~p1=p2}.
Proof.
decide equality.
Defined.

Definition interp (lvar : list (CONGpoint * positive)) (Default : CONGpoint)
                  : positive -> CONGpoint :=
  fun p => list_assoc_inv CONGpoint positive positive_dec lvar p Default.

End Cong_refl.