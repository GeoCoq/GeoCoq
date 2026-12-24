From Stdlib Require Import Recdef.
From Stdlib Require Import Arith.
From Stdlib Require Import NArith.
Require Import GeoCoq.Coinc.Utils.sets.

Module SSWP := WPropertiesOn SetOfSetsOfPositiveOrderedType SS.

Module SSWEqP := WEqPropertiesOn SetOfSetsOfPositiveOrderedType SS.

Module SPWEqP := WEqPropertiesOn SetOfPairsOfPositiveOrderedType SP.

Definition pick_line (s : SS.elt) (sp : SP.t) :=
  SP.exists_ (fun p => (S.mem (fstpp p) s) && (S.mem (sndpp p) s)) sp.

Lemma proper_00 : forall s,
  Proper
  ((fun t1 t2 : SetOfPairsOfPositiveOrderedType.t =>
    Pos.eq (fstpp t1) (fstpp t2) /\ Pos.eq (sndpp t1) (sndpp t2)) ==> eq)
  (fun p : SP.elt =>
   S.mem (fstpp p) s && S.mem (sndpp p) s).
Proof.
intros s x y [Hxyfst Hxysnd].
rewrite Hxyfst, Hxysnd; reflexivity.
Qed.

Lemma proper_0 :
  Proper (S.Equal ==> eq ==> eq) pick_line.
Proof.
intros x1 y1 HXY1 x2 y2 HXY2; subst x2.
unfold pick_line, SP.exists_, SP.Raw.exists_.
induction (SP.this y2) as [|a l IHl]; [reflexivity|simpl].
rewrite (SWP.Dec.F.mem_m (eq_refl (fstpp a)) HXY1),
        (SWP.Dec.F.mem_m (eq_refl (sndpp a)) HXY1), IHl.
reflexivity.
Qed.

Lemma proper_1 : forall s1 sp,
  Proper (S.Equal ==> eq)
  (fun s2 : SS.elt => pick_line (S.inter s1 s2) sp).
Proof.
intros s1 sp x y HXY.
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

Definition pick_lines_aux (s1 : SS.elt)
                          (ss : SS.t)
                          (sp : SP.t)
                          : (option (SS.elt * SS.elt)) :=
  match ((exists_witness (fun s2 => let i := S.inter s1 s2 in
                                    pick_line i sp)) ss) with
    | None => None
    | Some s2 => Some(s1,s2)
  end.

Definition pick_lines (ss : SS.t) (sp : SP.t)
                      : (option (SS.elt * SS.elt)) :=
  match (exists_witness (fun s =>
                           match (pick_lines_aux s (SS.remove s ss) sp) with
                             | None => false
                             | _ => true
                           end) ss) with
    | None => None
    | Some s1 => pick_lines_aux s1 (SS.remove s1 ss) sp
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
  Proper (S.Equal ==> SS.Equal ==> eq ==> eqopp) pick_lines_aux.
Proof.
intros x1 y1 HXY1 x2 y2 HXY2 x3 y3 HXY3; subst x3; unfold pick_lines_aux.
assert (HEq : eqop (exists_witness (fun s2 : SS.elt =>
                                      pick_line (S.inter x1 s2) y3) x2)
                   (exists_witness (fun s2 : SS.elt =>
                                      pick_line (S.inter y1 s2) y3) y2)).
  {
  apply proper_2; [apply proper_1|apply proper_1| |assumption].
  intro x; apply proper_0; [apply SWP.inter_equal_1, HXY1|reflexivity].
  }
revert HEq.
destruct (exists_witness (fun s2 : SS.elt =>
                            pick_line (S.inter x1 s2) y3) x2);
  destruct (exists_witness (fun s2 : SS.elt =>
                              pick_line (S.inter y1 s2) y3) y2);
  simpl; tauto.
Qed.

Lemma pick_lines_ok_1 : forall s1 s2 ss sp,
  pick_lines ss sp = Some(s1,s2) ->
  SS.In s1 ss.
Proof.
intros s1 s2 ss sp H; unfold pick_lines in H.
case_eq (exists_witness (fun s : SS.elt =>
                           match pick_lines_aux s (SS.remove s ss) sp with
                           | Some _ => true
                           | None => false
                           end) ss);
  [|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_lines_aux in H.
case_eq (exists_witness (fun s2 : SS.elt => pick_line (S.inter e1 s2) sp)
                        (SS.remove e1 ss));
  [|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
eapply exists_witness_ok; [|exact HEW1].
intros x y HXY; cbv beta.
assert (HEq : eqopp (pick_lines_aux x (SS.remove x ss) sp)
                    (pick_lines_aux y (SS.remove y ss) sp))
  by (apply proper_3; [|apply SSWP.Dec.F.remove_m|];
      [assumption..|reflexivity|reflexivity]).
revert HEq.
destruct (pick_lines_aux x (SS.remove x ss) sp);
  destruct (pick_lines_aux y (SS.remove y ss) sp);
  simpl; intro HEq; [reflexivity|destruct HEq|destruct HEq|reflexivity].
Qed.

Lemma pick_lines_ok_2 : forall s1 s2 ss sp,
  pick_lines ss sp = Some(s1,s2) ->
  SS.In s2 (SS.remove s1 ss).
Proof.
intros s1 s2 ss sp H; unfold pick_lines in H.
case_eq (exists_witness (fun s : SS.elt =>
                           match pick_lines_aux s (SS.remove s ss) sp with
                           | Some _ => true
                           | None => false
                           end) ss);
  [|intro HEW; rewrite HEW in H; discriminate H].
intros e1 HEW1; rewrite HEW1 in H; unfold pick_lines_aux in H.
case_eq (exists_witness (fun s2 : SS.elt => pick_line (S.inter e1 s2) sp)
                        (SS.remove e1 ss));
  [|intro HEW2; rewrite HEW2 in H; discriminate H].
intros e2 HEW2; rewrite HEW2 in H; injection H; intros; subst e1 e2.
apply exists_witness_ok
  with (fun s2 : SS.elt => pick_line (S.inter s1 s2) sp);
  [apply proper_1|exact HEW2].
Qed.

Fixpoint identify_lines (ss : SS.t) (sp : SP.t) (n : nat)
                        : SS.t :=
  let lines := pick_lines ss sp in
    match n, lines with
      | Datatypes.S k, Some (s1,s2) =>
         let auxsetofsets := SS.remove s2 (SS.remove s1 ss) in
         let auxset := S.union s1 s2 in
         let newss := SS.add auxset auxsetofsets in
         identify_lines newss sp k
      | _            , _            => ss
    end.

Definition test_col (ss : SS.t) (sp : SP.t) p1 p2 p3 : bool :=
  let newss := identify_lines ss sp (SS.cardinal ss) in
    SS.exists_ (fun s => S.mem p1 s && S.mem p2 s && S.mem p3 s) newss.

Lemma fstpp_sndpp : forall a b,
  (fstpp (a, b) = a /\ sndpp (a, b) = b) \/
  (fstpp (a, b) = b /\ sndpp (a, b) = a).
Proof.
intros a b; unfold fstpp, sndpp.
destruct (Pos.leb_spec a b) as [Hle|Hlt]; [left|right];
  [rewrite Pos.min_l, Pos.max_r|rewrite Pos.min_r, Pos.max_l];
  auto using Pos.lt_le_incl.
Qed.

Section Col_refl.

Context {COLTpoint : Type}
        {CTCol     : COLTpoint -> COLTpoint -> COLTpoint -> Prop}
        {CT        : Col_theory COLTpoint CTCol}.

Lemma CTcol_permutation_5 : forall A B C : COLTpoint,
  CTCol A B C -> CTCol A C B.
Proof.
apply CTcol_permutation_2.
Qed.

Lemma CTcol_permutation_2 : forall A B C : COLTpoint,
  CTCol A B C -> CTCol C A B.
Proof.
intros A B C HCol.
apply CTcol_permutation_1, CTcol_permutation_1, HCol.
Qed.

Lemma CTcol_permutation_3 : forall A B C : COLTpoint,
  CTCol A B C -> CTCol C B A.
Proof.
intros A B C HCol.
apply CTcol_permutation_5, CTcol_permutation_2, HCol.
Qed.

Lemma CTcol_permutation_4 : forall A B C : COLTpoint,
  CTCol A B C -> CTCol B A C.
Proof.
intros A B C HCol.
apply CTcol_permutation_5, CTcol_permutation_1, HCol.
Qed.

Lemma CTcol_trivial_1 : forall A B : COLTpoint, CTCol A A B.
Proof.
apply CTcol_trivial.
Qed.

Lemma CTcol_trivial_2 : forall A B : COLTpoint, CTCol A B B.
Proof.
intros A B.
apply CTcol_permutation_2, CTcol_trivial_1.
Qed.

Lemma CTcol_in3 : forall A B C X Y Z : COLTpoint,
  CTCol A B C ->
  (X = A \/ X = B \/ X = C) ->
  (Y = A \/ Y = B \/ Y = C) ->
  (Z = A \/ Z = B \/ Z = C) ->
  CTCol X Y Z.
Proof.
intros A B C X Y Z HCol [|[|]] [|[|]] [|[|]]; subst;
  solve [assumption
        |apply CTcol_trivial_1|apply CTcol_trivial_2
        |apply CTcol_permutation_1, CTcol_trivial_1
        |apply CTcol_permutation_1, HCol|apply CTcol_permutation_2, HCol
        |apply CTcol_permutation_3, HCol|apply CTcol_permutation_4, HCol
        |apply CTcol_permutation_5, HCol].
Qed.

Definition ss_ok (ss : SS.t) (interp: positive -> COLTpoint) :=
  forall s, SS.mem s ss = true ->
  forall p1 p2 p3, S.mem p1 s && S.mem p2 s && S.mem p3 s = true ->
    CTCol (interp p1) (interp p2) (interp p3).

Definition sp_ok (sp : SP.t) (interp: positive -> COLTpoint) :=
  forall p, SP.mem p sp = true -> interp (fstpp p) <> interp (sndpp p).

Lemma strong_induction : forall (P: nat -> Prop),
  (forall m, (forall n, n < m -> P n) -> P m) ->
  forall n, P n.
Proof.
intros P IH.
assert (P0 : P 0) by (apply IH; intros m H; exfalso; inversion H).
intros n; destruct n as [|n]; [auto|].
cut (forall n, (forall m, m <= n -> P m)); [eauto|clear n].
intro n; induction n; intros m Hm; inversion Hm; [auto| |eauto].
subst; apply IH; intros; apply IHn; apply Nat.succ_le_mono; auto.
Qed.

Lemma identify_lines_ok : forall ss sp interp,
  ss_ok ss interp -> sp_ok sp interp ->
  ss_ok (identify_lines ss sp (SS.cardinal ss)) interp.
Proof.
intros ss.
assert (Hn : exists n, SS.cardinal ss = n) by (exists (SS.cardinal ss); auto).
destruct Hn as [n Hn]; rewrite Hn; clear Hn; revert ss.
induction n  as [n IHn] using strong_induction.
intros ss sp interp HSS HSP; simpl; destruct n; simpl; [auto|].
assert (Hs1s2 : exists s1s2, pick_lines ss sp = s1s2)
  by (exists (pick_lines ss sp); auto).
destruct Hs1s2 as [p Hs1s2].
revert Hs1s2; elim p; [intros [s1 s2] Hs1s2|intro H; rewrite H; auto].
rewrite Hs1s2; assert (Hs1 := Hs1s2); assert (Hs2 := Hs1s2).
apply pick_lines_ok_1 in Hs1; apply pick_lines_ok_2 in Hs2.
apply IHn; [auto|clear IHn p|auto].
apply SSWP.FM.remove_3 in Hs2; intros s Hmem p1 p2 p3 Hmemp.
do 2 (rewrite andb_true_iff in Hmemp).
destruct Hmemp as [[Hmemp1 Hmemp2] Hmemp3].
assert (HEq : S.Equal (S.union s1 s2) s \/ ~ S.Equal (S.union s1 s2) s)
  by (rewrite <- S.equal_spec; elim (S.equal (S.union s1 s2) s); auto).
destruct HEq as [HEq|HEq].
2:{
  rewrite SSWP.FM.add_neq_b in Hmem; [|auto]; apply HSS with s.
  - apply SSWP.FM.mem_2, SSWP.FM.remove_3, SSWP.FM.remove_3, SSWP.FM.mem_1
      in Hmem; auto.
  - do 2 (rewrite andb_true_iff); repeat split; auto.
  }
rewrite <- (SWP.FM.mem_m (eq_refl p1) HEq) in Hmemp1.
rewrite <- (SWP.FM.mem_m (eq_refl p2) HEq) in Hmemp2.
rewrite <- (SWP.FM.mem_m (eq_refl p3) HEq) in Hmemp3.
unfold pick_lines in Hs1s2.
case_eq (exists_witness
              (fun s : SS.elt =>
               match pick_lines_aux s (SS.remove s ss) sp with
               | Some _ => true
               | None => false
               end) ss); [|intro HEW; rewrite HEW in *; discriminate].
intros e1 HEW; rewrite HEW in *; clear HEW.
unfold pick_lines_aux in *.
case_eq (exists_witness (fun s2 : SS.elt => pick_line (S.inter e1 s2) sp)
                        (SS.remove e1 ss));
  [|intro HEW; rewrite HEW in *; discriminate].
intros e2 HEW; rewrite HEW in *.
injection Hs1s2; intros He2s2 He1s1.
rewrite He2s2, He1s1 in *; clear He2s2 He1s1 Hs1s2 e2 e1.
case_eq (pick_line (S.inter s1 s2) sp);
  [|intro HEW2; unfold exists_witness in *; apply SS.choose_spec1 in HEW;
    apply SSWP.FM.filter_2 in HEW; try apply proper_1;
    rewrite HEW2 in *; discriminate].
clear HEW; intro HEW; unfold pick_line in HEW.
apply SPWEqP.exists_mem_4 in HEW; [|apply proper_00].
destruct HEW as [x [HmemSP HmemS]].
rewrite andb_true_iff in HmemS; destruct HmemS as [Hmemfsts Hmemsnds].
apply HSP in HmemSP.
apply SWP.FM.mem_2 in Hmemfsts; apply SWP.FM.mem_2 in Hmemsnds.
apply S.inter_spec in Hmemfsts; destruct Hmemfsts as [Hfss1 Hfss2].
apply S.inter_spec in Hmemsnds; destruct Hmemsnds as [Hsss1 Hsss2].
apply SWP.FM.mem_2, SWP.FM.union_1 in Hmemp1.
apply SWP.FM.mem_2, SWP.FM.union_1 in Hmemp2.
apply SWP.FM.mem_2, SWP.FM.union_1 in Hmemp3.
assert (HColp : forall p, S.In p s1 \/ S.In p s2 ->
                  CTCol (interp (fstpp x)) (interp (sndpp x)) (interp p)).
  {
  intros p [HInp|HInp]; [apply HSS with s1|apply HSS with s2];
    try (apply SSWP.FM.mem_1; assumption);
    do 2 (rewrite andb_true_iff); repeat split; apply SWP.FM.mem_1; assumption.
  }
apply CTcol3 with (interp (fstpp x)) (interp (sndpp x));
  [assumption|apply HColp..]; assumption.
Defined.

Lemma test_col_ok : forall ss sp interp p1 p2 p3,
  ss_ok ss interp -> sp_ok sp interp ->
  test_col ss sp p1 p2 p3 = true ->
  CTCol (interp p1) (interp p2) (interp p3).
Proof.
intros ss sp interp p1 p2 p3 HSS HSP HTC; unfold test_col in *.
assert (HSS2 : ss_ok (identify_lines ss sp (SS.cardinal ss)) interp)
  by (apply identify_lines_ok; assumption).
apply SSWEqP.MP.Dec.F.exists_2 in HTC.
- destruct HTC as [s [HIn Hmem]].
  apply HSS2 with s; [apply SSWEqP.MP.Dec.F.mem_1, HIn|exact Hmem].
- intros x y Hxy.
  assert (HmemEq : forall p, S.mem p x = S.mem p y)
    by (intro; apply SWP.Dec.F.mem_m; auto).
  do 3 (rewrite HmemEq); reflexivity.
Defined.

Lemma ss_ok_empty : forall interp,
  ss_ok SS.empty interp.
Proof.
intros interp ss Hmem1 p1 p2 p3 Hmem2.
rewrite SSWEqP.MP.Dec.F.empty_b in Hmem1.
discriminate.
Qed.

Lemma sp_ok_empty : forall interp,
  sp_ok SP.empty interp.
Proof.
intros interp p Hp.
rewrite SPWEqP.MP.Dec.F.empty_b in Hp.
discriminate.
Qed.

Lemma collect_cols :
  forall (A B C : COLTpoint) (HCol : CTCol A B C) pa pb pc ss
         (interp :  positive -> COLTpoint),
  interp pa = A ->
  interp pb = B ->
  interp pc = C ->
  ss_ok ss interp ->
  ss_ok (SS.add (S.add pa (S.add pb (S.add pc S.empty))) ss) interp.
Proof.
intros A B C HCol pa pb pc ss interp HA HB HC HSS s Hs p1 p2 p3 Hmem.
apply SSWEqP.MP.Dec.F.mem_2, SSWEqP.MP.Dec.F.add_iff in Hs.
do 2 (rewrite andb_true_iff in Hmem).
destruct Hmem as [[Hmem1 Hmem2] Hmem3].
destruct Hs as [HsE|HIn].
- assert (HInterp : forall p, S.mem p s = true ->
                      interp p = A \/ interp p = B \/ interp p = C).
    {
    intros p Hp; rewrite <- (SWP.Dec.F.mem_m (eq_refl p) HsE) in Hp.
    apply SWP.Dec.F.mem_2 in Hp.
    rewrite 3 SWP.Dec.F.add_iff, SWP.Dec.F.empty_iff in Hp.
    destruct Hp as [Hp|[Hp|[Hp|[]]]]; rewrite <- Hp; auto.
    }
  apply CTcol_in3 with A B C; [exact HCol|apply HInterp..]; assumption.
- apply HSS with s; [apply SSWEqP.MP.Dec.F.mem_1, HIn|].
  rewrite Hmem1, Hmem2, Hmem3; reflexivity.
Qed.

Lemma sp_ok_pair : forall (interp : positive -> COLTpoint) a b,
  interp a <> interp b -> interp (fstpp (a, b)) <> interp (sndpp (a, b)).
Proof.
intros interp a b Hab.
destruct (fstpp_sndpp a b) as [[Ha Hb]|[Ha Hb]]; rewrite Ha, Hb; auto.
Qed.

Lemma sp_ok_add : forall p sp interp,
  interp (fstpp p) <> interp (sndpp p) ->
  sp_ok sp interp -> sp_ok (SP.add p sp) interp.
Proof.
intros p sp interp Hp HSP q Hq.
apply SPWEqP.MP.Dec.F.mem_2, SPWEqP.MP.Dec.F.add_iff in Hq.
destruct Hq as [[HEq1 HEq2]|HIn]; [rewrite <- HEq1, <- HEq2; exact Hp|].
apply HSP, SPWEqP.MP.Dec.F.mem_1, HIn.
Qed.

Lemma collect_diffs :
  forall (A B : COLTpoint) (H : A <> B) pa pb sp
         (interp :  positive -> COLTpoint),
  interp pa = A ->
  interp pb = B ->
  sp_ok sp interp -> sp_ok (SP.add (pa, pb) sp) interp.
Proof.
intros A B HDiff pa pb sp interp HA HB HSP.
apply sp_ok_add; [apply sp_ok_pair; rewrite HA, HB|]; assumption.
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

Definition interp (lvar : list (COLTpoint * positive)) (Default : COLTpoint)
                  : positive -> COLTpoint :=
  fun p => list_assoc_inv COLTpoint positive positive_dec lvar p Default.

Definition eq_tagged (lvar : list (COLTpoint * positive)) := lvar = lvar.

Lemma eq_eq_tagged : forall lvar, lvar = lvar -> eq_tagged lvar.
Proof.
trivial.
Qed.

Definition partition_ss e ss :=
  SS.partition (fun s => S.mem e s) ss.

Definition fst_ss (pair : SS.t * SS.t) :=
 match pair with
    |(a,b) => a
  end.

Definition snd_ss (pair : SS.t * SS.t) :=
 match pair with
    |(a,b) => b
  end.

Definition subst_in_set p1 p2 s := S.add p1 (S.remove p2 s).

Definition subst_in_ss_aux p1 p2 :=
  (fun s ss => SS.add (subst_in_set p1 p2 s) ss).

Definition subst_in_ss p1 p2 ss :=
  let pair := partition_ss p2 ss in
  let fss := fst_ss(pair) in
  let sss := snd_ss(pair) in
  let newfss := SS.fold (subst_in_ss_aux p1 p2) fss SS.empty in
  SS.union newfss sss.

Lemma proper_4 : forall p,
  Proper (S.Equal ==> eq) (fun s : SS.elt => S.mem p s).
Proof.
intros p x y Hxy.
apply SWP.Dec.F.mem_m; [reflexivity|exact Hxy].
Qed.

Lemma proper_5 : forall p,
  Proper (S.Equal ==> eq) (fun s : SS.elt => negb (S.mem p s)).
Proof.
intros p x y Hxy.
f_equal; apply SWP.Dec.F.mem_m; [reflexivity|exact Hxy].
Qed.

Lemma ss_ok_union : forall ss1 ss2 interp,
  ss_ok ss1 interp -> ss_ok ss2 interp -> ss_ok (SS.union ss1 ss2) interp.
Proof.
intros ss1 ss2 interp HSS1 HSS2 s Hs.
apply SSWEqP.MP.Dec.F.mem_2, SSWEqP.MP.Dec.F.union_iff in Hs.
destruct Hs as [Hs|Hs]; [apply HSS1|apply HSS2];
  apply SSWEqP.MP.Dec.F.mem_1, Hs.
Qed.

Lemma ss_ok_fst_partition : forall f ss interp,
  Proper (S.Equal ==> eq) f ->
  ss_ok ss interp -> ss_ok (fst_ss (SS.partition f ss)) interp.
Proof.
intros f ss interp Hf HSS s Hs; apply HSS.
apply SSWEqP.MP.Dec.F.mem_2 in Hs; apply SSWEqP.MP.Dec.F.mem_1.
apply SS.partition_spec1 in Hs; [|exact Hf].
apply SSWEqP.MP.Dec.F.filter_1 in Hs; [exact Hs|exact Hf].
Qed.

Lemma ss_ok_snd_partition : forall f ss interp,
  Proper (S.Equal ==> eq) f ->
  ss_ok ss interp -> ss_ok (snd_ss (SS.partition f ss)) interp.
Proof.
intros f ss interp Hf HSS s Hs; apply HSS.
apply SSWEqP.MP.Dec.F.mem_2 in Hs; apply SSWEqP.MP.Dec.F.mem_1.
apply SS.partition_spec2 in Hs; [|exact Hf].
apply SSWEqP.MP.Dec.F.filter_1 in Hs; [exact Hs|].
intros x y Hxy; rewrite (Hf x y Hxy); reflexivity.
Qed.

Lemma ss_ok_fold : forall f ss interp,
  (forall x a, SS.In x ss -> ss_ok a interp -> ss_ok (f x a) interp) ->
  ss_ok (SS.fold f ss SS.empty) interp.
Proof.
intros f ss interp Hf.
apply SSWEqP.MP.fold_rec_nodep; [apply ss_ok_empty|exact Hf].
Qed.

Lemma ss_ok_add : forall s ss interp,
  (forall p1 p2 p3, S.mem p1 s && S.mem p2 s && S.mem p3 s = true ->
     CTCol (interp p1) (interp p2) (interp p3)) ->
  ss_ok ss interp -> ss_ok (SS.add s ss) interp.
Proof.
intros s ss interp Hs HSS s' Hs' p1 p2 p3 Hmem.
apply SSWEqP.MP.Dec.F.mem_2, SSWEqP.MP.Dec.F.add_iff in Hs'.
destruct Hs' as [HEq|HIn].
- apply Hs; rewrite (SWP.Dec.F.mem_m (eq_refl p1) HEq),
                    (SWP.Dec.F.mem_m (eq_refl p2) HEq),
                    (SWP.Dec.F.mem_m (eq_refl p3) HEq).
  exact Hmem.
- apply (HSS s'); [apply SSWEqP.MP.Dec.F.mem_1, HIn|exact Hmem].
Qed.

Lemma subst_ss_ok :
  forall (A B : COLTpoint) (H : A = B) pa pb ss
         (interp :  positive -> COLTpoint),
  interp pa = A ->
  interp pb = B ->
  ss_ok ss interp -> ss_ok (subst_in_ss pa pb ss) interp.
Proof.
intros A B HAB pa pb ss interp HA HB HSS.
assert (HSSF : ss_ok (fst_ss (partition_ss pb ss)) interp)
  by (apply ss_ok_fst_partition; [apply proper_4|exact HSS]).
unfold subst_in_ss; apply ss_ok_union;
  [|apply ss_ok_snd_partition; [apply proper_4|exact HSS]].
apply ss_ok_fold; intros x a HIn Ha; unfold subst_in_ss_aux.
apply ss_ok_add; [|exact Ha].
assert (Hpb : S.mem pb x = true).
  {
  apply SS.partition_spec1 in HIn; [|apply proper_4].
  apply SSWEqP.MP.Dec.F.filter_2 in HIn; [exact HIn|apply proper_4].
  }
assert (Hrepr : forall p, S.mem p (subst_in_set pa pb x) = true ->
                  exists q, S.mem q x = true /\ interp q = interp p).
  {
  intros p Hp; unfold subst_in_set in Hp.
  destruct (Pos.eq_dec pa p) as [Hpa|Hpa].
  - exists pb; split; [exact Hpb|subst p; rewrite HA, HB; symmetry; exact HAB].
  - exists p; split; [|reflexivity].
    rewrite SWP.Dec.F.add_neq_b in Hp; [|exact Hpa].
    destruct (Pos.eq_dec pb p) as [Hpb'|Hpb'].
    + subst p; exfalso; apply SWP.Dec.F.mem_2 in Hp.
      apply (SWP.Dec.F.remove_1 (eq_refl pb) Hp).
    + rewrite SWP.Dec.F.remove_neq_b in Hp; [exact Hp|exact Hpb'].
  }
intros p1 p2 p3 Hmem; do 2 (rewrite andb_true_iff in Hmem).
destruct Hmem as [[Hmem1 Hmem2] Hmem3].
destruct (Hrepr p1 Hmem1) as [q1 [Hq1 Hi1]].
destruct (Hrepr p2 Hmem2) as [q2 [Hq2 Hi2]].
destruct (Hrepr p3 Hmem3) as [q3 [Hq3 Hi3]].
rewrite <- Hi1, <- Hi2, <- Hi3; apply (HSSF x).
- apply SSWEqP.MP.Dec.F.mem_1, HIn.
- rewrite Hq1, Hq2, Hq3; reflexivity.
Qed.

Definition partition_sp_1 p sp :=
  SP.partition (fun e => Pos.eqb (fstpp e) p || Pos.eqb (sndpp e) p) sp.

Definition partition_sp_2 p sp :=
  SP.partition (fun e => Pos.eqb (fstpp e) p) sp.

Definition fst_sp (pair : SP.t * SP.t) :=
 match pair with
    |(a,b) => a
  end.

Definition snd_sp (pair : SP.t * SP.t) :=
 match pair with
    |(a,b) => b
  end.

Definition new_pair_1 pair (pos : positive) := (pos, sndpp(pair)).

Definition new_pair_2 pair (pos : positive) := (fstpp(pair), pos).

Definition subst_in_sp_aux_1 :=
  (fun pos pair sp => SP.add (new_pair_1 pair pos) sp).

Definition subst_in_sp_aux_2 :=
  (fun pos pair sp => SP.add (new_pair_2 pair pos) sp).

Definition subst_in_sp p1 p2 sp :=
  let pair_1 := partition_sp_1 p2 sp in
  let sp_to_modify := fst_sp(pair_1) in
  let sp_to_keep := snd_sp(pair_1) in
  let pair_2 := partition_sp_2 p2 sp_to_modify in
  let sp_to_modify_f := fst_sp(pair_2) in
  let sp_to_modify_s := snd_sp(pair_2) in
  let newsp_to_modify_f :=
    SP.fold (subst_in_sp_aux_1 p1) sp_to_modify_f SP.empty in
  let newsp_to_modify_s :=
    SP.fold (subst_in_sp_aux_2 p1) sp_to_modify_s SP.empty in
  SP.union (SP.union newsp_to_modify_f newsp_to_modify_s) sp_to_keep.

Lemma proper_6 : forall p,
  Proper ((fun t1 t2 : SetOfPairsOfPositiveOrderedType.t =>
           Pos.eq (fstpp t1) (fstpp t2) /\ Pos.eq (sndpp t1) (sndpp t2)) ==> eq)
         (fun e : SP.elt => (fstpp e =? p)%positive || (sndpp e =? p)%positive).
Proof.
intros p x y [Hxyf Hxys].
rewrite Hxyf, Hxys; reflexivity.
Qed.

Lemma proper_7 : forall p,
  Proper ((fun t1 t2 : SetOfPairsOfPositiveOrderedType.t =>
           Pos.eq (fstpp t1) (fstpp t2) /\ Pos.eq (sndpp t1) (sndpp t2)) ==> eq)
         (fun x : SP.elt =>
            negb ((fstpp x =? p)%positive || (sndpp x =? p)%positive)).
Proof.
intros p x y [Hxyf Hxys].
rewrite Hxyf, Hxys; reflexivity.
Qed.

Lemma proper_8 : forall p,
  Proper ((fun t1 t2 : SetOfPairsOfPositiveOrderedType.t =>
           Pos.eq (fstpp t1) (fstpp t2) /\ Pos.eq (sndpp t1) (sndpp t2)) ==> eq)
         (fun e : SP.elt => (fstpp e =? p)%positive).
Proof.
intros p x y [Hxyf Hxys].
rewrite Hxyf; reflexivity.
Qed.

Lemma proper_9 : forall p,
  Proper ((fun t1 t2 : SetOfPairsOfPositiveOrderedType.t =>
           Pos.eq (fstpp t1) (fstpp t2) /\ Pos.eq (sndpp t1) (sndpp t2)) ==> eq)
         (fun x : SP.elt => negb (fstpp x =? p)%positive).
Proof.
intros p x y [Hxyf Hxys].
rewrite Hxyf; reflexivity.
Qed.

Lemma sp_ok_union : forall sp1 sp2 interp,
  sp_ok sp1 interp -> sp_ok sp2 interp -> sp_ok (SP.union sp1 sp2) interp.
Proof.
intros sp1 sp2 interp HSP1 HSP2 p Hp.
apply SPWEqP.MP.Dec.F.mem_2, SPWEqP.MP.Dec.F.union_iff in Hp.
destruct Hp as [Hp|Hp]; [apply HSP1|apply HSP2];
  apply SPWEqP.MP.Dec.F.mem_1, Hp.
Qed.

Lemma sp_ok_fst_partition : forall f sp interp,
  Proper (SP.E.eq ==> eq) f ->
  sp_ok sp interp -> sp_ok (fst_sp (SP.partition f sp)) interp.
Proof.
intros f sp interp Hf HSP p Hp; apply HSP.
apply SPWEqP.MP.Dec.F.mem_2 in Hp; apply SPWEqP.MP.Dec.F.mem_1.
apply SP.partition_spec1 in Hp; [|exact Hf].
apply SPWEqP.MP.Dec.F.filter_1 in Hp; [exact Hp|exact Hf].
Qed.

Lemma sp_ok_snd_partition : forall f sp interp,
  Proper (SP.E.eq ==> eq) f ->
  sp_ok sp interp -> sp_ok (snd_sp (SP.partition f sp)) interp.
Proof.
intros f sp interp Hf HSP p Hp; apply HSP.
apply SPWEqP.MP.Dec.F.mem_2 in Hp; apply SPWEqP.MP.Dec.F.mem_1.
apply SP.partition_spec2 in Hp; [|exact Hf].
apply SPWEqP.MP.Dec.F.filter_1 in Hp; [exact Hp|].
intros x y Hxy; rewrite (Hf x y Hxy); reflexivity.
Qed.

Lemma sp_ok_fold : forall f sp interp,
  (forall x a, SP.In x sp -> sp_ok a interp -> sp_ok (f x a) interp) ->
  sp_ok (SP.fold f sp SP.empty) interp.
Proof.
intros f sp interp Hf.
apply SPWEqP.MP.fold_rec_nodep; [apply sp_ok_empty|exact Hf].
Qed.

Lemma subst_sp_ok :
  forall (A B : COLTpoint) (H : A = B) pa pb sp
         (interp :  positive -> COLTpoint),
  interp pa = A ->
  interp pb = B ->
  sp_ok sp interp -> sp_ok (subst_in_sp pa pb sp) interp.
Proof.
intros A B HAB pa pb sp interp HA HB HSP.
assert (Hpapb : interp pa = interp pb) by (rewrite HA, HB; exact HAB).
assert (HSPM : sp_ok (fst_sp (partition_sp_1 pb sp)) interp)
  by (apply sp_ok_fst_partition; [apply proper_6|exact HSP]).
unfold subst_in_sp; apply sp_ok_union; [apply sp_ok_union|].
- apply sp_ok_fold; intros x a HIn Ha; unfold subst_in_sp_aux_1, new_pair_1.
  apply sp_ok_add; [apply sp_ok_pair|exact Ha].
  apply SP.partition_spec1 in HIn; [|apply proper_8].
  assert (HInM := HIn).
  apply SPWEqP.MP.Dec.F.filter_2 in HIn; [|apply proper_8].
  apply SPWEqP.MP.Dec.F.filter_1 in HInM; [|apply proper_8].
  apply Ndec.Peqb_complete in HIn.
  rewrite Hpapb, <- HIn; apply HSPM, SPWEqP.MP.Dec.F.mem_1, HInM.
- apply sp_ok_fold; intros x a HIn Ha; unfold subst_in_sp_aux_2, new_pair_2.
  apply sp_ok_add; [apply sp_ok_pair|exact Ha].
  apply SP.partition_spec2 in HIn; [|apply proper_8].
  assert (HInM := HIn).
  apply SPWEqP.MP.Dec.F.filter_2 in HIn; [|apply proper_9].
  apply SPWEqP.MP.Dec.F.filter_1 in HInM; [|apply proper_9].
  assert (Hpb : sndpp x = pb).
    {
    assert (HInM' := HInM).
    apply SP.partition_spec1 in HInM'; [|apply proper_6].
    apply SPWEqP.MP.Dec.F.filter_2 in HInM'; [|apply proper_6].
    apply orb_true_iff in HInM'; destruct HInM' as [HEqb|HEqb];
      apply Peqb_true_eq in HEqb; [|exact HEqb].
    apply negb_true_iff, Pos.eqb_neq in HIn; contradiction.
    }
  rewrite Hpapb, <- Hpb; apply HSPM, SPWEqP.MP.Dec.F.mem_1, HInM.
- apply sp_ok_snd_partition; [apply proper_6|exact HSP].
Qed.

End Col_refl.