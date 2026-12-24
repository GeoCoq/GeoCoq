From Stdlib Require Export List.
From Stdlib Require Import Arith.

Definition all_equiv (l: list Prop) :=
  forall x y, In x l -> In y l -> (x <-> y).

Lemma all_equiv_chara : forall l,
  all_equiv l <-> forall x y, In x l -> In y l -> x -> y.
Proof.
intro l; split; [intros He x y Hx Hy; rewrite (He x y); auto|].
intros Himp x y Hxl Hyl; split; apply Himp; assumption.
Qed.

Definition all_equiv'_aux (l: list Prop) : Prop.
Proof.
induction l; [exact True|].
induction l; [exact True|].
exact ((a -> a0) /\ IHl).
Defined.

Lemma last_cons_default : forall (l : list Prop) a b,
  last (b :: l) a = last l b.
Proof.
intro l; induction l as [|c l IHl]; intros a b; [reflexivity|].
change (last (c :: l) a = last (c :: l) b); rewrite !IHl; reflexivity.
Qed.

Lemma in_last : forall (l : list Prop) a, In (last l a) (a :: l).
Proof.
intro l; induction l as [|b l IHl]; intro a; [left; reflexivity|].
rewrite last_cons_default; right; apply IHl.
Qed.

(** Along the chain a -> b -> ... -> last, the head implies every element and
    every element implies the last one. *)

Lemma all_equiv'_aux__head : forall l a y,
  all_equiv'_aux (a :: l) -> In y (a :: l) -> a -> y.
Proof.
intro l; induction l as [|b l IHl]; intros a y Haux [HE|Hy] Ha;
[subst; assumption|destruct Hy|subst; assumption|].
destruct Haux as [Hab Haux]; apply (IHl b); [assumption..|apply Hab, Ha].
Qed.

Lemma all_equiv'_aux__last : forall l a x,
  all_equiv'_aux (a :: l) -> In x (a :: l) -> x -> last l a.
Proof.
intro l; induction l as [|b l IHl]; intros a x Haux Hx HX.
- destruct Hx as [HE|[]]; subst; assumption.
- rewrite last_cons_default.
  destruct Haux as [Hab Haux]; destruct Hx as [HE|Hx].
  + subst x; apply (IHl b b); [assumption|left; reflexivity|apply Hab, HX].
  + apply (IHl b x); assumption.
Qed.

Lemma all_equiv_impl__all_equiv'_aux : forall l,
  (forall x y, In x l -> In y l -> x -> y) -> all_equiv'_aux l.
Proof.
intro l; induction l as [|a l IHl]; intro Himp; [exact I|].
destruct l as [|b l]; [exact I|].
split; [apply Himp; [left|right; left]; reflexivity|].
apply IHl; intros x y Hx Hy; apply Himp; right; assumption.
Qed.

Definition all_equiv' (l: list Prop) : Prop.
Proof.
induction l; [exact True|].
exact ((last l a -> a) /\ all_equiv'_aux (a::l)).
Defined.

Lemma all_equiv__equiv : forall l, all_equiv l <-> all_equiv' l.
Proof.
intro l; split.
- intro He; destruct l as [|a l]; [exact I|split].
  + destruct (He (last l a) a) as [HImp _];
    [apply in_last|left; reflexivity|].
    exact HImp.
  + apply all_equiv_impl__all_equiv'_aux.
    intros x y Hx Hy; apply He; assumption.
- destruct l as [|a l]; [intros _ x y []|].
  intros [Hend Haux] x y Hx Hy; split; intro H.
  + apply (all_equiv'_aux__head l a); [assumption..|].
    apply Hend, (all_equiv'_aux__last l a x); assumption.
  + apply (all_equiv'_aux__head l a); [assumption..|].
    apply Hend, (all_equiv'_aux__last l a y); assumption.
Qed.

Definition stronger (l1 l2 : list Prop) :=
  forall x y, In x l1 -> In y l2 -> (x -> y).

Definition all_equiv_under (l1 l2 : list Prop) :=
  forall x y z, In x l1 -> In y l2 -> In z l2 -> (x -> (y <-> z)).

Lemma all_equiv_under_chara : forall l1 l2,
  all_equiv_under l1 l2 <-> forall x, In x l1 -> x -> all_equiv l2.
Proof.
unfold all_equiv_under, all_equiv.
intros l1 l2; split; intros; eauto.
Qed.

Lemma all_equiv2_impl__stronger : forall l1 l2 x y,
  all_equiv l1 -> all_equiv l2 -> In x l1 -> In y l2 -> (x -> y) ->
  stronger l1 l2.
Proof.
intros l1 l2 x y Heq1 Heq2 HxIn HyIn Hxy x1 y1 Hx1In Hy1In.
rewrite (Heq1 x1 x); [rewrite (Heq2 y1 y)|..]; assumption.
Qed.

Lemma stronger2__stronger_right : forall l1 l2 l2',
  stronger l1 l2 -> stronger l1 l2' -> stronger l1 (l2++l2').
Proof.
intros l1 l2 l2' Hs Hs' x y Hx Hy.
apply in_app_or in Hy; [destruct Hy as [Hy|Hy]|..];
[apply Hs|apply Hs']; assumption.
Qed.

Lemma stronger2__stronger_left : forall l1 l1' l2,
  stronger l1 l2 -> stronger l1' l2 -> stronger (l1++l1') l2.
Proof.
intros l1 l1' l2 Hs Hs' x y Hx Hy.
apply in_app_or in Hx; [destruct Hx as [Hx|Hx]|..];
[apply Hs|apply Hs']; assumption.
Qed.

Lemma stronger_transitivity : forall l1 l2 l3,
  stronger l1 l2 -> stronger l2 l3 -> l2 <> nil -> stronger l1 l3.
Proof.
intros l1 l2 l3 Hs1 Hs2 Hl2 x z Hx Hz HX.
destruct l2 as [|P l2]; [exfalso; apply Hl2; reflexivity|].
apply (Hs2 P); [left; reflexivity|assumption|].
apply (Hs1 x); [assumption|left; reflexivity|assumption].
Qed.

Lemma all_equiv2_stronger2__all_equiv : forall l1 l2,
  all_equiv l1 -> all_equiv l2 ->
  stronger l1 l2 -> stronger l2 l1 ->
  all_equiv (l1++l2).
Proof.
intros l1 l2 He1 He2 Hs1 Hs2 x y Hx Hy.
apply in_app_or in Hx; [destruct Hx as [Hx|Hx]|..]; apply in_app_or in Hy;
destruct Hy as [Hy|Hy];
[apply He1|split; [apply Hs1|apply Hs2]|split; [apply Hs2|apply Hs1]
|apply He2]; assumption.
Qed.

Lemma all_equiv3_stronger3__all_equiv : forall l1 l2 l3,
  l1 <> nil -> l2 <> nil -> l3 <> nil ->
  all_equiv l1 -> all_equiv l2 -> all_equiv l3 ->
  stronger l1 l2 -> stronger l2 l3 -> stronger l3 l1 ->
  all_equiv (l1++l2++l3).
Proof.
intros l1 l2 l3 H1 H2 H3 He1 He2 He3 Hs1 Hs2 Hs3.
apply all_equiv2_stronger2__all_equiv; [assumption| | |].
- apply all_equiv2_stronger2__all_equiv;
  [..|apply stronger_transitivity with l1]; assumption.
- apply stronger2__stronger_right;
  [|apply stronger_transitivity with l2]; assumption.
- apply stronger2__stronger_left;
  [apply stronger_transitivity with l3|]; assumption.
Qed.

Lemma all_equiv2_impl2__all_equiv : forall l1 l2 x y x' y',
  all_equiv l1 -> all_equiv l2 ->
  In x l1 -> In y l2 -> (x -> y) ->
  In x' l2 -> In y' l1 -> (x' -> y') ->
  all_equiv (l1++l2).
Proof.
intros l1 l2 x y x' y' He1 He2 Hx Hy Hxy Hx' Hy' Hxy'.
apply all_equiv2_stronger2__all_equiv; [assumption|assumption| |].
- apply all_equiv2_impl__stronger with x y; assumption.
- apply all_equiv2_impl__stronger with x' y'; assumption.
Qed.

Lemma all_equiv3_impl3__all_equiv : forall l1 l2 l3 x y x' y' x'' y'',
  all_equiv l1 -> all_equiv l2 -> all_equiv l3 ->
  In x l1 -> In y l2 -> (x -> y) ->
  In x' l2 -> In y' l3 -> (x' -> y') ->
  In x'' l3 -> In y'' l1 -> (x'' -> y'') ->
  all_equiv (l1++l2++l3).
Proof.
intros l1 l2 l3 x y x' y' x'' y'' He1 He2 He3 Hx Hy Hxy Hx' Hy' Hxy'
       Hx'' Hy'' Hxy''.
apply all_equiv3_stronger3__all_equiv;
[intro; subst; destruct Hx|intro; subst; destruct Hx'
|intro; subst; destruct Hx''|assumption..| | |].
- apply all_equiv2_impl__stronger with x y; assumption.
- apply all_equiv2_impl__stronger with x' y'; assumption.
- apply all_equiv2_impl__stronger with x'' y''; assumption.
Qed.

Lemma all_equiv_hub : forall (l : list Prop) (h : Prop),
  (forall x, In x l -> x -> h) -> (h -> forall y, In y l -> y) ->
  all_equiv l.
Proof.
intros l h Hto Hfrom; apply all_equiv_chara; intros x y Hx Hy HX.
apply Hfrom; [apply (Hto x)|]; assumption.
Qed.

Lemma all_equiv_trivial : forall x, all_equiv (x::nil).
Proof.
intros x y z [Hy|[]] [Hz|[]]; subst; reflexivity.
Qed.

Lemma incl_preserves_all_equiv : forall l1 l2,
  incl l1 l2 -> all_equiv l2 -> all_equiv l1.
Proof.
intros l1 l2 Hincl He x y Hx Hy; apply He; apply Hincl; assumption.
Qed.

Lemma incl_preserves_stronger : forall l1 l2 l1' l2',
  incl l1 l1' -> incl l2 l2' -> stronger l1' l2' -> stronger l1 l2.
Proof.
intros l1 l2 l1' l2' Hi1 Hi2 Hs x y Hxl1 Hyl2.
apply Hs; auto.
Qed.

Ltac inlist := simpl; repeat (try (left; reflexivity); right).