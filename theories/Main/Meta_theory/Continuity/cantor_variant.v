Require Import GeoCoq.Main.Annexes.bet_le.
Require Import GeoCoq.Axioms.continuity_axioms.

From Stdlib Require Import Logic.ChoiceFacts.

Section CantorVariant.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition Nested_bis (A B:nat -> Tpoint -> Prop) :=
  (forall n, exists An Bn, A n An /\ B n Bn) /\
  (forall n An An', A n An -> A n An' -> An = An') /\
  (forall n Bn Bn', B n Bn -> B n Bn' -> Bn = Bn') /\
  forall n An Am Bm Bn,
    A n An -> A (S n) Am -> B (S n) Bm -> B n Bn ->
    betweenNonStrict An Am Bm /\ betweenNonStrict Am Bm Bn /\ Am <> Bm.

Definition cantor_variant := forall A B, Nested_bis A B ->
  exists X, forall n An Bn, A n An -> B n Bn -> betweenNonStrict An X Bn.

Lemma nested_bis__nested : forall A B, Nested_bis A B -> Nested A B.
Proof.
intros A B [HEx [_ [_ HBet]]]; split; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma cantor__cantor_variant : FunctionalChoice_on nat Tpoint ->
  cantor_s_axiom <-> cantor_variant.
Proof.
intro HChoice; split.
- intros HCantor A B HAB; apply HCantor, nested_bis__nested, HAB.
- intros HCantor A B [HEx HBet].
  destruct (HChoice A) as [fA HfA];
  [intro n; destruct (HEx n) as [An [_ [HAn _]]]; exists An; exact HAn|].
  destruct (HChoice B) as [fB HfB];
  [intro n; destruct (HEx n) as [_ [Bn [_ HBn]]]; exists Bn; exact HBn|].
  assert (HN : Nested_bis (fun n => fun An => An = fA n)
                          (fun n => fun Bn => Bn = fB n)).
    {
    split; [|split; [|split]]; intro n.
    - exists (fA n), (fB n); split; reflexivity.
    - intros An An' HAn HAn'; subst; reflexivity.
    - intros Bn Bn' HBn HBn'; subst; reflexivity.
    - intros An Am Bm Bn HAn HAm HBm HBn; subst; apply (HBet n); auto.
    }
  destruct (HCantor _ _ HN) as [X HX].
  exists X; intros n An Bn HAn HBn.
  destruct (HBet n An (fA (S n)) (fB (S n)) Bn) as [HBet1 [HBet2 HNeq]];
  auto.
  assert (HBet3 : betweenNonStrict (fA (S n)) X (fB (S n)))
    by (apply (HX (S n)); reflexivity).
  clear dependent A; clear dependent B.
  apply bet3__bet with (fA (S n)) (fB (S n)); eBetween.
Qed.

End CantorVariant.