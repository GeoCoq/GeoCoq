Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Axioms.Definitions.

From Stdlib Require Import Logic.ChoiceFacts.

Section first_order.

Context {Tn   : Tarski_neutral}.

(** Dedekind's axiom of continuity implies the Tarski's axiom schema of
    continuity *)

Lemma dedekind__fod : dedekind_s_axiom -> first_order_dedekind.
Proof.
intros dedekind Alpha Beta HAlpha HBeta HA.
apply dedekind, HA.
Qed.

(** This is a type whose members describe first-order formulas *)

Inductive tFOF :=
  eq_fof1 : Tpoint -> Tpoint -> tFOF
| bet_fof1 : Tpoint -> Tpoint -> Tpoint -> tFOF
| cong_fof1 : Tpoint -> Tpoint -> Tpoint -> Tpoint -> tFOF
| not_fof1 : tFOF -> tFOF
| and_fof1 : tFOF -> tFOF -> tFOF
| or_fof1 : tFOF -> tFOF -> tFOF
| implies_fof1 : tFOF -> tFOF -> tFOF
| forall_fof1 : (Tpoint -> tFOF) -> tFOF
| exists_fof1 : (Tpoint -> tFOF) -> tFOF.

(** This function interperts tFOF elements as Prop *)

Fixpoint fof1_prop (F:tFOF) := match F with
  eq_fof1 A B => A = B
| bet_fof1 A B C => betweenNonStrict A B C
| cong_fof1 A B C D => congruent A B C D
| not_fof1 F1 => ~ fof1_prop F1
| and_fof1 F1 F2 => fof1_prop F1 /\ fof1_prop F2
| or_fof1 F1 F2 => fof1_prop F1 \/ fof1_prop F2
| implies_fof1 F1 F2 => fof1_prop F1 -> fof1_prop F2
| forall_fof1 P => forall A, fof1_prop (P A)
| exists_fof1 P => exists A, fof1_prop (P A) end.

(** Every first-order formula is equivalent to a Prop built with fof1_prop *)

(* Unused in GeoCoq. *)
Lemma fof__fof1 : FunctionalChoice_on Tpoint tFOF ->
  forall F, FOF F -> exists F1, F <-> fof1_prop F1.
Proof.
intros choice F HFOF.
induction HFOF as [A B|A B C|A B C D|P HP [F1 HF1]|P Q HP [F1 HF1] HQ [F2 HF2]
                  |P Q HP [F1 HF1] HQ [F2 HF2]|P Q HP [F1 HF1] HQ [F2 HF2]
                  |P HP HF|P HP HF].
- exists (eq_fof1 A B); tauto.
- exists (bet_fof1 A B C); tauto.
- exists (cong_fof1 A B C D); tauto.
- exists (not_fof1 F1); simpl; tauto.
- exists (and_fof1 F1 F2); simpl; tauto.
- exists (or_fof1 F1 F2); simpl; tauto.
- exists (implies_fof1 F1 F2); simpl; tauto.
- destruct (choice (fun A F1 => P A <-> fof1_prop F1) HF) as [f Hf].
  exists (forall_fof1 f); simpl.
  split; intros HA A; apply Hf, HA.
- destruct (choice (fun A F1 => P A <-> fof1_prop F1) HF) as [f Hf].
  exists (exists_fof1 f); simpl.
  split; intros [A HA]; exists A; apply Hf, HA.
Qed.

(** Every Prop built with fof1_prop is a first-order formula *)

(* Unused in GeoCoq. *)
Lemma fof1__fof : forall F1, FOF (fof1_prop F1).
Proof.
induction F1; constructor; assumption.
Qed.

End first_order.