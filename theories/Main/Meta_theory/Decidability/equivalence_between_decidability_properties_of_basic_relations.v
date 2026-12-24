Require Export GeoCoq.Main.Annexes.bet_le.
Require Import GeoCoq.Main.Utils.all_equiv.

Section Equivalence_between_decidability_properties_of_basic_relations.

Context {Tn   : Tarski_neutral}
        {TL2D : Tarski_lower_2D Tn}.

Lemma cong_dec_eq_dec :
  (forall A B C D, congruent A B C D \/ ~ congruent A B C D) ->
  (forall A B:Tpoint, A=B \/ A<>B).
Proof.
intros H A B.
destruct (H A B A A) as [|HC]; [left; apply cong_identity with A; easy|].
right; intro; subst; apply HC, cong_pseudo_reflexivity.
Qed.

Lemma eq_dec_cong_dec :
  (forall A B:Tpoint, A=B \/ A<>B) ->
  (forall A B C D, congruent A B C D \/ ~ congruent A B C D).
Proof.
intro eq_dec.
apply (@cong_dec Tn
         (Build_Tarski_neutral_dec
            Tn eq_dec) TL2D).
Qed.

Lemma bet_dec_eq_dec :
  (forall A B C, betweenNonStrict A B C \/ ~ betweenNonStrict A B C) ->
  (forall A B:Tpoint, A=B \/ A<>B).
Proof.
intros H A B.
destruct (H A B A) as [|HB]; [left; apply between_identity; easy|].
right; intro; subst; apply HB, between_trivial.
Qed.

Lemma eq_dec_bet_dec :
  (forall A B:Tpoint, A=B \/ A<>B) ->
  (forall A B C, betweenNonStrict A B C \/ ~ betweenNonStrict A B C).
Proof.
intro eq_dec.
apply (@bet_dec Tn
         (Build_Tarski_neutral_dec
            Tn eq_dec) TL2D).
Qed.

Definition decidability_of_equality_of_points := forall A B:Tpoint, A=B \/ A<>B.

Definition decidability_of_congruence_of_points := forall A B C D:Tpoint,
  congruent A B C D \/ ~ congruent A B C D.

Definition decidability_of_betweenness_of_points := forall A B C:Tpoint,
  betweenNonStrict A B C \/ ~ betweenNonStrict A B C.

Theorem equivalence_between_decidability_properties_of_basic_relations :
  all_equiv  (decidability_of_equality_of_points::
              decidability_of_congruence_of_points::
              decidability_of_betweenness_of_points::nil).
Proof.
apply all_equiv__equiv; simpl.
assert (P:=cong_dec_eq_dec).
assert (Q:=eq_dec_cong_dec).
assert (R:=bet_dec_eq_dec).
assert (S:=eq_dec_bet_dec).
repeat split; tauto.
Qed.

End Equivalence_between_decidability_properties_of_basic_relations.