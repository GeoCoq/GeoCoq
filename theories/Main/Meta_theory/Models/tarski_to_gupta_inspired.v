Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Axioms.gupta_inspired_variant_axioms.
Require Import GeoCoq.Main.Annexes.bet_le.

Section Tarski_neutral_to_Gupta_neutral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma cong_inner_transitivity' : forall A B C D E F,
  congruent A B E F -> congruent C D E F -> congruent A B C D.
Proof.
intros A B C D E F H1 H2.
apply (cong_inner_transitivity E F); apply cong_symmetry; assumption.
Qed.

Lemma inner_pasch' : forall A B C P Q,
  betweenNonStrict A P C -> betweenNonStrict B Q C ->
  A <> P -> P <> C -> B <> Q -> Q <> C ->
  ~ (betweenNonStrict A B C \/ betweenNonStrict B C A \/
     betweenNonStrict C A B) ->
  exists x : Tpoint, betweenNonStrict P x B /\ betweenNonStrict Q x A.
Proof. intros A B C P Q; intros; apply inner_pasch with C; assumption. Qed.

Instance T_to_GI : Gupta_neutral_dec.
Proof.
exact (Build_Gupta_neutral_dec
  Tpoint betweenNonStrict congruent eq_dec_points cong_pseudo_reflexivity
  cong_inner_transitivity' cong_identity segment_construction five_segment
  between_symmetry between_inner_transitivity inner_pasch' PA PB PC lower_dim).
Defined.

End Tarski_neutral_to_Gupta_neutral.

Section Tarski_2D_to_Gupta_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Instance T2D_to_TG2D : Gupta_2D T_to_GI.
Proof. split; intros A B C P Q HPQ HAB HAC HBC; apply upper_dim, HPQ. Defined.

End Tarski_2D_to_Gupta_2D.

Section Tarski_euclidean_to_Gupta_euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Instance T_euclidean_to_TG_euclidean :
  Gupta_euclidean T_to_GI.
Proof.
split; intros A B C D T H1 H2 HBD HDC HNCol.
assert (A <> D)
  by (intro; subst; apply HNCol; right; right; apply between_symmetry, H2).
apply euclid with D; assumption.
Defined.

End Tarski_euclidean_to_Gupta_euclidean.