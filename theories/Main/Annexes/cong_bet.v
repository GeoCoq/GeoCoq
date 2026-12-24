Require Export GeoCoq.Main.Tarski_dev.Ch04_cong_bet.

(** Results about congruence and betweenness that are not in chapter 4 of
    SST. *)

Section T3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma l4_3_1 : forall A B C A' B' C',
  betweenNonStrict A B C -> betweenNonStrict A' B' C' ->
  congruent A B A' B' -> congruent A C A' C' ->
  congruent B C B' C'.
Proof.
intros A B C A' B' C' HB1 HB2 HC1 HC2.
apply cong_commutativity; eapply l4_3; eBetween; Cong.
Qed.

Lemma cong3_bet_eq : forall A B C X,
  betweenNonStrict A B C -> congruentTriangles A B C A X C -> X = B.
Proof.
intros A B C X HB [HC1 [HC2 HC3]].
cut (congruent B B B X); [intro; treat_equalities; Between|].
apply (l4_2 A B C B A B C X); repeat split; Cong.
Qed.

End T3.