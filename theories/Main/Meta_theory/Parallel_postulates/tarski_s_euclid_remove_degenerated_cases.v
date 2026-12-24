Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.out_lines.

Section tarski_s_euclid_remove_degenerated_cases.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma tarski_s_euclid_remove_degenerated_cases :
  (forall A B C D T,
   A <> B -> A <> C -> A <> D -> A <> T -> B <> C -> B <> D -> B <> T ->
   C <> D -> C <> T -> D <> T ->
   ~ collinear A B C -> betweenNonStrict A D T -> betweenNonStrict B D C ->
   ~ collinear B C T ->
   exists x y : Tpoint, betweenNonStrict A B x /\ betweenNonStrict A C y /\
                        betweenNonStrict x T y) ->
  forall A B C D T,
  betweenNonStrict A D T -> betweenNonStrict B D C -> A <> D ->
  exists x y : Tpoint, betweenNonStrict A B x /\ betweenNonStrict A C y /\
                       betweenNonStrict x T y.
Proof.
intros HGC A B C D T HADT HBDC HAD.
destruct (eq_dec_points A B) as [|HAB]; [subst; exists T, C; Between|].
destruct (eq_dec_points A C) as [|HAC]; [subst; exists B, T; Between|].
destruct (eq_dec_points A T) as [|HAT];
[exfalso; apply HAD; treat_equalities; reflexivity|].
destruct (eq_dec_points B C) as [|HBC];
[treat_equalities; exists T, T; Between|].
destruct (eq_dec_points B D) as [|HBD]; [subst; exists T, C; Between|].
destruct (eq_dec_points B T) as [|HBT]; [subst; exists T, C; Between|].
destruct (eq_dec_points C D) as [|HCD]; [subst; exists B, T; Between|].
destruct (eq_dec_points C T) as [|HCT]; [subst; exists B, T; Between|].
destruct (eq_dec_points D T) as [|HDT]; [subst; exists B, C; Between|].
destruct (col_dec A B C) as [HABC|HABC].
- destruct HABC as [HABC|[HABC|HABC]].
  + assert (HABD : betweenNonStrict A B D) by eBetween.
    assert (HABT : betweenNonStrict A B T) by eBetween.
    exists T, C; Between.
  + assert (HACD : betweenNonStrict A C D) by eBetween.
    assert (HACT : betweenNonStrict A C T) by eBetween.
    exists B, T; Between.
  + assert (HBet : betweenNonStrict B A D \/ betweenNonStrict B D A)
      by (apply l5_3 with C; Between).
    destruct HBet as [HBet|HBet].
    * assert (HBet' : betweenNonStrict A C T \/ betweenNonStrict A T C)
        by (apply l5_2 with B; eBetween).
      destruct HBet' as [HBet'|HBet'];
      [exists B, T; Between|exists B, C; repeat split; Between; eBetween].
    * assert (HBet' : betweenNonStrict A B T \/ betweenNonStrict A T B)
        by (apply l5_1 with D; Between).
      destruct HBet' as [HBet'|HBet'];
      [exists T, C; Between|exists B, C; repeat split; Between; eBetween].
- assert (HNC : ~ collinear B C T)
    by (intro; apply HABC, col_permutation_2, (colx D T); Col).
  apply HGC with D; assumption.
Qed.

End tarski_s_euclid_remove_degenerated_cases.
