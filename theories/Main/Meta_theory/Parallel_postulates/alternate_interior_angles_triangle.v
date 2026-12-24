Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.
Require Import GeoCoq.Main.Annexes.parallel.

Section alternate_interior_angles_postulate_triangle.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma alternate_interior__triangle :
  alternate_interior_angles_postulate -> triangle_postulate.
Proof.
intros AIA A B C D E F HTrisuma.
destruct (col_dec A B C) as [HCol|HNCol];
[apply (col_trisuma__bet A B C); auto|].
destruct (ex_conga_ts B C A C B A) as [B1 [HConga HTS]]; Col.
assert (HPar : parallel A C B B1)
  by (apply par_left_comm, par_symmetry, l12_21_b; Side; CongA).
apply (par_not_col_strict _ _ _ _ B) in HPar; Col.
assert (HNCol1 : ~ collinear C B B1) by (apply (par_not_col A C); Col).
assert (HNCol2 : ~ collinear A B B1) by (apply (par_not_col A C); Col).
destruct (symmetric_point_construction B1 B) as [B2 [HBet HCong]].
assert_diffs.
assert (HTS1 : oppositeSides B A B1 B2)
  by (repeat split; Col; [intro; apply HNCol2; ColR|exists B; Col]).
assert (HTS2 : oppositeSides B A C B2)
  by (apply (l9_8_2 _ _ B1); auto; apply os_ts1324__os; Side).
apply (bet_conga__bet B1 B B2); auto.
destruct HTrisuma as [D1 [E1 [F1 [HSuma1 HSuma2]]]].
apply (suma2__conga D1 E1 F1 C A B); auto.
assert (HConga' : congruentAngles A B B2 C A B)
  by (apply conga_left_comm, AIA; Side;
      apply par_symmetry, (par_col_par _ _ _ B1); Col; Par).
apply (conga3_suma__suma B1 B A A B B2 B1 B B2); try (apply conga_refl); auto;
[exists B2; repeat (split; CongA); Cop; apply l9_9; auto|].
apply (suma2__conga A B C B C A); auto.
apply (conga3_suma__suma A B C C B B1 A B B1); CongA.
exists B1; repeat (split; CongA); Cop; apply l9_9; Side.
Qed.

End alternate_interior_angles_postulate_triangle.
