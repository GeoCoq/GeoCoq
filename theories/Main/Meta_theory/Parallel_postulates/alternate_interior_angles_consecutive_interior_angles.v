Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.
Require Import GeoCoq.Main.Tarski_dev.Ch13_1_projections.

Section alternate_interior_angles_consecutive_interior_angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma alternate_interior__consecutive_interior :
  alternate_interior_angles_postulate -> consecutive_interior_angles_postulate.
Proof.
intros aia A B C D HOS HPar.
split; [assert_diffs; auto|].
destruct (segment_construction A B B A) as [A' [HBet HCong]].
exists A'; split; trivial.
apply conga_comm, conga_sym, aia;
[|assert_diffs; apply par_col_par_2 with A; Col; Par].
apply l9_2, l9_8_2 with A; trivial.
apply one_side_not_col123 in HOS.
repeat split; [Col|intro H1; apply HOS; ColR|exists B; split; Col].
Qed.

End alternate_interior_angles_consecutive_interior_angles.
