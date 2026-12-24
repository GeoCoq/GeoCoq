Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.suma.
Require Import GeoCoq.Main.Annexes.parallel.

Section consecutive_interior_angles_alternate_interior_angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma consecutive_interior__alternate_interior :
  consecutive_interior_angles_postulate -> alternate_interior_angles_postulate.
Proof.
intros cia A B C D HTS HPar.
destruct (segment_construction D C C D) as [D' [HBet HCong]].
apply suppa2__conga123 with A C D'.
- apply cia; [|assert_diffs; apply par_left_comm, par_col_par with D; Col].
  exists D; split; trivial.
  destruct HTS as [_ [HNCol _]].
  repeat split; [intro H1; apply HNCol; ColR|Col|].
  exists C; split; [Col|Between].
- assert_diffs; split; auto.
  exists D'; split; CongA.
Qed.

End consecutive_interior_angles_alternate_interior_angles.
