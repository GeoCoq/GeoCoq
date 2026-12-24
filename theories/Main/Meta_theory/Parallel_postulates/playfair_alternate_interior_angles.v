Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section playfair_alternate_interior_angles.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma playfair__alternate_interior :
  playfair_s_postulate -> alternate_interior_angles_postulate.
Proof.
intros playfair A B C D HTS HPar.
assert (HNC : ~ collinear B A C) by (destruct HTS; auto).
destruct (ex_conga_ts B A C A C B) as [D' [HConga HTS']]; Col.
apply (conga_trans _ _ _ D' C A); [CongA|].
assert_diffs.
apply out2__conga; [|apply out_trivial; auto].
apply (col_one_side_out _ A).
- destruct (playfair A B C D C D' C) as [HCol1 HCol2]; Col.
  apply l12_21_b; CongA; Side.
- apply invert_one_side; exists B; split; Side.
Qed.

End playfair_alternate_interior_angles.
