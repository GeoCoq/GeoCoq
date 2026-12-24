Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.parallel.

Section proclus_SPP.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma proclus_s_postulate_implies_strong_parallel_postulate :
  proclus_postulate -> strong_parallel_postulate.
Proof.
intros HP P Q R S T U HPTQ HRTS HNC1 HCop HCong1 HCong2.
unfold between in *; spliter.
destruct (col_dec P Q R) as [HCol|HNC2]; [exists P; split; ColR|].
destruct (HP P R Q S P U) as [I [HCol1 HCol2]]; [..|exists I; split]; Col.
apply l12_17 with T; [assert_diffs|split..]; Cong.
assert (HCop' : Coplanar P Q R S) by (exists T; left; split; Col).
CopR.
Qed.

End proclus_SPP.
