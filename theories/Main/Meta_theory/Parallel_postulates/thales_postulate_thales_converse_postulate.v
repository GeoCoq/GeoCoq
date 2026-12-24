Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.angles.

Section thales_postulate_thales_converse_postulate.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** This comes from the proof of Martin's Theorem 23.7 (N -> O) *)

Lemma thales_postulate__thales_converse_postulate :
  thales_postulate -> thales_converse_postulate.
Proof.
intros thales A B C M HM HPer.
destruct (col_dec A B C) as [HCol|HNCol].
- destruct (l8_9 A C B); Col; subst; Cong.
- assert_diffs.
  assert (HMC : M <> C) by (intro; subst; apply HNCol; Col).
  destruct (segment_construction_3 M C M A) as [C' [HC' HCong]]; auto.
  apply cong_symmetry in HCong.
  destruct (eq_dec_points C C') as [|HCC']; [subst; assumption|exfalso].
  assert (HNC1 : ~ collinear A B C') by (intro; apply HNCol; ColR).
  assert (HNC2 : ~ collinear A C C') by (intro; apply HNCol; ColR).
  assert (HNC3 : ~ collinear B C C') by (intro; apply HNCol; ColR).
  assert_diffs.
  assert (HConga : congruentAngles A C B A C' B)
    by (apply l11_16; auto; apply (thales _ _ _ M); assumption).
  assert (HOS : sameSide A B C C') by (apply (out_one_side_1 _ _ _ _ M); Col).
  destruct HC' as [_ [_ [HMCC'|HMC'C]]].
  + assert (Hlta : lessThanAngles A C' B A C B); [|destruct Hlta; CongA].
    apply os3__lta; Side; apply (one_side_transitivity _ _ _ M);
    [apply invert_one_side| |apply invert_one_side|];
    apply out_one_side; Col; apply l6_6, bet_out; Between.
  + assert (Hlta : lessThanAngles A C B A C' B); [|destruct Hlta; CongA].
    apply os3__lta; Side; apply (one_side_transitivity _ _ _ M);
    [apply invert_one_side| |apply invert_one_side|];
    apply out_one_side; Col; apply l6_6, bet_out; Between.
Qed.

End thales_postulate_thales_converse_postulate.
