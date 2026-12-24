Require Import GeoCoq.Axioms.parallel_postulates.
Require Import GeoCoq.Main.Annexes.perp_bisect.
Require Import GeoCoq.Main.Annexes.parallel.

Section par_perp_perp_TCP.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Lemma inter_dec_plus_par_perp_perp_imply_triangle_circumscription :
  decidability_of_intersection ->
  perpendicular_transversal_postulate ->
  triangle_circumscription_principle.
Proof.
intros HID HPTP A B C HNC.
destruct (perp_bisect_cop2_existence A B C) as [C1 [C2 [HAB HCop1]]];
try (assert_diffs; assumption).
destruct (perp_bisect_cop2_existence A C B) as [B1 [B2 [HAC HCop2]]];
try (assert_diffs; assumption).
destruct (HID B1 B2 C1 C2) as [[CC [HCol1 HCol2]]|HNI].
- exists CC; split; [|split].
  + destruct (eq_dec_points CC C1) as [|HCC1];
    [subst; apply perp_bisect_cong_1 with C2; assumption|].
    apply perp_bisect_cong_1 with C1, perp_bisect_sym_1.
    apply perp_bisect_equiv_def in HAB.
    destruct HAB as [I [HPerp HMid]].
    apply perp_bisect_equiv_def.
    exists I; split; try assumption.
    apply l8_12, perp_in_col_perp_in with C2; Col; Perp.
  + destruct (eq_dec_points CC B1) as [|HCB1];
    [subst; apply perp_bisect_cong_1 with B2; assumption|].
    apply perp_bisect_cong_1 with B1, perp_bisect_sym_1.
    apply perp_bisect_equiv_def in HAC.
    destruct HAC as [I [HPerp HMid]].
    apply perp_bisect_equiv_def.
    exists I; split; try assumption.
    apply l8_12, perp_in_col_perp_in with B2; Col; Perp.
  + destruct HCop1 as [HCop1 HCop3].
    destruct HAB as [[_ HE] HAB].
    destruct HE as [HE|HE]; [assert_diffs|exfalso; auto].
    apply col_cop2__cop with C1 C2; Col; Cop.
- exfalso; apply HNC.
  assert (HPar : parallel B1 B2 C1 C2)
    by ((unfold parallel; left); split; [spliter; CopR|Col]).
  clear HNI.
  apply perp_bisect_perp in HAB; apply perp_bisect_perp in HAC.
  assert (HPerp := HPTP B1 B2 C1 C2 A C HPar HAC).
  apply par_id.
  spliter.
  apply l12_9 with C1 C2; Perp; Cop; [CopR..|].
  apply perp_sym, HPerp; CopR.
Qed.

End par_perp_perp_TCP.
