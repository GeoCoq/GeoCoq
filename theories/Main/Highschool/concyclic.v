Require Export GeoCoq.Main.Highschool.circumcenter.
Require Import GeoCoq.Main.Annexes.circles.

Section concyclic.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(** The circumcenter of a triangle is the center of its circumscribed circle. *)

Lemma circumcenter__inscribedTriangle : forall G A B C,
  circumcenter G A B C -> inscribedTriangle A B C G A.
Proof.
intros G A B C HG.
destruct (circumcenter_cong G A B C HG) as [HCong1 [HCong2 HCong3]].
destruct HG as [_ [_ HCop]].
unfold inscribedTriangle, onCircle; repeat split; [Cong|CongR|CongR|Cop].
Qed.

(* Unused in GeoCoq. *)
Lemma inscribedTriangle__circumcenter : forall A B C O P,
  inscribedTriangle A B C O P -> circumcenter O A B C.
Proof.
intros A B C O P [HA [HB [HC HCop]]].
unfold onCircle in *; repeat split; [CongR|CongR|Cop].
Qed.

(* Unused in GeoCoq. *)
Lemma concyclic_trans : forall A B C D E,
  ~ collinear A B C -> concyclic A B C D -> concyclic A B C E ->
  concyclic A B D E.
Proof.
intros A B C D E HNCol HD HE.
destruct (concyclic_aux A B C D HD) as [O [P [HIns HD']]].
destruct (concyclic_aux A B C E HE) as [O' [P' [HIns' HE']]].
assert (HAB : A <> B) by (intro; subst; Col).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HBC : B <> C) by (intro; subst; Col).
assert (HEqC : EqC O' P' O P) by (apply (cop2_onc6__eqc A B C); assumption).
destruct HD as [HCop1 _]; destruct HE as [HCop2 _].
split; [CopR|].
destruct HIns as [HA [HB _]].
exists O, P; repeat split; [assumption|assumption|assumption|].
apply HEqC; assumption.
Qed.

(* Unused in GeoCoq. *)
Lemma concyclic_1123 : forall A B C,
  ~ collinear A B C -> concyclic A A B C.
Proof.
intros A B C HNCol.
split; [apply coplanar_trivial|].
destruct (exists_circumcenter A B C HNCol) as [G HG].
apply circumcenter__inscribedTriangle in HG; destruct HG as [HA [HB [HC _]]].
exists G, A; repeat split; assumption.
Qed.

End concyclic.