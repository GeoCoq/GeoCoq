Require Export GeoCoq.Main.Annexes.coplanar.
Require Export GeoCoq.Main.Annexes.plane.

Section Coplanarity.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition InPlane P A B C := exists Q, collinear A B Q /\ collinear C P Q.

Definition InPlane' P A B C :=
  collinear A B P \/ sameSide A B C P \/ oppositeSides A B C P.

Definition Cop A B C D := exists E F G,
  ~ collinear E F G /\ InPlane A E F G /\ InPlane B E F G /\
                 InPlane C E F G /\ InPlane D E F G.

Definition Copl A B C D := exists E F G,
  ~ collinear E F G /\ InPlane' A E F G /\ InPlane' B E F G /\
                 InPlane' C E F G /\ InPlane' D E F G.

(** Closes a goal Cop A B C D (resp. Copl A B C D) from a hypothesis stating
    that a permutation of A B C D is coplanar in the same sense. *)
Ltac Cop_perm :=
  match goal with
  | H : Cop _ _ _ _ |- Cop _ _ _ _ =>
      let E := fresh "E" in let F := fresh "F" in let G := fresh "G" in
      destruct H as [E [F [G H]]]; exists E, F, G; tauto
  | H : Copl _ _ _ _ |- Copl _ _ _ _ =>
      let E := fresh "E" in let F := fresh "F" in let G := fresh "G" in
      destruct H as [E [F [G H]]]; exists E, F, G; tauto
  end.

Lemma InPlane__Coplanar : forall A B C P, InPlane P A B C -> Coplanar A B C P.
Proof. intros A B C P [Q []]; exists Q; Col. Qed.

Lemma InPlane'__Coplanar : forall A B C P,
  InPlane' P A B C -> Coplanar A B C P.
Proof. intros A B C P [|[|]]; Cop; apply os__coplanar; auto. Qed.

(* Unused in GeoCoq. *)
Lemma l9_33 : forall A B C D, Copl A B C D <-> Coplanar A B C D.
Proof.
intros A B C D; split.
- intros [E [F [G [HNC [HA [HB [HC HD]]]]]]].
  apply coplanar_pseudo_trans with E F G;
  [assumption|apply InPlane'__Coplanar; assumption..].
- intro HCop.
  assert (HE : forall A B C D, A <> B -> Coplanar A B C D -> Copl A B C D).
    {
    clear -TnEQD TL2D; intros A B C D HAB HCop.
    destruct (col_dec A B C) as [HABC|HABC];
    destruct (col_dec A B D) as [HABD|HABD].
    - destruct (not_col_exists A B) as [E HE]; [assumption|].
      exists A, B, E; repeat split; [assumption|left; Col..].
    - exists A, B, D; repeat split;
      [assumption|left; Col..|right; left; apply one_side_reflexivity; Col].
    - exists A, B, C; repeat split;
      [assumption|left; Col|left; Col
      |right; left; apply one_side_reflexivity; Col|left; Col].
    - exists A, B, C; repeat split;
      [assumption|left; Col|left; Col
      |right; left; apply one_side_reflexivity; Col|].
      destruct (cop__one_or_two_sides A B C D); Col;
      right; [right|left]; assumption.
    }
  destruct (eq_dec_points A B) as [|HAB]; [|apply HE; assumption].
  destruct (eq_dec_points A C) as [|HAC];
  [|cut (Copl A C B D); [intro; Cop_perm|apply HE; Cop]].
  destruct (eq_dec_points A D) as [|HAD];
  [|cut (Copl A D B C); [intro; Cop_perm|apply HE; Cop]].
  subst B C D; destruct (another_point A) as [B HAB].
  destruct (not_col_exists A B) as [C HC]; [assumption|].
  exists A, B, C; repeat split; [assumption|left; Col..].
Qed.

Lemma Cop_aabc : forall A B C, Cop A A B C.
Proof.
intros A B C.
assert (HE : forall A B C, A <> B -> Cop A A B C).
  {
  clear -TnEQD TL2D; intros A B C HAB.
  destruct (col_dec A B C) as [HC|HC].
  - destruct (not_col_exists A B) as [D HD]; [assumption|].
    exists A, B, D; repeat split; [|exists A..|exists B|exists C]; Col.
  - exists A, B, C; repeat split; [|exists A..|exists B|exists A]; Col.
  }
destruct (eq_dec_points A B) as [|HAB]; [|apply HE; assumption].
destruct (eq_dec_points A C) as [|HAC];
[|cut (Cop A A C B); [intro; Cop_perm|apply HE; assumption]].
subst B C; destruct (another_point A) as [B HAB].
destruct (not_col_exists A B) as [C HC]; [assumption|].
exists A, B, C; repeat split; [|exists A..]; Col.
Qed.

Lemma Cop__Coplanar : forall A B C D, Cop A B C D <-> Coplanar A B C D.
Proof.
intros A B C D; split.
- intros [E [F [G [HNC [HA [HB [HC HD]]]]]]].
  apply coplanar_pseudo_trans with E F G;
  [assumption|apply InPlane__Coplanar; assumption..].
- intros [X HX].
  assert (HE : forall A B C D,
                 collinear A B X -> collinear C D X -> Cop A B C D).
    {
    clear -TnEQD TL2D; intros A B C D HC1 HC2.
    destruct (eq_dec_points A B) as [|HAB]; [subst; apply Cop_aabc|].
    destruct (col_dec A B C) as [HC3|HNC3].
    - destruct (col_dec A B D) as [HC4|HNC4].
      + assert (HY : exists Y, X <> Y /\ collinear X Y A /\ collinear X Y B /\
                               collinear X Y C /\ collinear X Y D).
          {
          destruct (eq_dec_points A X) as [|HAX];
          [|exists A; repeat split; ColR].
          destruct (eq_dec_points B X) as [|HBX];
          [|exists B; repeat split; ColR].
          subst; contradiction.
          }
        destruct HY as [Y [HXY [HA [HB [HC HD]]]]].
        destruct (not_col_exists X Y) as [Z HZ]; [assumption|].
        exists X, Y, Z; repeat split;
        [|exists A|exists B|exists C|exists D]; Col.
      + exists A, B, D; repeat split; [assumption|..];
        solve [exists A; Col|exists B; Col|exists C; Col].
    - exists A, B, C; repeat split; [assumption|..];
      solve [exists A; Col|exists B; Col|exists X; Col].
    }
  destruct HX as [[]|[[]|[]]];
  [apply HE; Col|cut (Cop A C B D)|cut (Cop A D B C)];
  [intro; Cop_perm|apply HE; Col|intro; Cop_perm|apply HE; Col].
Qed.

End Coplanarity.