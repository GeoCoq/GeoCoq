Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Meta_theory.Continuity.completeness.
Require Import GeoCoq.Main.Meta_theory.Continuity.grad.
Require Import GeoCoq.Main.Annexes.orthogonality.

(** This file contains the proof that Dedekind completeness implies Hilbert's
    line completeness. *)

Section Completeness.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

(** If there exists n such that (f A) X = n times (f A) (f B),
    then X belongs to the image of the line extension f *)

Lemma extension_grad : forall {Tm: Tarski_neutral}
  {TmEQD : Tarski_neutral_dec Tm}
  {TmL2D : Tarski_lower_2D Tm}
  P Q (f : @Tpoint Tn -> @Tpoint Tm),
  line_extension f P Q ->
  forall A B X, collinear P Q A -> collinear P Q B -> Grad (f A) (f B) X ->
  exists C, collinear P Q C /\ Grad A B C /\ f C = X.
Proof.
intros Tm TmEQD TmL2D P Q f [HPQ [fInj [fBet fCong]]] A B X HA HB HGrad.
destruct (eq_dec_points A B) as [|HAB].
  {
  subst; apply grad112__eq in HGrad; subst.
  exists B; repeat split; [assumption|constructor].
  }
remember (f A) as fA; remember (f B) as fB.
induction HGrad as [|fA fB X X' HGrad HInd HBet HCong];
[exists B; repeat split; [assumption|constructor|subst; reflexivity]|].
destruct HInd as [C [HC [HGrad' HfC]]]; [assumption..|].
destruct (segment_construction A C A B) as [C' [HBet' HCong']]; exists C'.
assert (HC' : collinear P Q C')
  by (apply (colx A C); Col; apply grad_neq__neq13 with B; auto).
split; [assumption|split; [apply grad_stab with C; Cong|]].
apply (construction_uniqueness fA X fA fB); Cong; [|subst; auto..].
intro; subst X; assert (HAC : A = C) by (apply fInj; auto; congruence).
subst; apply grad121__eq, fInj in HGrad; auto.
Qed.

(** If there exists n such that (f A) X = (f A) (f B) divided by 2^n,
    then X belongs to the image of the line extension f *)

Lemma extension_gradexp : forall {Tm: Tarski_neutral}
  {TmEQD : Tarski_neutral_dec Tm}
  {TmL2D : Tarski_lower_2D Tm}
  P Q (f : @Tpoint Tn -> @Tpoint Tm),
  line_extension f P Q ->
  forall A B X, collinear P Q A -> collinear P Q B -> GradExp (f A) X (f B) ->
  exists C, collinear P Q C /\ GradExp A C B /\ f C = X.
Proof.
intros Tm TmEQD TmL2D P Q f [HPQ [fInj [fBet fCong]]] A B X HA HB.
remember (f A) as fA; remember (f B) as fB; rewrite gradexp__gradexpinv.
intro HI; induction HI as [|fA fB C C' HBet0 HCong0 HI HInd];
[exists B; repeat split; [assumption|constructor|subst; reflexivity]|].
rename C into X, C' into X'.
destruct HInd as [C [HC [HGrad HfC]]]; [assumption..|].
destruct (midpoint_existence A C) as [C' [HBet HCong]]; exists C'.
assert (HColC' : collinear P Q C')
  by (destruct (eq_dec_points A C); [treat_equalities|apply (colx A C)]; Col).
split; [assumption|split; [|apply l7_17 with fA fB; split; subst; auto]].
rewrite gradexp__gradexpinv; apply gradexpinv_stab with C; auto.
rewrite <- gradexp__gradexpinv; assumption.
Qed.

(** Given a line extension f to a line l in an Archimedean space, the image
    of f is dense in l. It suffices to prove it when (f P) (f Q) < A B and
    A is between (f P) and B. Archimedes' axiom allows to construct fQ' by
    repeated bisection such that (f P) fQ' is smaller than A B, and
    extension_gradexp gives Q' on P Q such that fQ' = f Q'. Repeated
    duplication of (f P) (f Q) allows to reach a point Y (reach__grad_min)
    strictly between A and B, and there is a point X on P Q such that
    (f X) = Y by extension_grad. *)

Lemma extension_image_density : forall {Tm: Tarski_neutral}
  {TmEQD : Tarski_neutral_dec Tm}
  {TmL2D : Tarski_lower_2D Tm}
  P Q (f : @Tpoint Tn -> @Tpoint Tm),
  @archimedes_axiom Tm ->
  line_extension f P Q ->
  forall A B, collinear (f P) (f Q) A -> collinear (f P) (f Q) B -> A <> B ->
  exists X, collinear P Q X /\ betweenNonStrict A (f X) B /\
            f X <> A /\ f X <> B.
Proof.
intros Tm TmEQD TmL2D P Q f archi HPQ A B; revert P Q A B HPQ.
assert (HMain : forall P Q A B,
                  line_extension f P Q ->
                  A <> B -> lessThan (f P) (f Q) A B ->
                  betweenNonStrict (f P) (f Q) A ->
                  betweenNonStrict (f P) A B ->
                  exists X, collinear P Q X /\ betweenNonStrict A (f X) B /\
                            f X <> A /\ f X <> B).
  {
  intros P Q A B fPQ HAB HLt HBet1 HBet2.
  assert (HfPfQ : f P <> f Q)
    by (intro; destruct fPQ as [HPQ [fInj _]]; apply HPQ, fInj; Col).
  cut (exists C, Grad (f P) (f Q) C /\ betweenNonStrict A C B /\
                 C <> A /\ C <> B).
  - intros [C [HGrad [HBetC [HCA HCB]]]].
    destruct (extension_grad P Q f fPQ P Q C) as [X [HXCol [_ HfX]]];
    [Col|Col|assumption|].
    subst C; exists X; split; [assumption|split; [|split]; assumption].
  - destruct (reach__grad_min (f P) (f Q) A) as
      [D [E [HBetD [HGradD [HEA [HBetE [HBetDE HCongE]]]]]]];
    [assumption|assumption|apply archi; assumption|].
    assert (HBet3 : betweenNonStrict D A E)
      by (apply (between_exchange3 (f P)); assumption).
    exists E; split; [apply grad_stab with D; assumption|split; [|split]].
    + apply l6_13_1.
      * destruct (eq_dec_points A D) as [|HAD]; [subst D|].
        -- apply l6_2 with (f P); [auto|auto| |eBetween|Between].
           intro HE; subst A; apply HfPfQ, between_identity, HBet1.
        -- apply l6_2 with D; eBetween.
      * apply le_transitivity with D E; [Le|].
        apply le_transitivity with (f P) (f Q); Le.
    + auto.
    + intro; subst E; apply lt__nle in HLt; apply HLt.
      apply le_transitivity with D B; Le.
  }
assert (HX : forall P Q A B,
               line_extension f P Q ->
               collinear (f P) (f Q) A -> collinear (f P) (f Q) B -> A <> B ->
               lessThan (f P) (f Q) A B -> betweenNonStrict (f P) A B ->
               exists X, collinear P Q X /\ betweenNonStrict A (f X) B /\
                         f X <> A /\ f X <> B).
  {
  intros P Q A B fPQ HColA HColB HAB HLt HBet.
  assert (Hdup := fPQ); destruct Hdup as [HPQ [fInj [fBet fCong]]].
  assert (HfPfQ : f P <> f Q) by (intro; apply HPQ, fInj; Col).
  destruct (eq_dec_points (f P) A) as [|HfPA]; [subst A|].
  - destruct (or_bet_out (f Q) (f P) B) as [HBet'|[HOut|HNCol]];
    [|exists Q|exfalso; Col].
    + destruct (segment_construction Q P P Q) as [Q' [HBetQ' HCongQ']].
      assert (HPQ'' : P <> Q') by (intro; treat_equalities; auto).
      assert (HBetf : betweenNonStrict (f Q) (f P) (f Q'))
        by (apply fBet; Col).
      assert (HCongf : congruent (f P) (f Q') (f P) (f Q))
        by (apply fCong; Col).
      assert (HfPfQ' : f P <> f Q') by (intro; apply HPQ'', fInj; Col).
      exists Q'; split; [Col|split; [|split]].
      * apply l6_13_1; [apply l6_2 with (f Q); Between|].
        apply le_transitivity with (f P) (f Q); Le.
      * auto.
      * intro HE; rewrite HE in HCongf; destruct HLt as [_ HNCong].
        apply HNCong; Cong.
    + split; [Col|split; [apply l6_13_1; Le|split; [auto|]]].
      intro HE; rewrite HE in HLt; destruct HLt as [_ HNCong].
      apply HNCong; Cong.
  - destruct HColA as [HBetA|[HBetA|HBetA]].
    + apply (HMain P Q A B); assumption.
    + destruct (eq_dec_points (f Q) A) as [|HfQA]; [subst A|exists Q].
      * destruct (segment_construction P Q P Q) as [Q' [HBetQ' HCongQ']].
        assert (HBetf : betweenNonStrict (f P) (f Q) (f Q'))
          by (apply fBet; Col).
        assert (HCongf : congruent (f Q) (f Q') (f P) (f Q))
          by (apply fCong; Col).
        assert (HfQfQ' : f Q <> f Q')
          by (intro HE; rewrite <- HE in HCongf; apply HfPfQ;
              apply cong_identity with (f Q); Cong).
        assert (HLt2 : lessThan (f Q) (f Q') (f Q) B)
          by (apply (cong2_lt__lt (f P) (f Q) (f Q) B); Cong).
        exists Q'; split; [Col|split; [|split; [auto|]]].
        -- apply l6_13_1; Le; apply l6_2 with (f P); Between.
        -- intro HE; rewrite HE in HLt2; destruct HLt2 as [_ HNCong].
           apply HNCong; Cong.
      * assert (HLt2 : lessThan A (f Q) A B)
          by (apply le1234_lt__lt with (f P) (f Q); Le).
        split; [Col|split; [|split; [auto|]]].
        -- apply l6_13_1; Le; apply l6_2 with (f P); Between.
        -- intro HE; rewrite HE in HLt2; destruct HLt2 as [_ HNCong].
           apply HNCong; Cong.
    + destruct (HMain Q P A B) as [X [HX1 HX2]];
      [apply line_extension_symmetry, fPQ|assumption|apply lt_left_comm, HLt
      |Between|apply outer_transitivity_between2 with (f P); Between|].
      exists X; split; [Col|assumption].
  }
intros P Q A B fPQ HColA HColB HAB.
assert (Hdup := fPQ); destruct Hdup as [HPQ [fInj [fBet fCong]]].
assert (HfPfQ : f P <> f Q) by (intro; apply HPQ, fInj; Col).
destruct (reach__ex_gradexp_lt (f P) (f Q) A B) as [fQ' [HGrad' HLt]]; auto.
destruct (extension_gradexp P Q f fPQ P Q fQ') as [Q' [_ [HGrad]]]; Col.
subst fQ'; apply gradexp__grad in HGrad; apply gradexp__grad in HGrad'.
assert (HPQ' : P <> Q') by (intro; subst; apply grad112__eq in HGrad; auto).
assert (fPQ' : line_extension f P Q')
  by (apply line_extension_stability with Q; Col).
assert (HCols : collinear (f P) (f Q') A /\ collinear (f P) (f Q') B /\
                collinear (f P) A B)
  by (split; [|split]; apply col_transitivity_1 with (f Q); Col).
assert (HColX : forall X, collinear P Q' X -> collinear P Q X)
  by (intros; apply col_transitivity_1 with Q'; Col).
destruct HCols as [HColA' [HColB' HE]].
assert (HH : betweenNonStrict (f P) A B \/ betweenNonStrict (f P) B A ->
             exists X, collinear P Q X /\ betweenNonStrict A (f X) B /\
                       f X <> A /\ f X <> B).
  {
  intros [HBet|HBet].
  - destruct (HX P Q' A B) as [X [HX1 [HX2 [HX3 HX4]]]]; Col.
    exists X; split; [apply HColX, HX1|split; [|split]; assumption].
  - destruct (HX P Q' B A) as [X [HX1 [HX2 [HX3 HX4]]]]; Col;
    [apply lt_right_comm, HLt|].
    exists X; split; [apply HColX, HX1|split; [Between|split; assumption]].
  }
destruct HE as [|[|]]; [apply HH; Between..|].
destruct (eq_dec_points (f P) A); [subst; apply HH; Between|].
destruct (eq_dec_points (f P) B); [subst; apply HH; Between|].
exists P; repeat split; Col; Between.
Qed.

Lemma dedekind_variant__completeness :
  dedekind_variant -> line_completeness.
Proof.
intros dedekind Tm Tm2 Tm3 P Q f archi fLineExt A HA.
destruct (eq_dec_points (f P) A) as [|HfPA]; [subst; exists P; split; Col|].
assert (HR : exists R, collinear P Q R /\ betweenNonStrict (f P) A (f R)).
  {
  destruct (segment_construction (f P) A (f P) A) as [A1 [HBet1 HCong1]].
  assert (HAA1 : A <> A1) by (intro; treat_equalities; auto).
  destruct (extension_image_density P Q f archi fLineExt A A1)
    as [R [HR1 [HR2 [HR3 HR4]]]];
  [assumption|apply col_transitivity_1 with A; Col|assumption|].
  exists R; split; eBetween.
  }
destruct HR as [R [HR1 HR2]].
destruct (dedekind
            (fun X => collinear P Q X /\ betweenNonStrict (f P) (f X) A /\
                      (f X) <> A)
            (fun X => collinear P Q X /\ betweenNonStrict (f P) A (f X)) P R)
  as [B HB]; simpl.
- repeat split; Col; Between.
- split; assumption.
- intros Z HZ.
  assert (HPR : P <> R) by (intro; treat_equalities; auto).
  assert (HColZ : collinear P Q Z)
    by (apply col_transitivity_1 with R; Col).
  destruct (eq_dec_points (f Z) A) as [|HfZA]; [subst; right; split; Between|].
  assert (HOut : onRay (f P) (f Z) A).
    {
    apply l6_7 with (f R); [|Out].
    destruct HZ as [HZP [HRP Hdij]].
    destruct fLineExt as [HPQ [fInj [fBet fCong]]].
    repeat split; [intro; apply HZP, fInj; Col|intro; apply HRP, fInj; Col|].
    destruct Hdij; [left|right]; apply fBet; Col.
    }
  destruct HOut as [_ [_ [|]]]; [left|right]; split; auto.
- intros X Y [HX1 [HX2 HX3]] [HY1 HY2].
  split; [apply (line_extension_reverse_bet f P Q); Col; eBetween|].
  intro; treat_equalities; contradiction.
- exists B.
  assert (HBet : betweenNonStrict P B R) by (apply HB; split; Col; Between).
  assert (HColB : collinear P Q B)
    by (apply col_transitivity_1 with R; Col; intro; treat_equalities; auto).
  destruct (eq_dec_points (f B) A) as [|HfBA]; [split; assumption|exfalso].
  assert (Hdup := fLineExt); destruct Hdup as [HPQ [fInj [fBet fCong]]].
  destruct (extension_image_density P Q f archi fLineExt A (f B))
    as [X [HX1 [HX2 [HX3 Habs]]]]; [assumption| |auto|].
  { apply (pres_bet_line__col f P Q); Col. }
  destruct (l5_3 (f P) A (f B) (f R)); [assumption|apply fBet; Col|
                                        apply Habs|apply Habs].
  + apply between_equality with (f P).
    * apply between_symmetry, fBet, HB; try split; Col; Between.
      apply between_inner_transitivity with (f B); assumption.
    * clear dependent R; eBetween.
  + apply between_equality with (f P); [clear dependent R; eBetween|].
    apply between_exchange3 with (f R);
    [|apply bet3__bet with A (f B); eBetween].
    apply between_symmetry, fBet; Col.
    apply HB; split; Col.
    split; [apply between_exchange2 with (f B); Between|assumption].
Qed.

End Completeness.