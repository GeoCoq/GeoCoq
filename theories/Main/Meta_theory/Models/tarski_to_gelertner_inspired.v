Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Axioms.gelertner_inspired_axioms.
Require Import GeoCoq.Main.Annexes.parallel_inter_dec.
Require Import GeoCoq.Main.Annexes.quadrilaterals_inter_dec.
Require Import GeoCoq.Main.Annexes.midpoint_theorems.

Section Tarski_neutral_to_Gelertner_neutral.

 Context {Tn : Tarski_neutral}
         {TnEQD : Tarski_neutral_dec Tn}
         {TL2D : Tarski_lower_2D Tn}
         {T2D : Tarski_2D TnEQD TL2D}.

 Definition Between_strict := fun A B C =>
  betweenNonStrict A B C /\ A <> B /\ B <> C /\ A <> C.

 Definition Between4 := fun A B C D =>
  betweenNonStrict A B C /\ betweenNonStrict A B D /\ betweenNonStrict A C D /\ betweenNonStrict B C D.

 Definition BetweenStrict4 := 
  fun A B C D =>
  Between_strict A B C /\ 
  Between_strict A B D /\ 
  Between_strict A C D /\ 
  Between_strict B C D.


 Definition Isosceles := fun A B C =>
  congruent A B B C.

Definition Quadrilateral := fun A B C D =>
  ~ collinear A B C /\
  ~ collinear B C D /\
  ~ collinear C D A /\
  ~ collinear D A B.

Definition Triangle := fun A B C =>
  ~ collinear A B C.

Definition RectangleStrict := fun A B C D =>
  rectangle A B C D /\ ~ collinear A B C /\
  ~ collinear B C D /\
  ~ collinear C D A /\
  ~ collinear D A B.

Definition SquareStrict := fun A B C D =>
  square A B C D /\ ~ collinear A B C /\
  ~ collinear B C D /\
  ~ collinear C D A /\
  ~ collinear D A B.

Instance Gelertner_neutral_2D_follows_from_Tarski_neutral_2D : Gelertner_inspired_neutral_2D.
  Proof.
    eapply (Build_Gelertner_inspired_neutral_2D Tpoint congruent collinear betweenNonStrict Between_strict Between4 BetweenStrict4 congruentAngles rightAngle perpendicular perpendicularAt oppositeSides sameSide parallel Triangle Quadrilateral RectangleStrict SquareStrict parallelogramNdg  midpoint Isosceles congruentTriangles).
    - finish.
    - finish.
    - finish.
    - finish.  
    - intros;repeat split;intro;subst;finish.  
    - intros;repeat split;intro;subst;finish. 
    - intros;repeat split;intro;subst;finish. 
    - intros. intro. apply H. ColR. 
    - finish.
    - finish.
    - intros. unfold Between_strict in *. spliter;finish.
    - intros. unfold Between_strict in *; spliter;finish.
    - intros. unfold Between_strict in *; spliter;finish.
    - intros. unfold Between_strict in *; spliter;finish.
    - intros. unfold Between_strict in *;spliter;split;finish.
    - intros. 
      unfold Between_strict in *; spliter. 
      assert (A<>D) by (intro; treat_equalities; intuition).
      repeat split;finish; eBetween.
    - intros. unfold Between_strict in *;spliter.
      assert (A<>D) by 
       (intro; treat_equalities;intuition).
      spliter;repeat split;finish; eBetween.
    - unfold Between4;intuition.
    - unfold Between4;intuition.
    - unfold Between4;intuition.
    - unfold Between4;intuition.
    - unfold BetweenStrict4;intuition.
    - unfold BetweenStrict4;intuition.
    - unfold BetweenStrict4;intuition.
    - unfold BetweenStrict4;intuition.
    - intros. 
      unfold Between_strict in *;spliter.
      unfold oppositeSides.
      repeat split.
      assumption.
      assumption.
      exists X.
      split;finish.
    - intros.
      unfold Between_strict in *;spliter.
      unfold oppositeSides in *.
      repeat split;finish.
      exists X;finish.
    - intros.
      unfold oppositeSides in *.
      intro;spliter.
      destruct H4 as [T [HC HB]].
      assert_cols.
      assert_diffs.
      assert (T<>X).
       { intro;treat_equalities;finish. }
      apply H2;ColR.
    - intros.
      unfold oppositeSides in *.
      split. ColR.
      split. intro. apply H1. ColR.
      exists Z.
      split. Col. finish.
    - intros. unfold Between_strict in *;spliter.
      apply (l11_14 A X C B D );finish.
    - finish.
    - finish.
    - intros.
      apply(out_one_side_1 U X Y Z X);finish.
      unfold Between_strict in *;spliter.
      unfold onRay;repeat split;finish.
    - finish.
    - finish.
    - finish.
    - finish.
    - intros. apply col_two_sides with (B:=Y);  finish. 
    - intros. intro. apply H. apply col_two_sides with (B:=V);  finish.
    - intros; assert_diffs; finish.
    - intros; assert_diffs; finish.
    - finish.
    - finish.
    - finish.
    - eauto using l8_14_2_1a.
    - finish.
    - finish.
    - finish.
    - intros. eapply perp_in_per_4 with (A:=V) (C:=Z). finish. 
    - finish.

    - intros. apply per_perp;finish.
    - intros. 
      apply l8_16_1 with Z U;finish.
   (*  - intros. apply l12_9_2D with C D; finish. *)
    - finish.
    - finish.
    - finish.
    - intros. eapply par_col_par_2 with B;finish.
    - finish.
    - finish.
    - intros. assert (parallel W X W X) by finish. apply par_col2_par with (C:=W) (D:=X);finish.
    - finish.
    - finish.
    - finish.
    - finish.
    - eCong. 
    - intros. apply l2_11 with (B:=Y) (B':=V);finish.
    - intros. apply l4_3_1  with (A:=X) (A':=U);finish.
    - intros; apply conga_refl;auto.
    - CongA.
    - CongA.
    - intros. finish.
    - intros. finish.
    - intros. finish.
    - intros. apply out2__conga. unfold onRay. unfold Between_strict in *. spliter.
     intuition. unfold onRay. repeat split; finish.    
    - intros. apply out2__conga. unfold onRay. 
     repeat split;finish. unfold onRay. unfold Between_strict in *. spliter. repeat split; finish.    
    - intros. unfold Between_strict in *;spliter.
      eapply out2__conga;finish.
    - intros.
      unfold Between_strict in *;spliter.
      eapply out2__conga;
      unfold onRay;repeat split;finish.
    - intros.
      assert_diffs.
      unfold Between_strict in *;spliter.
      eapply l11_10.
      apply H0;
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
    - intros.
      assert_diffs.
      unfold Between_strict in *;spliter.
      eapply l11_10.
      apply H0;
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
      unfold onRay;repeat split;finish.
    - intros. unfold Between_strict in *;spliter.
      eauto using l11_13;finish.
    - intros. 
      unfold Between_strict in *;spliter.
      apply per_col with C;finish. 
    - intros.
      apply l11_17 with A B C;finish.
    - intros. apply l11_16; finish.
    - intros. eauto using conga_trans.
    - intros. eapply (conga_trans D E F A B C G H I); finish. 
    (*
    - intros.
      assert_diffs.
      apply l12_22_b with (P:=U).
      unfold Out.
      repeat split;finish.
      Search TS OS.
      admit.
      admit. *)
    - finish.  
    - finish.
    - intros. unfold Between_strict in *;spliter.
      assert_diffs.
      repeat split;finish.
    - finish.
    - intros. unfold Between_strict in *;spliter.
      assert_diffs.
      repeat split;finish.
    - finish.
    - intros. apply l7_20_bis;finish.
    - intro. eauto using cong_mid2__cong.
    - intros. eauto using cong_cong_half_1.
    - intros. unfold congruentTriangles in *.
      repeat split;finish.
    - intros. eauto using cong_3_sym. 
    - intros. eauto using cong3_transitivity.
    - intros. apply cong3_conga;finish.
    - intros. 
      assert (T:=cong2_conga_cong A B C D E F H1 H0 H2).
      unfold congruentTriangles;repeat split;finish.
    - intros. unfold congruentTriangles in *.
      repeat split;finish.
    - intros. 
      assert (congruent A C D F /\ congruent B C E F /\ congruentAngles A C B D F E) by (
      apply (l11_50_1 A B C D E F);finish);spliter. 
      unfold congruentTriangles in *;repeat split;finish.
    - intros.
      assert (congruent A C D F /\ congruent B C E F /\ congruentAngles C A B F D E) by 
      (apply (l11_50_2 A B C D E F);finish);spliter. 
      unfold congruentTriangles in *;repeat split;finish.
    - intros. 
      assert (congruentTriangles C B A F E D) by (
      apply cong2_per2__cong_3;finish).
      unfold congruentTriangles in *;spliter;repeat split;finish.
    - intros. unfold congruentTriangles in *;spliter.
      repeat split;finish.
    - intros. unfold congruentTriangles in *;spliter.
      repeat split;finish.
    - intros. unfold congruentTriangles in *;spliter.
      repeat split;finish.
    - intros.
       apply cong_3_swap.
       apply cong_3_swap_2.
       assumption.
    - intros. assumption.
    - intros. assumption.
    - intros. apply l11_44_1_a;finish.
    - intros. 
    unfold Isosceles. 
    cut (congruent B A B C).
    intro;finish.
    apply l11_44_1_b;finish.  
    - intros. assumption.
    - intros. unfold Quadrilateral in *; spliter;assumption.
    - intros. unfold Quadrilateral in *; spliter;assumption.
    - intros. unfold Quadrilateral in *; spliter;assumption.
    - intros. unfold Quadrilateral in *; spliter;assumption.   
Defined.

End Tarski_neutral_to_Gelertner_neutral.

Section Tarski_euclidean_to_Gelertner_euclidean.
 
 Context {Tn : Tarski_neutral}
         {TnEQD : Tarski_neutral_dec Tn}
         {TL2D : Tarski_lower_2D Tn}
         {T2D : Tarski_2D TnEQD TL2D}
         {Teuc : Tarski_euclidean TnEQD TL2D}.

Instance Gelertner_euclidean_follows_from_Tarski_euclidean : Gelertner_inspired_euclidean Gelertner_neutral_2D_follows_from_Tarski_neutral_2D.
  Proof.
    constructor.
  - intros. apply parallel_2_plg;auto.
  - intros.  unfold Gparallelogram in *; simpl in *.
    assert (parallelNonReflexive W X Y Z).
    apply plgs__pars;assumption.
    assert (parallelNonReflexive W Z X Y).
    apply plgs_pars_2;finish.
    split;finish.
  - intros.
    apply plgs_cong in H. unfold congruent in *;simpl in *.
    spliter;repeat split;finish.
  - intros.
    apply parallelogram_strict_midpoint;finish.
  - intros.
    unfold Gparallelogram in *; simpl in *.
    assert (parallelogram W X Y Z) by
    (apply plgs__plg;assumption).
    assert_diffs.
    apply plg_conga1;finish.
  - intros.
     apply (plgs_two_sides A B C D) in H.
     unfold Gopposite_sides in *;spliter;finish.
  - intros.
     apply (plgs_two_sides A B C D) in H.
     unfold Gopposite_sides in *;spliter;finish.
  - intros.
    assert (T:parallelogram W X Y Z \/ parallelogram W X Z Y).
    apply (par_cong_plg W X Y Z);finish.
    destruct T.
    unfold Gparallelogram. simpl in *.
    apply ncol123_plg__plgs.
    assumption.
    assumption.
    apply ncol124_plg__plgs in H3.
    apply plgs_two_sides in H3.
    unfold Gopposite_sides in *;simpl in *.
    spliter.
    assert (sameSide Z Y W X).
    apply ts_ts_os;finish.
    assert (sameSide W X Z Y).
    apply ts_ts_os;finish.
    assert (oppositeSides X Z W Y).
    apply par_two_sides_two_sides;finish.
    assert (sameSide Z Y X W).
    apply ts_ts_os;finish.
    assert (sameSide X Y W Z).
    apply  (os_ts1324__os X W Z Y);finish.
    assert (~ oppositeSides X Y W Z).
    apply l9_9_bis;finish.
    contradiction.
    assumption.
  - intros. 
      unfold Gparallel in *.
      apply par_trans with C D.
      assumption.
      assumption.
  - intros. unfold Gparallel in *.
      apply par_trans with A B;finish.
  - intros. unfold Grectangle in *;simpl in *.
    unfold RectangleStrict in *;spliter.
    unfold rectangle in *;spliter.
    apply ncol124_plg__plgs; finish.
  - intros. unfold RectangleStrict in *;spliter. 
    unfold Grectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per2 with (D:=D). assumption.
  - intros.
    unfold RectangleStrict in *;spliter.
    unfold Grectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per3 with (A:=A). assumption.
  - intros. unfold Grectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per4 in H; finish.
  - intros. unfold Grectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per1 in H;finish.
  - intros.
    unfold Gsquare in *;simpl in *.
    unfold SquareStrict in *;spliter.
    unfold RectangleStrict.
    split.
    apply Square_Rectangle. 
    assumption.
    repeat split;finish.
  - intros. unfold Gsquare in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold square in *. spliter;finish.
  - intros. unfold Gsquare in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold square in *. spliter.
    unfold rectangle in *;spliter.
    assert (congruent A D B C) by (apply plg_cong_2;finish).
    assert (congruent A B C D) by (apply plg_cong_1;finish).
    eCong.
  - intros. unfold Gsquare in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold square in *. spliter.
    unfold rectangle in *;spliter.
    assert (congruent A D B C) by (apply plg_cong_2;finish).
    assert (congruent A B C D) by (apply plg_cong_1;finish).
    assert (congruent A B A D) by eCong.
    eCong.
  - intros. unfold Gsquare in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold square in *. spliter.
    unfold rectangle in *;spliter.
    assert (congruent A D B C) by (apply plg_cong_2;finish).
    assert (congruent A B C D) by (apply plg_cong_1;finish).
    eCong.
  
 (* - intros.
    unfold Gright_angle in *; simpl in *.
    apply Square_Rectangle in H.
    apply rect_per in H.
    repeat split;spliter;finish.
 *)
  - unfold Gparallelogram in *; simpl in *.
    apply parallelogram_strict_not_col.
  - unfold Gparallelogram in *; simpl in *.
    apply parallelogram_strict_not_col_2.
  - unfold Gparallelogram in *; simpl in *.
    apply parallelogram_strict_not_col_3.
  - unfold Gparallelogram in *; simpl in *.
    intros.
    assert (~ collinear A B D).
    eapply parallelogram_strict_not_col_4;eassumption.
    finish.
  - intros. 
      apply(triangle_mid_par B C A E D);finish.
  - intros.
     assert (T:=triangle_par_mid C B A D E).
     apply ax_midpoint_sym.
     apply T;finish.
   - intros.
      apply (l12_21_a D A B C);finish.
   - intros. 
    apply l12_21_b;finish.
  - intros.
    assert (congruentAngles U V X Y X V).
      {
      assert (congruentAngles X V U V X Y).
       {
        unfold Gopposite_sides, Gbetween4 in *; simpl in *; unfold Between4 in *;spliter. 
        assert_diffs.
        apply (l11_13 Z V U W X Y X V);finish.

      }
      finish.
      }
    assert (parallel V U X Y).
     apply (l12_21_b V U X Y);finish.
    unfold Gparallel;simpl. finish.
  - intros.
    unfold Gcongruent_angles in *; simpl in *.
    assert_diffs.
    assert (congruentAngles Y X W Y X V).
    {
      eapply out2__conga.
      unfold onRay;split;finish.
      unfold Between4 in *; simpl in *;spliter.
      unfold onRay; split;finish.
    }  
    assert (congruentAngles U V Z U V X).
    {
      eapply out2__conga.
      unfold onRay;split;finish.
      unfold Between4 in *; simpl in *;spliter.
      unfold onRay; split;finish.
    }
    assert (congruentAngles U V X Y X V).
      assert (congruentAngles U V Z Y X V).
        apply conga_trans with (A':=Y) (B':=X) (C':=W);finish.
      eapply conga_trans with (A':=U) (B':=V) (C':=Z);finish.
    assert (parallel V U X Y) by (apply (l12_21_b V U X Y);finish).
    finish.
  - intros.
    unfold Gcongruent_angles in *; simpl in *.
    assert_diffs.
    assert (congruentAngles X V U V X Y).
    {
      unfold Between4 in *; simpl in *; spliter.
      apply (l11_13 Z V U W X Y X V);finish.
    }
    assert (parallel V U X Y).
     apply (l12_21_b V U X Y);finish.
    finish.
    - intros.
      unfold Gparallel, Gcongruent_angles in *;simpl in *.
      unfold Between4 in *; simpl in *; spliter.
      assert_diffs.
      assert (congruentAngles Y X V U V X).
      {
        apply (l12_21_a X Y V U);finish.
      }
      assert (congruentAngles Z V U W X Y).
      {
        apply (l11_13 X V U V X Y Z W);finish.
      }
      finish.
    - intros.
      unfold Gparallel, Gcongruent_angles in *;simpl in *.
      unfold Between4 in *; simpl in *; spliter.
      assert_diffs.
      assert (congruentAngles U V X Y X V).
      { 
        apply (l12_21_a V U X Y);finish.
      }
      assert (congruentAngles W X Y V X Y).
      {
        apply out2__conga.
        unfold onRay;split;finish.
        unfold onRay;split;finish.
      }
      assert (congruentAngles U V Z U V X).
      {
        apply out2__conga.
        unfold onRay;split;finish.
        unfold onRay;split;finish.
      }

      apply conga_trans with (A':=V) (B':=X) (C':=Y);finish.
      apply conga_trans with (A':=U) (B':=V) (C':=X);finish.
      - intros.
      unfold Gparallelogram in *;simpl in *.
      assert (parallelogram A B C D)
        by (apply plgs__plg;assumption).
      assert_diffs.
      assert (congruent A B C D /\ congruent A D B C)
        by (apply plg_cong;assumption).
      spliter.
      unfold congruentTriangles.
      repeat split;finish.    
    - intros.  unfold Gcollinear;simpl in *.
    apply not_par_inter_exists in H.
    destruct H as [X HX].
    exists X;spliter;split;finish.
Qed.

End Tarski_euclidean_to_Gelertner_euclidean.


Section Gelertner_examples.

Context `{Gelertner_inspired_euclidean}.

Hint Resolve ax_col1 ax_col2 ax_col3 ax_col4 ax_col5a ax_col5b ax_col5c ax_col6 
             ax_bet_strict_col ax_bet_strict_sym ax_bet_strict_trans_1 ax_bet_strict_trans_2
             ax_bet_strict_distinct_1 ax_bet_strict_distinct_2 ax_bet_strict_distinct_3
             ax_sides1 ax_sides2 ax_opposite_congruent_angles ax_ssides_sym_r ax_ssides_sym_l ax_nosides_sym_l ax_nosides_sym_r ax_osides_sym_l ax_osides_sym_r
             ax_perp_distinct1 ax_perp_distinct2
             ax_perp_sym_l ax_perp_sym  ax_perp_col_right
             ax_perp_right_angle ax_right_angle_perp
            (*  ax_perp_perp_par *)
             ax_para_sym_l ax_para_sym ax_para_sym_r
             ax_par_col
             ax_cong_sym ax_cong_sym_l ax_cong_sym_r ax_cong_pseudo_trans ax_cong_sum ax_cong_diff
             ax_right_angle_sym
             ax_congruent_angle_trans
             ax_congruent_angle_refl ax_congruent_angle_sym ax_congruent_angle_sym_l ax_congruent_angle_sym_r 
             ax_congruent_angle_same_half_line ax_supp_right_right ax_congruent_right_right
             ax_right_angles_congruent
             ax_col_parallel1 ax_col_parallel2 
             ax_midpoint_cong ax_midpoint_between_strict ax_midpoint_def ax_midpoint_sym 
             ax_congruent_triangles_refl ax_congruent_triangles_sym ax_congruent_triangles_trans 
             ax_congruent_triangles_sas ax_congruent_triangles_sss ax_congruent_triangles_asa ax_congruent_triangles_saa
             ax_congruent_triangles_destruct_1 ax_congruent_triangles_destruct_2 ax_congruent_triangles_destruct_3
             ax_midpoint_th
             ax_midpoint_th_converse
             ax_parallel_trans
             ax_alternate_angles_1 ax_alternate_angles_2
              : Gelertner_all.

Ltac Gel := eauto with Gelertner_all.

(* Theorems from the appendix of Gelertner's paper: 
   REALIZATION OF A GEOMETRY THEOREM PROVING MACHINE. *)

Example thm_appendix_a :
  forall A B C D,
    ~ Gcollinear B A D ->
    ~ Gcollinear B C D ->
    Gcongruent_angles A B D D B C ->
    Gright_angle B A D ->
    Gright_angle B C D ->
    Gcong A D C D.
Proof.
  intros.
  assert (Gcongruent_angles B A D B C D) 
    by (apply ax_right_angles_congruent;Gel).
  assert (Gcongruent_triangles D B C D B A)
    by (apply ax_congruent_triangles_saa;Gel). 
  Gel.
Qed.

Example thm_appendix_b :
  forall A B C D,
    ~Gcollinear A B D ->
    ~Gcollinear C D B ->
    Gparallel B C A D ->
    Gcong B C A D ->
    Gopposite_sides D B A C ->
    Gcong A B C D.
Proof.
 intros.
 assert (Gcongruent_angles A D B C B D)
  by (apply ax_alternate_angles_1;Gel).
 assert (Gcongruent_triangles B D A D B C)
  by (apply ax_congruent_triangles_sas;Gel).
 Gel.
Qed.


Example thm_appendix_c_with_heuristics :
  forall A B C D M E,
    ~ Gcollinear C E M ->
    ~ Gcollinear B D M -> 
    Gbetween_strict B M C ->
    Gcong B M M C ->
    Gbetween_strict A D M ->
    Gbetween_strict D M E ->
    Gperpendicular B D A M ->
    Gperpendicular C E M E ->
    Gcong B D E C.
Proof.
  intros.
  assert (Gcongruent_angles D M B E M C ) by Gel.
  assert (Gright_angle B D A) by Gel. 
  assert (Gright_angle B D M) by Gel.
  assert (Gright_angle M E C) by Gel. 
  assert (Gcongruent_angles B D M C E M)
    by (apply ax_right_angles_congruent;Gel).
  assert (Gcongruent_triangles B M D C M E)
    by (eapply ax_congruent_triangles_saa;Gel).
  Gel.
Qed. 

(* Those two examples a taken from Gelertner's paper :
   EMPIRICAL EXPLORATIONS OF THE GEOMETRY-THEOREM PROVING MACHINE. *)

Example empirical_appendix_1 :
  forall A B C D E F GG HH,
    Gmidpoint E A B ->
    Gmidpoint F A C ->
    Gmidpoint GG C D ->
    Gmidpoint HH B D ->
    ~Gcollinear E F GG ->
    A<>D ->
    B<>C ->
    Gparallelogram E F GG HH.
Proof.
  intros.
  assert (Gparallel A D F GG) by Gel.
  assert (Gparallel A D  E HH) by Gel.
  assert (Gparallel F GG E HH) by Gel.
  assert (Gparallel B C E F) by Gel.
  assert (Gparallel B C GG HH) by Gel.
  assert (Gparallel E F GG HH) by Gel.
  apply ax_parallelogram1; Gel.
Qed.

Example empirical_appendix_2 :
  forall A B C D E F M K,
    ~Gcollinear F B C ->     
    ~Gcollinear A B D ->
    ~Gcollinear F D K ->
    A <> K -> 
    A <> D ->  
    K <> D -> 
    E <> F ->
    C <> A ->
    D <> B -> 
    F <> M ->
    Gparallel A D B C ->
    Gmidpoint E A C ->
    Gmidpoint F B D ->
    Gbetween_strict M E F ->
    Gbetween_strict A M B ->
    Gbetween_strict C F K ->
    Gcollinear A K D ->
    Gopposite_sides D B K C  ->
    Gcong M B M A.
Proof.
  intros.
  assert (Gparallel K D B C) by Gel.
  assert (Gcongruent_angles K D B C B D) by Gel.
  assert (Gbetween_strict D F B) by Gel.
  assert (Gcong D F F B) by Gel.
  assert (Gcongruent_angles K F D C F B) by Gel.
  assert (Gcongruent_angles B D K F D K) by Gel.
  assert (Gcongruent_angles B D K K D F) by Gel.
  assert (Gcongruent_angles D B C F B C) by Gel.
  assert (Gcongruent_angles C B D C B F) by Gel.
  assert (Gcongruent_angles K D F C B F) by Gel.
  assert (Gcongruent_triangles F D K  F B C)
    by (apply (ax_congruent_triangles_asa F D K  F B C);Gel).
  assert (Gcong K F C F) by Gel.
  assert (Gcong C E E A) by Gel.
  assert (Gbetween_strict C E A) by Gel.
  assert (Gmidpoint F K C) by Gel.
  assert (Gparallel A K E F) by (eapply ax_midpoint_th; Gel).
  assert (Gparallel E F K D) by Gel.
  assert (Gparallel F E B C) by Gel.
  assert (Gcollinear M E F) by Gel.
  assert (Gparallel F M B C) by Gel. 
  assert (Gparallel F M D A) by Gel.
  assert (Gcollinear A M B) by Gel.
  assert (Gmidpoint M B A) by (eapply ax_midpoint_th_converse; Gel).
  Gel.
Qed.

End Gelertner_examples.

Check thm_appendix_a.
