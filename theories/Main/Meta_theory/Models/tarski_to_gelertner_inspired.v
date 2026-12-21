Require Import GeoCoq.Axioms.tarski_axioms.
Require Import GeoCoq.Axioms.gelertner_inspired_axioms.
Require Import GeoCoq.Main.Tarski_dev.Ch12_parallel_inter_dec.
Require Import GeoCoq.Main.Annexes.quadrilaterals_inter_dec.
Require Import GeoCoq.Main.Annexes.midpoint_theorems.

Section Tarski_neutral_to_Gelertner_neutral.

 Context `{TnEQD:Tarski_2D}.

 Definition Between_strict := fun A B C =>
  Bet A B C /\ A <> B /\ B <> C /\ A <> C.

 Definition Between4 := fun A B C D =>
  Bet A B C /\ Bet A B D /\ Bet A C D /\ Bet B C D.

 Definition BetweenStrict4 := 
  fun A B C D =>
  Between_strict A B C /\ 
  Between_strict A B D /\ 
  Between_strict A C D /\ 
  Between_strict B C D.


 Definition Isosceles := fun A B C =>
  Cong A B B C.

Definition Quadrilateral := fun A B C D =>
  ~ Col A B C /\
  ~ Col B C D /\
  ~ Col C D A /\
  ~ Col D A B.

Definition Triangle := fun A B C =>
  ~ Col A B C.

Definition RectangleStrict := fun A B C D =>
  Rectangle A B C D /\ ~ Col A B C /\
  ~ Col B C D /\
  ~ Col C D A /\
  ~ Col D A B.

Definition SquareStrict := fun A B C D =>
  Square A B C D /\ ~ Col A B C /\
  ~ Col B C D /\
  ~ Col C D A /\
  ~ Col D A B.

Instance Gelertner_neutral_2D_follows_from_Tarski_neutral_2D : Gelertner_inspired_neutral_2D.
  Proof.
    eapply (Build_Gelertner_inspired_neutral_2D Tpoint Cong Col Bet Between_strict Between4 BetweenStrict4 CongA Per Perp Perp_at TS OS Par Triangle Quadrilateral RectangleStrict SquareStrict Parallelogram_strict  Midpoint Isosceles Cong_3).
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
      unfold TS.
      repeat split.
      assumption.
      assumption.
      exists X.
      split;finish.
    - intros.
      unfold Between_strict in *;spliter.
      unfold TS in *.
      repeat split;finish.
      exists X;finish.
    - intros.
      unfold TS in *.
      intro;spliter.
      destruct H4 as [T [HC HB]].
      assert_cols.
      assert_diffs.
      assert (T<>X).
       { intro;treat_equalities;finish. }
      apply H2;ColR.
    - intros.
      unfold TS in *.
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
      unfold Out;repeat split;finish.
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
    - eauto using perp_in_perp.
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
    - intros. assert (Par W X W X) by finish. apply par_col2_par with (C:=W) (D:=X);finish.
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
    - intros. apply out2__conga. unfold Out. unfold Between_strict in *. spliter.
     intuition. unfold Out. repeat split; finish.    
    - intros. apply out2__conga. unfold Out. 
     repeat split;finish. unfold Out. unfold Between_strict in *. spliter. repeat split; finish.    
    - intros. unfold Between_strict in *;spliter.
      eapply out2__conga;finish.
    - intros.
      unfold Between_strict in *;spliter.
      eapply out2__conga;
      unfold Out;repeat split;finish.
    - intros.
      assert_diffs.
      unfold Between_strict in *;spliter.
      eapply l11_10.
      apply H0;
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
    - intros.
      assert_diffs.
      unfold Between_strict in *;spliter.
      eapply l11_10.
      apply H0;
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
      unfold Out;repeat split;finish.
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
    - intros. unfold Cong_3 in *.
      repeat split;finish.
    - intros. eauto using cong3_symmetry. 
    - intros. eauto using cong3_transitivity.
    - intros. apply cong3_conga;finish.
    - intros. 
      assert (T:=cong2_conga_cong A B C D E F H1 H0 H2).
      unfold Cong_3;repeat split;finish.
    - intros. unfold Cong_3 in *.
      repeat split;finish.
    - intros. 
      assert (Cong A C D F /\ Cong B C E F /\ CongA A C B D F E) by (
      apply (l11_50_1 A B C D E F);finish);spliter. 
      unfold Cong_3 in *;repeat split;finish.
    - intros.
      assert (Cong A C D F /\ Cong B C E F /\ CongA C A B F D E) by 
      (apply (l11_50_2 A B C D E F);finish);spliter. 
      unfold Cong_3 in *;repeat split;finish.
    - intros. 
      assert (Cong_3 C B A F E D) by (
      apply cong2_per2__cong_3;finish).
      unfold Cong_3 in *;spliter;repeat split;finish.
    - intros. unfold Cong_3 in *;spliter.
      repeat split;finish.
    - intros. unfold Cong_3 in *;spliter.
      repeat split;finish.
    - intros. unfold Cong_3 in *;spliter.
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
    cut (Cong B A B C).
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
 
 Context `{Tneunodim:Tarski_neutral_dimensionless}.
 Context `{Tneudeqdec: @Tarski_neutral_dimensionless_with_decidable_point_equality Tneunodim}.
 Context `{Teuc:@Tarski_euclidean Tneunodim Tneudeqdec}.
 Context `{T2D:@Tarski_2D Tneunodim Tneudeqdec}.

Instance Gelertner_euclidean_follows_from_Tarski_euclidean : Gelertner_inspired_euclidean Gelertner_neutral_2D_follows_from_Tarski_neutral_2D.
  Proof.
    constructor.
  - intros. apply parallel_2_plg;auto.
  - intros.  unfold parallelogram in *; simpl in *.
    assert (Par_strict W X Y Z).
    apply plgs__pars;assumption.
    assert (Par_strict W Z X Y).
    apply plgs_pars_2;finish.
    split;finish.
  - intros.
    apply plgs_cong in H. unfold Cong in *;simpl in *.
    spliter;repeat split;finish.
  - intros.
    apply parallelogram_strict_midpoint;finish.
  - intros.
    unfold parallelogram in *; simpl in *.
    assert (Parallelogram W X Y Z) by
    (apply Parallelogram_strict_Parallelogram;assumption).
    assert (Plg W X Y Z) by 
    (apply parallelogram_to_plg;assumption).
    assert_diffs.
    apply plg_conga1;finish.
  - intros.
     apply (plgs_two_sides A B C D) in H.
     unfold opposite_sides in *;spliter;finish.
  - intros.
     apply (plgs_two_sides A B C D) in H.
     unfold opposite_sides in *;spliter;finish.
  - intros.
    assert (T:Plg W X Y Z \/ Plg W X Z Y).
    apply (par_cong_plg W X Y Z);finish.
    destruct T.
    unfold parallelogram. simpl in *.
    apply ncol123_plg__plgs.
    assumption.
    apply plg_to_parallelogram.
    assumption.
    apply plg_to_parallelogram in H3.
    apply ncol124_plg__plgs in H3.
    apply plgs_two_sides in H3.
    unfold opposite_sides in *;simpl in *.
    spliter.
    assert (OS Z Y W X).
    apply ts_ts_os;finish.
    assert (OS W X Z Y).
    apply ts_ts_os;finish.
    assert (TS X Z W Y).
    apply par_two_sides_two_sides;finish.
    assert (OS Z Y X W).
    apply ts_ts_os;finish.
    assert (OS X Y W Z).
    apply  (os_ts1324__os X W Z Y);finish.
    assert (~ TS X Y W Z).
    apply l9_9_bis;finish.
    contradiction.
    assumption.
  - intros. 
      unfold parallel in *.
      apply par_trans with C D.
      assumption.
      assumption.
  - intros. unfold parallel in *.
      apply par_trans with A B;finish.
  - intros. unfold rectangle in *;simpl in *.
    unfold RectangleStrict in *;spliter.
    unfold Rectangle in *;spliter.
    apply plg_to_parallelogram in H.
    apply ncol124_plg__plgs; finish.
  - intros. unfold RectangleStrict in *;spliter. 
    unfold rectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per2 with (D:=D). assumption.
  - intros.
    unfold RectangleStrict in *;spliter.
    unfold rectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per3 with (A:=A). assumption.
  - intros. unfold rectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per4 in H; finish.
  - intros. unfold rectangle in *; simpl in *.
    unfold RectangleStrict in H;spliter. 
    apply rect_per1 in H;finish.
  - intros.
    unfold square in *;simpl in *.
    unfold SquareStrict in *;spliter.
    unfold RectangleStrict.
    split.
    apply Square_Rectangle. 
    assumption.
    repeat split;finish.
  - intros. unfold square in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold Square in *. spliter;finish.
  - intros. unfold square in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold Square in *. spliter.
    unfold Rectangle in *;spliter.
    apply plg_to_parallelogram in H.
    assert (Cong A D B C) by (apply plg_cong_2;finish).
    assert (Cong A B C D) by (apply plg_cong_1;finish).
    eCong.
  - intros. unfold square in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold Square in *. spliter.
    unfold Rectangle in *;spliter.
    apply plg_to_parallelogram in H.
    assert (Cong A D B C) by (apply plg_cong_2;finish).
    assert (Cong A B C D) by (apply plg_cong_1;finish).
    assert (Cong A B A D) by eCong.
    eCong.
  - intros. unfold square in *; simpl in *.
    unfold SquareStrict in *;spliter.
    unfold Square in *. spliter.
    unfold Rectangle in *;spliter.
    apply plg_to_parallelogram in H.
    assert (Cong A D B C) by (apply plg_cong_2;finish).
    assert (Cong A B C D) by (apply plg_cong_1;finish).
    eCong.
  
 (* - intros.
    unfold right_angle in *; simpl in *.
    apply Square_Rectangle in H.
    apply rect_per in H.
    repeat split;spliter;finish.
 *)
  - unfold parallelogram in *; simpl in *.
    apply parallelogram_strict_not_col.
  - unfold parallelogram in *; simpl in *.
    apply parallelogram_strict_not_col_2.
  - unfold parallelogram in *; simpl in *.
    apply parallelogram_strict_not_col_3.
  - unfold parallelogram in *; simpl in *.
    intros.
    assert (~ Col A B D).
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
    assert (CongA U V X Y X V).
      {
      assert (CongA X V U V X Y).
       {
        unfold opposite_sides, between4 in *; simpl in *; unfold Between4 in *;spliter. 
        assert_diffs.
        apply (l11_13 Z V U W X Y X V);finish.

      }
      finish.
      }
    assert (Par V U X Y).
     apply (l12_21_b V U X Y);finish.
    unfold parallel;simpl. finish.
  - intros.
    unfold congruent_angles in *; simpl in *.
    assert_diffs.
    assert (CongA Y X W Y X V).
    {
      eapply out2__conga.
      unfold Out;split;finish.
      unfold Between4 in *; simpl in *;spliter.
      unfold Out; split;finish.
    }  
    assert (CongA U V Z U V X).
    {
      eapply out2__conga.
      unfold Out;split;finish.
      unfold Between4 in *; simpl in *;spliter.
      unfold Out; split;finish.
    }
    assert (CongA U V X Y X V).
      assert (CongA U V Z Y X V).
        apply conga_trans with (A':=Y) (B':=X) (C':=W);finish.
      eapply conga_trans with (A':=U) (B':=V) (C':=Z);finish.
    assert (Par V U X Y) by (apply (l12_21_b V U X Y);finish).
    finish.
  - intros.
    unfold congruent_angles in *; simpl in *.
    assert_diffs.
    assert (CongA X V U V X Y).
    {
      unfold Between4 in *; simpl in *; spliter.
      apply (l11_13 Z V U W X Y X V);finish.
    }
    assert (Par V U X Y).
     apply (l12_21_b V U X Y);finish.
    finish.
    - intros.
      unfold parallel, congruent_angles in *;simpl in *.
      unfold Between4 in *; simpl in *; spliter.
      assert_diffs.
      assert (CongA Y X V U V X).
      {
        apply (l12_21_a X Y V U);finish.
      }
      assert (CongA Z V U W X Y).
      {
        apply (l11_13 X V U V X Y Z W);finish.
      }
      finish.
    - intros.
      unfold parallel, congruent_angles in *;simpl in *.
      unfold Between4 in *; simpl in *; spliter.
      assert_diffs.
      assert (CongA U V X Y X V).
      { 
        apply (l12_21_a V U X Y);finish.
      }
      assert (CongA W X Y V X Y).
      {
        apply out2__conga.
        unfold Out;split;finish.
        unfold Out;split;finish.
      }
      assert (CongA U V Z U V X).
      {
        apply out2__conga.
        unfold Out;split;finish.
        unfold Out;split;finish.
      }

      apply conga_trans with (A':=V) (B':=X) (C':=Y);finish.
      apply conga_trans with (A':=U) (B':=V) (C':=X);finish.
      - intros.
      unfold parallelogram in *;simpl in *.
      assert (Parallelogram A B C D)
        by (apply Parallelogram_strict_Parallelogram;assumption).
      assert_diffs.
      assert (Cong A B C D /\ Cong A D B C)
        by (apply plg_cong;assumption).
      spliter.
      unfold Cong_3.
      repeat split;finish.    
    - intros.  unfold collinear;simpl in *.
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
    ~ collinear B A D ->
    ~ collinear B C D ->
    congruent_angles A B D D B C ->
    right_angle B A D ->
    right_angle B C D ->
    cong A D C D.
Proof.
  intros.
  assert (congruent_angles B A D B C D) 
    by (apply ax_right_angles_congruent;Gel).
  assert (congruent_triangles D B C D B A)
    by (apply ax_congruent_triangles_saa;Gel). 
  Gel.
Qed.

Example thm_appendix_b :
  forall A B C D,
    ~collinear A B D ->
    ~collinear C D B ->
    parallel B C A D ->
    cong B C A D ->
    opposite_sides D B A C ->
    cong A B C D.
Proof.
 intros.
 assert (congruent_angles A D B C B D)
  by (apply ax_alternate_angles_1;Gel).
 assert (congruent_triangles B D A D B C)
  by (apply ax_congruent_triangles_sas;Gel).
 Gel.
Qed.


Example thm_appendix_c_with_heuristics :
  forall A B C D M E,
    ~ collinear C E M ->
    ~ collinear B D M -> 
    between_strict B M C ->
    cong B M M C ->
    between_strict A D M ->
    between_strict D M E ->
    perpendicular B D A M ->
    perpendicular C E M E ->
    cong B D E C.
Proof.
  intros.
  assert (congruent_angles D M B E M C ) by Gel.
  assert (right_angle B D A) by Gel. 
  assert (right_angle B D M) by Gel.
  assert (right_angle M E C) by Gel. 
  assert (congruent_angles B D M C E M)
    by (apply ax_right_angles_congruent;Gel).
  assert (congruent_triangles B M D C M E)
    by (eapply ax_congruent_triangles_saa;Gel).
  Gel.
Qed. 

(* Those two examples a taken from Gelertner's paper :
   EMPIRICAL EXPLORATIONS OF THE GEOMETRY-THEOREM PROVING MACHINE. *)

Example empirical_appendix_1 :
  forall A B C D E F GG HH,
    midpoint E A B ->
    midpoint F A C ->
    midpoint GG C D ->
    midpoint HH B D ->
    ~collinear E F GG ->
    A<>D ->
    B<>C ->
    parallelogram E F GG HH.
Proof.
  intros.
  assert (parallel A D F GG) by Gel.
  assert (parallel A D  E HH) by Gel.
  assert (parallel F GG E HH) by Gel.
  assert (parallel B C E F) by Gel.
  assert (parallel B C GG HH) by Gel.
  assert (parallel E F GG HH) by Gel.
  apply ax_parallelogram1; Gel.
Qed.

Example empirical_appendix_2 :
  forall A B C D E F M K,
    ~collinear F B C ->     
    ~collinear A B D ->
    ~collinear F D K ->
    A <> K -> 
    A <> D ->  
    K <> D -> 
    E <> F ->
    C <> A ->
    D <> B -> 
    F <> M ->
    parallel A D B C ->
    midpoint E A C ->
    midpoint F B D ->
    between_strict M E F ->
    between_strict A M B ->
    between_strict C F K ->
    collinear A K D ->
    opposite_sides D B K C  ->
    cong M B M A.
Proof.
  intros.
  assert (parallel K D B C) by Gel.
  assert (congruent_angles K D B C B D) by Gel.
  assert (between_strict D F B) by Gel.
  assert (cong D F F B) by Gel.
  assert (congruent_angles K F D C F B) by Gel.
  assert (congruent_angles B D K F D K) by Gel.
  assert (congruent_angles B D K K D F) by Gel.
  assert (congruent_angles D B C F B C) by Gel.
  assert (congruent_angles C B D C B F) by Gel.
  assert (congruent_angles K D F C B F) by Gel.
  assert (congruent_triangles F D K  F B C)
    by (apply (ax_congruent_triangles_asa F D K  F B C);Gel).
  assert (cong K F C F) by Gel.
  assert (cong C E E A) by Gel.
  assert (between_strict C E A) by Gel.
  assert (midpoint F K C) by Gel.
  assert (parallel A K E F) by (eapply ax_midpoint_th; Gel).
  assert (parallel E F K D) by Gel.
  assert (parallel F E B C) by Gel.
  assert (collinear M E F) by Gel.
  assert (parallel F M B C) by Gel. 
  assert (parallel F M D A) by Gel.
  assert (collinear A M B) by Gel.
  assert (midpoint M B A) by (eapply ax_midpoint_th_converse; Gel).
  Gel.
Qed.

End Gelertner_examples.

Check thm_appendix_a.
