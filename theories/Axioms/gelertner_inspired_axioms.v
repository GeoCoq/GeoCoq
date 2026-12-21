(* The code below defines a class of geometric axioms inspired by Gelertner's paper 
 REALIZATION OF A GEOMETRY THEOREM PROVING MACHINE. 
   It includes properties and relations for points, lines, angles, and triangles, 
   along with axioms for congruence and parallelism. The class is checked for correctness. *)

Class Gelertner_inspired_neutral_2D := {
 Gpoint : Type;
 cong : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 collinear : Gpoint -> Gpoint -> Gpoint -> Prop;
 between : Gpoint -> Gpoint -> Gpoint -> Prop;
 between_strict : Gpoint -> Gpoint -> Gpoint -> Prop;
 between4 : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 between_strict4 : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 congruent_angles : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 right_angle : Gpoint -> Gpoint -> Gpoint -> Prop;
 perpendicular : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 perpendicular_at : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 opposite_sides : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 same_side : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 parallel : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 triangle : Gpoint -> Gpoint -> Gpoint -> Prop;
 quadrilateral : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 rectangle : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 square : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop; 
 parallelogram : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop; 
 midpoint : Gpoint -> Gpoint -> Gpoint -> Prop;
 isosceles : Gpoint -> Gpoint -> Gpoint -> Prop;
 congruent_triangles : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;

 (* Collinearity permutation. *)
 ax_col1 : forall A B C, collinear A B C -> collinear A C B;
 (* Collinearity circular permutation. *)
 ax_col2 : forall A B C, collinear A B C -> collinear B C A;
 (* Non collinearity permutation. *)
 ax_col3 : forall A B C, ~collinear A B C -> ~collinear A C B;
  (* Non collinearity circular permutation. *)
 ax_col4 : forall A B C, ~collinear A B C -> ~collinear B C A;
  (* Non collinearity implies distinct points. *)
 ax_col5a : forall A B C, ~collinear A B C -> A <> B;
 ax_col5b : forall A B C, ~collinear A B C -> A <> C;
 ax_col5c : forall A B C, ~collinear A B C -> B <> C;

 ax_col6 : forall A B C D, ~collinear A B C -> collinear A B D -> A <> D -> ~collinear A D C;
 
  (* Betweenness is symetric.*)
 ax_bet_sym : forall A B C, between A B C -> between C B A;
  (* Betweenness implies collinearity. *)
 ax_bet_col : forall A B C, between A B C -> collinear A B C;
  (* Strict Betweenness implies collinearity. *)
 ax_bet_strict_col : forall A B C, between_strict A B C -> collinear A B C;
  (*  Strict Betweenness is strict. *)
 ax_bet_strict_distinct_1: forall A B C, between_strict A B C -> A <> B;
 ax_bet_strict_distinct_2: forall A B C, between_strict A B C -> B <> C;
 ax_bet_strict_distinct_3: forall A B C, between_strict A B C -> A <> C;
  (* Strict Betweenness is symetric.*)
 ax_bet_strict_sym : forall A B C, between_strict A B C -> between_strict C B A;
  (* Pseudo transitivity properties of strict betweenness. *)
 ax_bet_strict_trans_1 : forall A B C D, between_strict A B C -> between_strict B C D -> between_strict A B D;
 ax_bet_strict_trans_2 : forall A B C D, between_strict A B C -> between_strict B C D -> between_strict A C D;

 (* Def Bet4*)
 ax_bet4_1 : forall A B C D, between4 A B C D -> between A B C;
 ax_bet4_2 : forall A B C D, between4 A B C D -> between A B D;
 ax_bet4_3 : forall A B C D, between4 A B C D -> between A C D;
 ax_bet4_4 : forall A B C D, between4 A B C D -> between B C D;
 
 (* Def Between_strict4 *)
 ax_betstrict4_1 : forall A B C D, between_strict4 A B C D -> between_strict A B C;
 ax_betstrict4_2 : forall A B C D, between_strict4 A B C D -> between_strict A B D;
 ax_betstrict4_3 : forall A B C D, between_strict4 A B C D -> between_strict A C D;
 ax_betstrict4_4 : forall A B C D, between_strict4 A B C D -> between_strict B C D;


  (* Definition of opposite sides. *)
 ax_sides1 : forall A B C X, between_strict A X B -> ~ collinear A X C -> ~ collinear B X C -> opposite_sides X C A B;
 ax_sides2 : forall A B C D X, between_strict A X B -> collinear C X D -> ~ collinear A C D -> ~ collinear B C D -> opposite_sides C D A B;
  
 ax_sides_bet_ncol1 : forall X Y Z U, between U Z X -> U<>Z -> ~ collinear X Y Z -> ~ opposite_sides X Y Z U;
 ax_sides_bet_ncol2 : forall X Y Z U, between U Z X -> U<>Z -> ~ collinear X Y Z -> opposite_sides Z Y X U;
 
 (* Opposite angles are congruent. *)
 ax_opposite_congruent_angles : forall A B C D X, between_strict A X B -> between_strict C X D -> congruent_angles A X C B X D;
 (* Same side symetries. *)
 ax_ssides_sym_r : forall A B C D, same_side B C D A -> same_side B C A D;
 ax_ssides_sym_l : forall A B C D, same_side B C D A -> same_side C B A D;
 ax_ssides_1 : forall X Y Z U, between_strict X Y Z -> ~collinear U X Y -> same_side U X Y Z;
 (* Opposite sides symetries. *)
 ax_osides_sym_l : forall A B C D, opposite_sides A C B D -> opposite_sides C A B D;
 ax_osides_sym_r : forall A B C D, opposite_sides A C B D -> opposite_sides A C D B;
 ax_nosides_sym_l : forall A B C D, ~ opposite_sides A C B D -> ~ opposite_sides C A B D;
 ax_nosides_sym_r : forall A B C D, ~ opposite_sides A C B D -> ~ opposite_sides A C D B;

 ax_osides_col_os : forall X Y Z U V, opposite_sides X Y Z U -> collinear X Y V -> X<>V -> opposite_sides X V Z U;
 ax_nosides_col_nos : forall X Y Z U V, ~ opposite_sides X Y Z U -> collinear X Y V -> X<>Y -> ~ opposite_sides X V Z U;


(* Perpendicularity is only between proper lines. *)
 ax_perp_distinct1 : forall X Y Z U, perpendicular X Y Z U -> X <> Y;
 ax_perp_distinct2 : forall X Y Z U, perpendicular X Y Z U -> Z <> U;

(* Segment are symetric in perpendicular. *)
 ax_perp_sym_l : forall X Y Z U, perpendicular X Y Z U -> perpendicular Y X Z U;
 ax_perp_sym_r : forall X Y Z U, perpendicular X Y Z U -> perpendicular X Y U Z;
 (* Perpendicularity is a symetric relation. *)
 ax_perp_sym : forall X Y Z U, perpendicular X Y Z U -> perpendicular Z U X Y;

 ax_perp_at_perp : forall X Y Z U V, perpendicular_at X Y Z U V -> perpendicular Y Z U V;
 ax_perp_at_sym_l : forall X Y Z U V, perpendicular_at X Y Z U V -> perpendicular_at X Z Y U V;
 ax_perp_at_sym_r : forall X Y Z U V, perpendicular_at X Y Z U V -> perpendicular_at X Y Z V U;
 ax_perp_at_sym : forall X Y Z U V, perpendicular_at X Y Z U V -> perpendicular_at X U V Y Z;  
 ax_perp_at__right_angle : forall X Y Z U V, perpendicular_at X Y Z U V -> (* X<>Y -> X<>U -> *) right_angle U X Y;

 ax_perp_right_angle : forall X Y Z, perpendicular X Y Y Z -> right_angle X Y Z;
 ax_right_angle_perp : forall X Y Z, X<>Y -> Y<>Z -> right_angle X Y Z -> perpendicular X Y Y Z;
 ax_perp_col_right : forall X Y Z U, perpendicular X Y Z U -> collinear Y Z U -> right_angle X Y Z;
 (* This axioms forces the space to be planar. 
 ax_perp_perp_par : forall A B C D E F, perpendicular A B C D -> perpendicular E F C D -> parallel A B E F; *)
 (* Segment are symetric in parallelism. *)
 ax_para_sym_l : forall X Y Z U, parallel X Y Z U -> parallel Y X Z U;
 ax_para_sym_r : forall X Y Z U, parallel X Y Z U -> parallel X Y U Z;
 (* Parallelism is a symetric relation. *)
 ax_para_sym : forall X Y Z U, parallel X Y Z U -> parallel Z U X Y;
 (* Same line preserve parallelism. *)
 ax_par_col : forall A B C D B', A<>B' -> parallel A B C D -> collinear A B B' -> parallel A B' C D;
(* Equal lines are parallel. *)
 ax_col_parallel1 : forall A B C, collinear A B C -> A <> B -> A <> C -> parallel A B A C;
 ax_col_parallel2 : forall A B C, collinear A B C -> A <> B -> B <> C -> parallel A B B C;
 ax_col_col_parallel : forall W X Y Z, collinear W X Y -> collinear W X Z -> W<>X -> Y<>Z -> parallel W X Y Z;
 (* Segment congruence is reflexive. *)
 ax_cong_refl : forall X Y, cong X Y X Y;
 (* Segment congruence is symetric. *)
 ax_cong_sym : forall X Y Z U, cong X Y Z U -> cong Z U X Y;
 (* Segments are symetric. *)
 ax_cong_sym_l : forall X Y Z U, cong X Y Z U -> cong Y X Z U;
 ax_cong_sym_r : forall X Y Z U, cong X Y Z U -> cong X Y U Z;

  (* Segment congruence is transitive. *)
 ax_cong_pseudo_trans : forall X Y U V W Z, cong X Y U V -> cong W Z U V -> cong X Y W Z;
  (* Segment addition properties. *)
 ax_cong_sum : forall X Y Z U V W, between X Y Z -> between U V W -> cong X Y U V -> cong Y Z V W -> cong X Z U W;  
 ax_cong_diff : forall X Y Z U V W, between X Y Z -> between U V W -> cong X Y U V -> cong X Z U W -> cong Y Z V W;


 (* Angle congruence is reflexive. *)
 ax_congruent_angle_refl : forall A B C, A<>B -> B<>C -> congruent_angles A B C A B C;
 ax_congruent_angle_refl_sym : forall A B C, A<>B -> B<>C -> congruent_angles A B C C B A;
 
 (* Angle congruence is symetric. *)
 ax_congruent_angle_sym : forall A B C D E F, congruent_angles A B C D E F -> congruent_angles D E F A B C;
 (* Angles are symetric. *)
 ax_congruent_angle_sym_l : forall A B C D E F, congruent_angles A B C D E F -> congruent_angles C B A D E F;
 ax_congruent_angle_sym_r : forall A B C D E F, congruent_angles A B C D E F -> congruent_angles A B C F E D;
 ax_congruent_angle_sym_lr : forall A B C D E F, congruent_angles A B C D E F -> congruent_angles C B A F E D;
 

 (* Angle change of half-line *)
 
 ax_between_congruent_angles : forall X Y V W, between_strict V Y W -> V<>X -> congruent_angles W V X Y V X;

 ax_between_congruent_angles_2 : forall X Z V W, between_strict X Z V -> W<>V -> congruent_angles W V X W V Z;
 
 ax_congruent_angle_same_half_line : forall A B C D, between_strict A B C -> C<>D -> congruent_angles A C D B C D;
 ax_congruent_angle_same_half_line_2 : forall A B C D E, between_strict A B C -> between_strict A D E -> congruent_angles B A D C A E;

 ax_congruent_angle_change_half_line_1 : forall A B C D D' E F, between_strict E D' D -> congruent_angles A B C D E F -> congruent_angles A B C D' E F;
 ax_congruent_angle_change_half_line_2 : forall A B C D D' E F, between_strict E D D' -> congruent_angles A B C D E F -> congruent_angles A B C D' E F;

 ax_supp_congruent_angles : forall A B C D E F G H, congruent_angles A B C D E F -> 
    between_strict A B G -> between_strict D E H -> congruent_angles G B C H E F;

 (* The supplementary of a right angle is a right angle. *)
 ax_supp_right_right : forall A B C D, between_strict A B C -> right_angle D B C -> right_angle D B A;
 (* An angle congruent to a right angle is a right angle. *)
 ax_congruent_right_right : forall A B C X Y Z, right_angle A B C -> congruent_angles A B C X Y Z -> right_angle X Y Z;
 (* Right angles are congruent. *)
 ax_right_angles_congruent : forall A B C X Y Z, right_angle A B C -> right_angle X Y Z -> A<>B -> B<>C -> X<>Y -> Y<>Z -> congruent_angles A B C X Y Z; (* NDG added*)
 (* Angle congruence is transitive. *)
 ax_congruent_angle_trans: forall A B C D E F G H I, congruent_angles A B C D E F -> congruent_angles D E F G H I -> congruent_angles A B C G H I;
 ax_congruent_angle_pseudo_trans: forall A B C D E F G H I, congruent_angles A B C D E F -> congruent_angles A B C G H I -> congruent_angles D E F G H I;
 
 (* Parallel lines and angles. 
 ax_congruent_angles_parallel : forall U V W Y Z, congruent_angles U V Y V W Z -> between U V W -> ~opposite_sides V W Y Z ->
  parallel V Y W Z;  *)

 (* Right angle symmetry. *)
 ax_right_angle_sym : forall A B C, right_angle A B C -> right_angle C B A;
 (* The midpoint is equidistant from extremities. *)
 ax_midpoint_cong : forall A B M, midpoint M A B -> cong A M M B;
 (* The midpoint is strictly between the extremitites of the segment. *)
 ax_midpoint_between_strict : forall A B M, midpoint M A B -> A<>B -> between_strict A M B; (* add ndg or define midpoint as strict ? *)
 ax_midpoint_between : forall A B M, midpoint M A B -> between A M B;
 (* Definition of midpoint. *)
 ax_midpoint_def : forall A B M, between_strict A M B -> cong A M M B -> midpoint M A B;
 (* Segments in midpoint are symetric. *)
 ax_midpoint_sym : forall A B C, midpoint C A B -> midpoint C B A;
  (* Midpoint properties. *)
 ax_midpoint_cons : forall X Y Z, Y<>Z -> cong X Y X Z -> collinear X Y Z -> midpoint X Y Z;
 ax_midpoint_twice : forall X Y Z U V W, midpoint Y X Z -> midpoint V U W -> cong X Y U V -> cong X Z U W; 
 ax_midpoint_half  : forall X Y Z U V W, midpoint Y X Z -> midpoint V U W -> cong X Z U W -> cong X Y U V;

 (* Congruence of triangles is a reflexive relation. *)
 ax_congruent_triangles_refl : forall A B C, ~collinear A B C -> congruent_triangles A B C A B C;
  (* Congruence of triangles is a symetric relation. *)
 ax_congruent_triangles_sym : forall A B C D E F, congruent_triangles A B C D E F -> congruent_triangles D E F A B C;
  (* Congruence of triangles is a transitive relation. *)
 ax_congruent_triangles_trans : forall A B C D E F X Y Z, congruent_triangles A B C D E F -> congruent_triangles D E F X Y Z -> congruent_triangles A B C X Y Z;
  (* Congruent triangles are similar*)
 ax_congruent_triangles_congruent_angles : forall A B C D E F, congruent_triangles A B C D E F -> A<>B -> B<>C -> congruent_angles A B C D E F;
  (* Congruent triangles have congruent sides. *)
  (* Side-angle-side *)
 ax_congruent_triangles_sas : forall A B C D E F, ~collinear A B C -> cong A B D E -> congruent_angles A B C D E F -> cong B C E F -> congruent_triangles A B C D E F;
  (* Side-side-side *)
 ax_congruent_triangles_sss : forall A B C D E F, ~collinear A B C -> cong A B D E -> cong B C E F -> cong F D C A -> congruent_triangles A B C D E F;
  (* Angle-side-angle *)
 ax_congruent_triangles_asa : forall A B C D E F, ~collinear A B C -> congruent_angles C A B F D E -> cong A B D E -> congruent_angles A B C D E F -> congruent_triangles A B C D E F;
  (* Side-angle-angle *)
 ax_congruent_triangles_saa : forall A B C D E F, ~collinear A B C -> congruent_angles B C A E F D -> congruent_angles A B C D E F -> cong A B D E -> congruent_triangles A B C D E F;
  (* SSA only for right triangles *)
 ax_congruent_triangles_ssa_right : forall A B C D E F, ~collinear A B C -> right_angle A B C -> right_angle D E F -> cong A B D E -> cong A C D F -> congruent_triangles A B C D E F;
   (* Congruent triangles provides segment congruence. *)
 ax_congruent_triangles_destruct_1 : forall A B C D E F, congruent_triangles A B C D E F -> cong A B D E;
 ax_congruent_triangles_destruct_2 : forall A B C D E F, congruent_triangles A B C D E F -> cong B C E F;
 ax_congruent_triangles_destruct_3 : forall A B C D E F, congruent_triangles A B C D E F -> cong A C D F;
 
  (* Congruent triangles circular permutation. *)
 ax_congruent_triangles_circular : forall X Y Z U V W, congruent_triangles X Y Z U V W -> congruent_triangles Z X Y W U V;

 ax_isosceles_intro : forall A B C, isosceles A B C -> cong A B B C;
 ax_isosceles_destruct : forall A B C, cong A B B C -> isosceles A B C;
 ax_isosceles_congruent_angles : forall A B C, isosceles A B C -> A<>B -> A<>C -> B<>C -> congruent_angles B A C B C A;
 ax_congruent_angles_isosceles : forall A B C, congruent_angles B A C B C A -> ~collinear A B C -> isosceles A B C;

  (* Triangle *)
  ax_triangle_def : forall A B C, triangle A B C -> ~collinear A B C;

  (* Quadrilateral *)
  ax_quadrilateral_def_1 : forall A B C D, quadrilateral A B C D -> ~collinear A B C;
  ax_quadrilateral_def_2 : forall A B C D, quadrilateral A B C D -> ~collinear B C D;
  ax_quadrilateral_def_3 : forall A B C D, quadrilateral A B C D -> ~collinear C D A;
  ax_quadrilateral_def_4 : forall A B C D, quadrilateral A B C D -> ~collinear D A B;
  
 }.

(* We seperate the axioms that needs euclidean geometry. *)

Class Gelertner_inspired_euclidean `(G : Gelertner_inspired_neutral_2D) := {
  (* Definition of parallelogram. *)
  ax_parallelogram1 : forall A B C D, ~collinear A B C -> parallel A B C D -> parallel A D B C -> parallelogram A B C D;
  ax_parallelogram_parallel : forall X Y Z W, parallelogram W X Y Z -> parallel W X Y Z /\ parallel W Z X Y;
  ax_parallelogram_cong : forall X Y Z W, parallelogram W X Y Z -> cong W X Y Z /\ cong X Y W Z;
  ax_paralllelogram_diag_midpoint : forall X Y Z U W, parallelogram W X Y Z -> collinear W U Y -> collinear X U Z -> midpoint U W Y /\ midpoint U X Z;
  ax_parallelogram_congruent_angles : forall X Y Z W, parallelogram W X Y Z -> congruent_angles X W Y Z Y W ;
  ax_parallelogram_opposite_sides_1 : forall A B C D, parallelogram A B C D -> opposite_sides B D A C;
  ax_parallelogram_opposite_sides_2 : forall A B C D, parallelogram A B C D -> opposite_sides A C B D;  
  ax_chara_parallelogram_cong_par : forall X Y Z W, cong W X Y Z -> parallel W X Y Z -> opposite_sides W Y X Z -> ~collinear W X Y -> parallelogram W X Y Z;

 (* Transitivity of parallelism. *)
  ax_parallel_trans : forall A B C D E F, parallel A B C D -> parallel C D E F -> parallel A B E F;
  ax_parallel_pseudo_trans : forall A B C D E F, parallel A B C D -> parallel A B E F -> parallel C D E F;
  (* Rectangle *)
  ax_rectangle_parallelogram : forall A B C D, rectangle A B C D -> parallelogram A B C D;
  ax_rectangle_def1 : forall A B C D, rectangle A B C D -> right_angle A B C;
  ax_rectangle_def2 : forall A B C D, rectangle A B C D -> right_angle B C D;
  ax_rectangle_def3 : forall A B C D, rectangle A B C D -> right_angle C D A;
  ax_rectangle_def4 : forall A B C D, rectangle A B C D -> right_angle D A B;
  (* Square *)
  ax_square_rectangle : forall A B C D, square A B C D -> rectangle A B C D;
  ax_square_cong : forall A B C D, square A B C D -> cong A B B C;
  ax_square_cong_2 : forall A B C D, square A B C D -> cong B C C D;
  ax_square_cong_3 : forall A B C D, square A B C D -> cong C D D A;
  ax_square_cong_4 : forall A B C D, square A B C D -> cong D A A B;
  (* Parallelogram ndg *)
  ax_parallelogram_ncol_1 : forall A B C D, parallelogram A B C D -> ~ collinear A B C;
  ax_parallelogram_ncol_2 : forall A B C D, parallelogram A B C D -> ~ collinear B C D;
  ax_parallelogram_ncol_3 : forall A B C D, parallelogram A B C D -> ~ collinear C D A;
  ax_parallelogram_ncol_4 : forall A B C D, parallelogram A B C D -> ~ collinear D A B;

  (* Midpoint theorem *)
  ax_midpoint_th : forall A B C D E, B<>C -> midpoint D A B -> midpoint E A C -> parallel B C D E; 
  (* Converse of midpoint theorem *)
  ax_midpoint_th_converse : forall A B C D E, ~ collinear C A B -> midpoint D A B -> parallel B C D E -> collinear A C E -> midpoint E A C; (* added NDG *)
  (* Alternate angles formed by parallel lines are congruent angles. *)
  ax_alternate_angles_1 : forall A B C D, opposite_sides D B A C -> parallel A D B C -> congruent_angles A D B C B D; 
  (* If the alternate angles are congruent the lines are parallel. *)
  ax_alternate_angles_2 : forall A B C D, opposite_sides A C B D -> congruent_angles B A C D C A -> parallel A B C D; (* changed *)
 (* not needed  ax_aaa : forall A B C D E F, ~collinear A B C -> congruent_angles A B C D E F -> congruent_angles B C A E F D -> congruent_angles C A B F D E; (* added NDG ? *) *)
  ax_alternate_angle_gen_1: forall U V W X Y Z, congruent_angles U V Z Y X W -> opposite_sides V X U Y -> between4 Z V X W -> parallel U V X Y;
  ax_alternate_angle_gen_2: forall U V W X Y Z, congruent_angles U V Z Y X W -> opposite_sides V X U Y -> between4 W V X Z -> parallel U V X Y;
  ax_alternate_angle_gen_3: forall U V W X Y Z, congruent_angles U V Z Y X W -> opposite_sides V X U Y -> between4 Z V X W -> parallel U V X Y;
  ax_alternate_angle_gen_4: forall U V W X Y Z, parallel U V X Y -> between4 Z V X W -> opposite_sides V X U Y -> W<>X -> V<>Z -> congruent_angles W X Y U V Z;
  ax_alternate_angle_gen_5: forall U V W X Y Z, parallel U V X Y -> between4 W V X Z -> opposite_sides V X U Y -> congruent_angles W X Y U V Z;
 
  (* The diagonal of a parallelogram cuts it into two congruent triangles *)
  ax_congruent_triangles_parallelogram : forall A B C D, parallelogram A B C D -> congruent_triangles A B C C D A;
 
  (* Non-parallel lines intersect. *)
  ax_non_parallel_intersect : forall A B C D, ~ parallel A B C D -> exists X, collinear A B X /\ collinear C D X
}.

