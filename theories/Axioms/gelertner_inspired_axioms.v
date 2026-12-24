(* The code below defines a class of geometric axioms inspired by Gelertner's paper 
 REALIZATION OF A GEOMETRY THEOREM PROVING MACHINE. 
   It includes properties and relations for points, lines, angles, and triangles, 
   along with axioms for congruence and parallelism. The class is checked for correctness. *)

Class Gelertner_inspired_neutral_2D := {
 Gpoint : Type;
 Gcong : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gcollinear : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gbetween : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gbetween_strict : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gbetween4 : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gbetween_strict4 : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gcongruent_angles : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gright_angle : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gperpendicular : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gperpendicular_at : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gopposite_sides : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gsame_side : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gparallel : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gtriangle : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gquadrilateral : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Grectangle : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;
 Gsquare : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop; 
 Gparallelogram : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop; 
 Gmidpoint : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gisosceles : Gpoint -> Gpoint -> Gpoint -> Prop;
 Gcongruent_triangles : Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Gpoint -> Prop;

 (* Collinearity permutation. *)
 ax_col1 : forall A B C, Gcollinear A B C -> Gcollinear A C B;
 (* Collinearity circular permutation. *)
 ax_col2 : forall A B C, Gcollinear A B C -> Gcollinear B C A;
 (* Non collinearity permutation. *)
 ax_col3 : forall A B C, ~Gcollinear A B C -> ~Gcollinear A C B;
  (* Non collinearity circular permutation. *)
 ax_col4 : forall A B C, ~Gcollinear A B C -> ~Gcollinear B C A;
  (* Non collinearity implies distinct points. *)
 ax_col5a : forall A B C, ~Gcollinear A B C -> A <> B;
 ax_col5b : forall A B C, ~Gcollinear A B C -> A <> C;
 ax_col5c : forall A B C, ~Gcollinear A B C -> B <> C;

 ax_col6 : forall A B C D, ~Gcollinear A B C -> Gcollinear A B D -> A <> D -> ~Gcollinear A D C;
 
  (* Betweenness is symetric.*)
 ax_bet_sym : forall A B C, Gbetween A B C -> Gbetween C B A;
  (* Betweenness implies collinearity. *)
 ax_bet_col : forall A B C, Gbetween A B C -> Gcollinear A B C;
  (* Strict Betweenness implies collinearity. *)
 ax_bet_strict_col : forall A B C, Gbetween_strict A B C -> Gcollinear A B C;
  (*  Strict Betweenness is strict. *)
 ax_bet_strict_distinct_1: forall A B C, Gbetween_strict A B C -> A <> B;
 ax_bet_strict_distinct_2: forall A B C, Gbetween_strict A B C -> B <> C;
 ax_bet_strict_distinct_3: forall A B C, Gbetween_strict A B C -> A <> C;
  (* Strict Betweenness is symetric.*)
 ax_bet_strict_sym : forall A B C, Gbetween_strict A B C -> Gbetween_strict C B A;
  (* Pseudo transitivity properties of strict betweenness. *)
 ax_bet_strict_trans_1 : forall A B C D, Gbetween_strict A B C -> Gbetween_strict B C D -> Gbetween_strict A B D;
 ax_bet_strict_trans_2 : forall A B C D, Gbetween_strict A B C -> Gbetween_strict B C D -> Gbetween_strict A C D;

 (* Def Bet4*)
 ax_bet4_1 : forall A B C D, Gbetween4 A B C D -> Gbetween A B C;
 ax_bet4_2 : forall A B C D, Gbetween4 A B C D -> Gbetween A B D;
 ax_bet4_3 : forall A B C D, Gbetween4 A B C D -> Gbetween A C D;
 ax_bet4_4 : forall A B C D, Gbetween4 A B C D -> Gbetween B C D;
 
 (* Def Between_strict4 *)
 ax_betstrict4_1 : forall A B C D, Gbetween_strict4 A B C D -> Gbetween_strict A B C;
 ax_betstrict4_2 : forall A B C D, Gbetween_strict4 A B C D -> Gbetween_strict A B D;
 ax_betstrict4_3 : forall A B C D, Gbetween_strict4 A B C D -> Gbetween_strict A C D;
 ax_betstrict4_4 : forall A B C D, Gbetween_strict4 A B C D -> Gbetween_strict B C D;


  (* Definition of opposite sides. *)
 ax_sides1 : forall A B C X, Gbetween_strict A X B -> ~ Gcollinear A X C -> ~ Gcollinear B X C -> Gopposite_sides X C A B;
 ax_sides2 : forall A B C D X, Gbetween_strict A X B -> Gcollinear C X D -> ~ Gcollinear A C D -> ~ Gcollinear B C D -> Gopposite_sides C D A B;
  
 ax_sides_bet_ncol1 : forall X Y Z U, Gbetween U Z X -> U<>Z -> ~ Gcollinear X Y Z -> ~ Gopposite_sides X Y Z U;
 ax_sides_bet_ncol2 : forall X Y Z U, Gbetween U Z X -> U<>Z -> ~ Gcollinear X Y Z -> Gopposite_sides Z Y X U;
 
 (* Opposite angles are congruent. *)
 ax_opposite_congruent_angles : forall A B C D X, Gbetween_strict A X B -> Gbetween_strict C X D -> Gcongruent_angles A X C B X D;
 (* Same side symetries. *)
 ax_ssides_sym_r : forall A B C D, Gsame_side B C D A -> Gsame_side B C A D;
 ax_ssides_sym_l : forall A B C D, Gsame_side B C D A -> Gsame_side C B A D;
 ax_ssides_1 : forall X Y Z U, Gbetween_strict X Y Z -> ~Gcollinear U X Y -> Gsame_side U X Y Z;
 (* Opposite sides symetries. *)
 ax_osides_sym_l : forall A B C D, Gopposite_sides A C B D -> Gopposite_sides C A B D;
 ax_osides_sym_r : forall A B C D, Gopposite_sides A C B D -> Gopposite_sides A C D B;
 ax_nosides_sym_l : forall A B C D, ~ Gopposite_sides A C B D -> ~ Gopposite_sides C A B D;
 ax_nosides_sym_r : forall A B C D, ~ Gopposite_sides A C B D -> ~ Gopposite_sides A C D B;

 ax_osides_col_os : forall X Y Z U V, Gopposite_sides X Y Z U -> Gcollinear X Y V -> X<>V -> Gopposite_sides X V Z U;
 ax_nosides_col_nos : forall X Y Z U V, ~ Gopposite_sides X Y Z U -> Gcollinear X Y V -> X<>Y -> ~ Gopposite_sides X V Z U;


(* Perpendicularity is only Gbetween proper lines. *)
 ax_perp_distinct1 : forall X Y Z U, Gperpendicular X Y Z U -> X <> Y;
 ax_perp_distinct2 : forall X Y Z U, Gperpendicular X Y Z U -> Z <> U;

(* Segment are symetric in Gperpendicular. *)
 ax_perp_sym_l : forall X Y Z U, Gperpendicular X Y Z U -> Gperpendicular Y X Z U;
 ax_perp_sym_r : forall X Y Z U, Gperpendicular X Y Z U -> Gperpendicular X Y U Z;
 (* Perpendicularity is a symetric relation. *)
 ax_perp_sym : forall X Y Z U, Gperpendicular X Y Z U -> Gperpendicular Z U X Y;

 ax_perp_at_perp : forall X Y Z U V, Gperpendicular_at X Y Z U V -> Gperpendicular Y Z U V;
 ax_perp_at_sym_l : forall X Y Z U V, Gperpendicular_at X Y Z U V -> Gperpendicular_at X Z Y U V;
 ax_perp_at_sym_r : forall X Y Z U V, Gperpendicular_at X Y Z U V -> Gperpendicular_at X Y Z V U;
 ax_perp_at_sym : forall X Y Z U V, Gperpendicular_at X Y Z U V -> Gperpendicular_at X U V Y Z;  
 ax_perp_at__right_angle : forall X Y Z U V, Gperpendicular_at X Y Z U V -> (* X<>Y -> X<>U -> *) Gright_angle U X Y;

 ax_perp_right_angle : forall X Y Z, Gperpendicular X Y Y Z -> Gright_angle X Y Z;
 ax_right_angle_perp : forall X Y Z, X<>Y -> Y<>Z -> Gright_angle X Y Z -> Gperpendicular X Y Y Z;
 ax_perp_col_right : forall X Y Z U, Gperpendicular X Y Z U -> Gcollinear Y Z U -> Gright_angle X Y Z;
 (* This axioms forces the space to be planar. 
 ax_perp_perp_par : forall A B C D E F, Gperpendicular A B C D -> Gperpendicular E F C D -> Gparallel A B E F; *)
 (* Segment are symetric in parallelism. *)
 ax_para_sym_l : forall X Y Z U, Gparallel X Y Z U -> Gparallel Y X Z U;
 ax_para_sym_r : forall X Y Z U, Gparallel X Y Z U -> Gparallel X Y U Z;
 (* Parallelism is a symetric relation. *)
 ax_para_sym : forall X Y Z U, Gparallel X Y Z U -> Gparallel Z U X Y;
 (* Same line preserve parallelism. *)
 ax_par_col : forall A B C D B', A<>B' -> Gparallel A B C D -> Gcollinear A B B' -> Gparallel A B' C D;
(* Equal lines are Gparallel. *)
 ax_col_parallel1 : forall A B C, Gcollinear A B C -> A <> B -> A <> C -> Gparallel A B A C;
 ax_col_parallel2 : forall A B C, Gcollinear A B C -> A <> B -> B <> C -> Gparallel A B B C;
 ax_col_col_parallel : forall W X Y Z, Gcollinear W X Y -> Gcollinear W X Z -> W<>X -> Y<>Z -> Gparallel W X Y Z;
 (* Segment congruence is reflexive. *)
 ax_cong_refl : forall X Y, Gcong X Y X Y;
 (* Segment congruence is symetric. *)
 ax_cong_sym : forall X Y Z U, Gcong X Y Z U -> Gcong Z U X Y;
 (* Segments are symetric. *)
 ax_cong_sym_l : forall X Y Z U, Gcong X Y Z U -> Gcong Y X Z U;
 ax_cong_sym_r : forall X Y Z U, Gcong X Y Z U -> Gcong X Y U Z;

  (* Segment congruence is transitive. *)
 ax_cong_pseudo_trans : forall X Y U V W Z, Gcong X Y U V -> Gcong W Z U V -> Gcong X Y W Z;
  (* Segment addition properties. *)
 ax_cong_sum : forall X Y Z U V W, Gbetween X Y Z -> Gbetween U V W -> Gcong X Y U V -> Gcong Y Z V W -> Gcong X Z U W;  
 ax_cong_diff : forall X Y Z U V W, Gbetween X Y Z -> Gbetween U V W -> Gcong X Y U V -> Gcong X Z U W -> Gcong Y Z V W;


 (* Angle congruence is reflexive. *)
 ax_congruent_angle_refl : forall A B C, A<>B -> B<>C -> Gcongruent_angles A B C A B C;
 ax_congruent_angle_refl_sym : forall A B C, A<>B -> B<>C -> Gcongruent_angles A B C C B A;
 
 (* Angle congruence is symetric. *)
 ax_congruent_angle_sym : forall A B C D E F, Gcongruent_angles A B C D E F -> Gcongruent_angles D E F A B C;
 (* Angles are symetric. *)
 ax_congruent_angle_sym_l : forall A B C D E F, Gcongruent_angles A B C D E F -> Gcongruent_angles C B A D E F;
 ax_congruent_angle_sym_r : forall A B C D E F, Gcongruent_angles A B C D E F -> Gcongruent_angles A B C F E D;
 ax_congruent_angle_sym_lr : forall A B C D E F, Gcongruent_angles A B C D E F -> Gcongruent_angles C B A F E D;
 

 (* Angle change of half-line *)
 
 ax_between_congruent_angles : forall X Y V W, Gbetween_strict V Y W -> V<>X -> Gcongruent_angles W V X Y V X;

 ax_between_congruent_angles_2 : forall X Z V W, Gbetween_strict X Z V -> W<>V -> Gcongruent_angles W V X W V Z;
 
 ax_congruent_angle_same_half_line : forall A B C D, Gbetween_strict A B C -> C<>D -> Gcongruent_angles A C D B C D;
 ax_congruent_angle_same_half_line_2 : forall A B C D E, Gbetween_strict A B C -> Gbetween_strict A D E -> Gcongruent_angles B A D C A E;

 ax_congruent_angle_change_half_line_1 : forall A B C D D' E F, Gbetween_strict E D' D -> Gcongruent_angles A B C D E F -> Gcongruent_angles A B C D' E F;
 ax_congruent_angle_change_half_line_2 : forall A B C D D' E F, Gbetween_strict E D D' -> Gcongruent_angles A B C D E F -> Gcongruent_angles A B C D' E F;

 ax_supp_congruent_angles : forall A B C D E F G H, Gcongruent_angles A B C D E F -> 
    Gbetween_strict A B G -> Gbetween_strict D E H -> Gcongruent_angles G B C H E F;

 (* The supplementary of a right angle is a right angle. *)
 ax_supp_right_right : forall A B C D, Gbetween_strict A B C -> Gright_angle D B C -> Gright_angle D B A;
 (* An angle congruent to a right angle is a right angle. *)
 ax_congruent_right_right : forall A B C X Y Z, Gright_angle A B C -> Gcongruent_angles A B C X Y Z -> Gright_angle X Y Z;
 (* Right angles are congruent. *)
 ax_right_angles_congruent : forall A B C X Y Z, Gright_angle A B C -> Gright_angle X Y Z -> A<>B -> B<>C -> X<>Y -> Y<>Z -> Gcongruent_angles A B C X Y Z; (* NDG added*)
 (* Angle congruence is transitive. *)
 ax_congruent_angle_trans: forall A B C D E F G H I, Gcongruent_angles A B C D E F -> Gcongruent_angles D E F G H I -> Gcongruent_angles A B C G H I;
 ax_congruent_angle_pseudo_trans: forall A B C D E F G H I, Gcongruent_angles A B C D E F -> Gcongruent_angles A B C G H I -> Gcongruent_angles D E F G H I;
 
 (* Parallel lines and angles. 
 ax_congruent_angles_parallel : forall U V W Y Z, Gcongruent_angles U V Y V W Z -> Gbetween U V W -> ~Gopposite_sides V W Y Z ->
  Gparallel V Y W Z;  *)

 (* Right angle symmetry. *)
 ax_right_angle_sym : forall A B C, Gright_angle A B C -> Gright_angle C B A;
 (* The Gmidpoint is equidistant from extremities. *)
 ax_midpoint_cong : forall A B M, Gmidpoint M A B -> Gcong A M M B;
 (* The Gmidpoint is strictly Gbetween the extremitites of the segment. *)
 ax_midpoint_between_strict : forall A B M, Gmidpoint M A B -> A<>B -> Gbetween_strict A M B; (* add ndg or define Gmidpoint as strict ? *)
 ax_midpoint_between : forall A B M, Gmidpoint M A B -> Gbetween A M B;
 (* Definition of Gmidpoint. *)
 ax_midpoint_def : forall A B M, Gbetween_strict A M B -> Gcong A M M B -> Gmidpoint M A B;
 (* Segments in Gmidpoint are symetric. *)
 ax_midpoint_sym : forall A B C, Gmidpoint C A B -> Gmidpoint C B A;
  (* Midpoint properties. *)
 ax_midpoint_cons : forall X Y Z, Y<>Z -> Gcong X Y X Z -> Gcollinear X Y Z -> Gmidpoint X Y Z;
 ax_midpoint_twice : forall X Y Z U V W, Gmidpoint Y X Z -> Gmidpoint V U W -> Gcong X Y U V -> Gcong X Z U W; 
 ax_midpoint_half  : forall X Y Z U V W, Gmidpoint Y X Z -> Gmidpoint V U W -> Gcong X Z U W -> Gcong X Y U V;

 (* Congruence of triangles is a reflexive relation. *)
 ax_congruent_triangles_refl : forall A B C, ~Gcollinear A B C -> Gcongruent_triangles A B C A B C;
  (* Congruence of triangles is a symetric relation. *)
 ax_congruent_triangles_sym : forall A B C D E F, Gcongruent_triangles A B C D E F -> Gcongruent_triangles D E F A B C;
  (* Congruence of triangles is a transitive relation. *)
 ax_congruent_triangles_trans : forall A B C D E F X Y Z, Gcongruent_triangles A B C D E F -> Gcongruent_triangles D E F X Y Z -> Gcongruent_triangles A B C X Y Z;
  (* Congruent triangles are similar*)
 ax_congruent_triangles_congruent_angles : forall A B C D E F, Gcongruent_triangles A B C D E F -> A<>B -> B<>C -> Gcongruent_angles A B C D E F;
  (* Congruent triangles have congruent sides. *)
  (* Side-angle-side *)
 ax_congruent_triangles_sas : forall A B C D E F, ~Gcollinear A B C -> Gcong A B D E -> Gcongruent_angles A B C D E F -> Gcong B C E F -> Gcongruent_triangles A B C D E F;
  (* Side-side-side *)
 ax_congruent_triangles_sss : forall A B C D E F, ~Gcollinear A B C -> Gcong A B D E -> Gcong B C E F -> Gcong F D C A -> Gcongruent_triangles A B C D E F;
  (* Angle-side-angle *)
 ax_congruent_triangles_asa : forall A B C D E F, ~Gcollinear A B C -> Gcongruent_angles C A B F D E -> Gcong A B D E -> Gcongruent_angles A B C D E F -> Gcongruent_triangles A B C D E F;
  (* Side-angle-angle *)
 ax_congruent_triangles_saa : forall A B C D E F, ~Gcollinear A B C -> Gcongruent_angles B C A E F D -> Gcongruent_angles A B C D E F -> Gcong A B D E -> Gcongruent_triangles A B C D E F;
  (* SSA only for right triangles *)
 ax_congruent_triangles_ssa_right : forall A B C D E F, ~Gcollinear A B C -> Gright_angle A B C -> Gright_angle D E F -> Gcong A B D E -> Gcong A C D F -> Gcongruent_triangles A B C D E F;
   (* Congruent triangles provides segment congruence. *)
 ax_congruent_triangles_destruct_1 : forall A B C D E F, Gcongruent_triangles A B C D E F -> Gcong A B D E;
 ax_congruent_triangles_destruct_2 : forall A B C D E F, Gcongruent_triangles A B C D E F -> Gcong B C E F;
 ax_congruent_triangles_destruct_3 : forall A B C D E F, Gcongruent_triangles A B C D E F -> Gcong A C D F;
 
  (* Congruent triangles circular permutation. *)
 ax_congruent_triangles_circular : forall X Y Z U V W, Gcongruent_triangles X Y Z U V W -> Gcongruent_triangles Z X Y W U V;

 ax_isosceles_intro : forall A B C, Gisosceles A B C -> Gcong A B B C;
 ax_isosceles_destruct : forall A B C, Gcong A B B C -> Gisosceles A B C;
 ax_isosceles_congruent_angles : forall A B C, Gisosceles A B C -> A<>B -> A<>C -> B<>C -> Gcongruent_angles B A C B C A;
 ax_congruent_angles_isosceles : forall A B C, Gcongruent_angles B A C B C A -> ~Gcollinear A B C -> Gisosceles A B C;

  (* Triangle *)
  ax_triangle_def : forall A B C, Gtriangle A B C -> ~Gcollinear A B C;

  (* Quadrilateral *)
  ax_quadrilateral_def_1 : forall A B C D, Gquadrilateral A B C D -> ~Gcollinear A B C;
  ax_quadrilateral_def_2 : forall A B C D, Gquadrilateral A B C D -> ~Gcollinear B C D;
  ax_quadrilateral_def_3 : forall A B C D, Gquadrilateral A B C D -> ~Gcollinear C D A;
  ax_quadrilateral_def_4 : forall A B C D, Gquadrilateral A B C D -> ~Gcollinear D A B;
  
 }.

(* We seperate the axioms that needs euclidean geometry. *)

Class Gelertner_inspired_euclidean `(G : Gelertner_inspired_neutral_2D) := {
  (* Definition of Gparallelogram. *)
  ax_parallelogram1 : forall A B C D, ~Gcollinear A B C -> Gparallel A B C D -> Gparallel A D B C -> Gparallelogram A B C D;
  ax_parallelogram_parallel : forall X Y Z W, Gparallelogram W X Y Z -> Gparallel W X Y Z /\ Gparallel W Z X Y;
  ax_parallelogram_cong : forall X Y Z W, Gparallelogram W X Y Z -> Gcong W X Y Z /\ Gcong X Y W Z;
  ax_paralllelogram_diag_midpoint : forall X Y Z U W, Gparallelogram W X Y Z -> Gcollinear W U Y -> Gcollinear X U Z -> Gmidpoint U W Y /\ Gmidpoint U X Z;
  ax_parallelogram_congruent_angles : forall X Y Z W, Gparallelogram W X Y Z -> Gcongruent_angles X W Y Z Y W ;
  ax_parallelogram_opposite_sides_1 : forall A B C D, Gparallelogram A B C D -> Gopposite_sides B D A C;
  ax_parallelogram_opposite_sides_2 : forall A B C D, Gparallelogram A B C D -> Gopposite_sides A C B D;  
  ax_chara_parallelogram_cong_par : forall X Y Z W, Gcong W X Y Z -> Gparallel W X Y Z -> Gopposite_sides W Y X Z -> ~Gcollinear W X Y -> Gparallelogram W X Y Z;

 (* Transitivity of parallelism. *)
  ax_parallel_trans : forall A B C D E F, Gparallel A B C D -> Gparallel C D E F -> Gparallel A B E F;
  ax_parallel_pseudo_trans : forall A B C D E F, Gparallel A B C D -> Gparallel A B E F -> Gparallel C D E F;
  (* Rectangle *)
  ax_rectangle_parallelogram : forall A B C D, Grectangle A B C D -> Gparallelogram A B C D;
  ax_rectangle_def1 : forall A B C D, Grectangle A B C D -> Gright_angle A B C;
  ax_rectangle_def2 : forall A B C D, Grectangle A B C D -> Gright_angle B C D;
  ax_rectangle_def3 : forall A B C D, Grectangle A B C D -> Gright_angle C D A;
  ax_rectangle_def4 : forall A B C D, Grectangle A B C D -> Gright_angle D A B;
  (* Square *)
  ax_square_rectangle : forall A B C D, Gsquare A B C D -> Grectangle A B C D;
  ax_square_cong : forall A B C D, Gsquare A B C D -> Gcong A B B C;
  ax_square_cong_2 : forall A B C D, Gsquare A B C D -> Gcong B C C D;
  ax_square_cong_3 : forall A B C D, Gsquare A B C D -> Gcong C D D A;
  ax_square_cong_4 : forall A B C D, Gsquare A B C D -> Gcong D A A B;
  (* Parallelogram ndg *)
  ax_parallelogram_ncol_1 : forall A B C D, Gparallelogram A B C D -> ~ Gcollinear A B C;
  ax_parallelogram_ncol_2 : forall A B C D, Gparallelogram A B C D -> ~ Gcollinear B C D;
  ax_parallelogram_ncol_3 : forall A B C D, Gparallelogram A B C D -> ~ Gcollinear C D A;
  ax_parallelogram_ncol_4 : forall A B C D, Gparallelogram A B C D -> ~ Gcollinear D A B;

  (* Midpoint theorem *)
  ax_midpoint_th : forall A B C D E, B<>C -> Gmidpoint D A B -> Gmidpoint E A C -> Gparallel B C D E; 
  (* Converse of Gmidpoint theorem *)
  ax_midpoint_th_converse : forall A B C D E, ~ Gcollinear C A B -> Gmidpoint D A B -> Gparallel B C D E -> Gcollinear A C E -> Gmidpoint E A C; (* added NDG *)
  (* Alternate angles formed by Gparallel lines are congruent angles. *)
  ax_alternate_angles_1 : forall A B C D, Gopposite_sides D B A C -> Gparallel A D B C -> Gcongruent_angles A D B C B D; 
  (* If the alternate angles are congruent the lines are Gparallel. *)
  ax_alternate_angles_2 : forall A B C D, Gopposite_sides A C B D -> Gcongruent_angles B A C D C A -> Gparallel A B C D; (* changed *)
 (* not needed  ax_aaa : forall A B C D E F, ~Gcollinear A B C -> Gcongruent_angles A B C D E F -> Gcongruent_angles B C A E F D -> Gcongruent_angles C A B F D E; (* added NDG ? *) *)
  ax_alternate_angle_gen_1: forall U V W X Y Z, Gcongruent_angles U V Z Y X W -> Gopposite_sides V X U Y -> Gbetween4 Z V X W -> Gparallel U V X Y;
  ax_alternate_angle_gen_2: forall U V W X Y Z, Gcongruent_angles U V Z Y X W -> Gopposite_sides V X U Y -> Gbetween4 W V X Z -> Gparallel U V X Y;
  ax_alternate_angle_gen_3: forall U V W X Y Z, Gcongruent_angles U V Z Y X W -> Gopposite_sides V X U Y -> Gbetween4 Z V X W -> Gparallel U V X Y;
  ax_alternate_angle_gen_4: forall U V W X Y Z, Gparallel U V X Y -> Gbetween4 Z V X W -> Gopposite_sides V X U Y -> W<>X -> V<>Z -> Gcongruent_angles W X Y U V Z;
  ax_alternate_angle_gen_5: forall U V W X Y Z, Gparallel U V X Y -> Gbetween4 W V X Z -> Gopposite_sides V X U Y -> Gcongruent_angles W X Y U V Z;
 
  (* The diagonal of a Gparallelogram cuts it into two congruent triangles *)
  ax_congruent_triangles_parallelogram : forall A B C D, Gparallelogram A B C D -> Gcongruent_triangles A B C C D A;
 
  (* Non-Gparallel lines intersect. *)
  ax_non_parallel_intersect : forall A B C D, ~ Gparallel A B C D -> exists X, Gcollinear A B X /\ Gcollinear C D X
}.

