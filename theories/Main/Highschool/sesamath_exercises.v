Require Export GeoCoq.Main.Highschool.triangles.
Require Export GeoCoq.Main.Highschool.circumcenter.
Require Export GeoCoq.Main.Highschool.gravityCenter.

(** In this file we give as example the proof of some exercises given in
french high-school at 8th Grade (quatrième).
The exercise is taken from
http://mep-outils.sesamath.net/manuel_numerique/index.php?ouvrage=ms4_2011&page_gauche=169
 *)

(** #
<script type="text/javascript" src="https://www.geogebra.org/scripts/deployggb.js"></script>
<script type="text/javascript">
    var applet35 = new GGBApplet({material_id: "xXKV5j7J"}, true);
    var applet36 = new GGBApplet({material_id: "Pp4K9rkb"}, true);
    var applet37 = new GGBApplet({material_id: "pgjEKRMd"}, true);
    var applet38 = new GGBApplet({material_id: "rkDYJXyK"}, true);
    var applet39 = new GGBApplet({material_id: "wPE3EwBr"}, true);
    var applet40 = new GGBApplet({material_id: "FJ859DxG"}, true);
    var applet41 = new GGBApplet({material_id: "mPTQra6U"}, true);
    var applet42 = new GGBApplet({material_id: "d8PwNtGa"}, true);
    var applet44 = new GGBApplet({material_id: "N9SyfPGd"}, true);
    var applet45 = new GGBApplet({material_id: "dFfwvBut"}, true);
    var applet46 = new GGBApplet({material_id: "yV7nKC8E"}, true);
    var applet47 = new GGBApplet({material_id: "eKuUrjFE"}, true);
    var applet48 = new GGBApplet({material_id: "yV7nKC8E"}, true);
    var applet49 = new GGBApplet({material_id: "t2QJ3xbF"}, true);
    var applet50 = new GGBApplet({material_id: "WdJ6GvzE"}, true);
    var applet52 = new GGBApplet({material_id: "rAdHpavY"}, true);

 window.onload = function() {
        applet35.inject('applet_container35', 'preferHTML5');
        applet36.inject('applet_container36', 'preferHTML5');
        applet37.inject('applet_container37', 'preferHTML5');
        applet38.inject('applet_container38', 'preferHTML5');
        applet39.inject('applet_container39', 'preferHTML5');
        applet40.inject('applet_container40', 'preferHTML5');
        applet41.inject('applet_container41', 'preferHTML5');
        applet42.inject('applet_container42', 'preferHTML5');
        applet44.inject('applet_container44', 'preferHTML5');
        applet45.inject('applet_container45', 'preferHTML5');
        applet46.inject('applet_container46', 'preferHTML5');
        applet47.inject('applet_container47', 'preferHTML5');
        applet48.inject('applet_container48', 'preferHTML5');
        applet49.inject('applet_container49', 'preferHTML5');
        applet50.inject('applet_container50', 'preferHTML5');
        applet52.inject('applet_container52', 'preferHTML5');

 } </script>
# **)

Section Exercices.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

(**
Exercice 35 : Dans un triangle rectangle
a. GAZ est un triangle rectangle en A. Les points F, E et R sont
les milieux respectifs de [AZ], [GZ] et [GA]. Fais une figure.
b. Quelle est la nature du quadrilatère FERA ?
Prouve-le.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container35"></div> # **)

Lemma sesamath_4ieme_G2_ex35 : forall G A Z F E R,
  ~ collinear G A Z -> rightAngle G A Z -> midpoint F A Z -> midpoint E G Z ->
  midpoint R G A ->
  rectangle F E R A.
Proof.
intros G A Z F E R HNCol HPer HF HE HR.
assert (HAF : A <> F) by (intro; subst F; treat_equalities; Col).
assert (HAR : A <> R) by (intro; subst R; treat_equalities; Col).
assert (HCol1 := midpoint_col A F Z HF).
assert (HCol2 := midpoint_col G R A HR).
apply plg_per_rect.
- apply ncol134_plg__plgs; [intro; apply HNCol; ColR|].
  apply (varignon' A Z G A); [left|Midpoint..|apply l7_3_2].
  intro; subst; Col.
- right; right; left.
  apply col_col_per_per with Z G; [intro; subst; Col..|Col|Col|Perp].
Qed.

(**
Exercice 36 : Dans un triangle isocèle
ABC est un triangle isocèle en A. [AH] est la hauteur issue de A.
Les points I et J sont les milieux respectifs de [AB] et [AC].

Quelle est la nature de AIHJ ?
*)

(** A first solution using the fact that A I H J is a parallelogram whose
   diagonals are perpendicular *)

(** # <div style="width:448px;height:397px;display:block" id="applet_container36"></div> # **)

Lemma sesamath_4ieme_G2_ex36_aux : forall A B C I J K,
  ~ collinear A B C -> midpoint I A B -> midpoint J A C -> midpoint K B C ->
  parallelogram I J K B.
Proof.
intros A B C I J K HNCol HI HJ HK.
apply (varignon' B A C B); [left|Midpoint|assumption|Midpoint|apply l7_3_2].
intro; subst; Col.
Qed.

Lemma sesamath_4ieme_G2_ex36 : forall A B C H I J,
  isosceles B A C -> perpendicular A H B C -> collinear B H C ->
  midpoint I A B -> midpoint J A C ->
  rhombus A I H J.
Proof.
intros A B C H I J HIso HPerp HCol HI HJ.
destruct (isosceles_foot__midpoint_conga B A C H) as [HNCol [HBH [HCH [HH _]]]];
[assumption|Col|Perp|].
apply perp_rmb.
- apply (varignon' A A B C); [right; intro; subst; Col
                             |apply l7_3_2|assumption|assumption|assumption].
- apply perp_sym, (cop_par_perp__perp B C I J A H); [|Perp|].
  + apply (triangle_mid_par B C A J I); [intro; subst; Col|Midpoint..].
  + apply midpoint_col in HI; apply midpoint_col in HJ.
    assert (HAB : A <> B) by (intro; subst; Col).
    assert (HAC : A <> C) by (intro; subst; Col).
    CopR.
Qed.

(**
Exercice 37 : Avec une médiatrice
SEL est un triangle quelconque. Les points I, M et A sont les milieux respectifs
de [LS], [SE] et [EL]. La médiatrice de [LE] coupe la droite (IM) en O.
a. Fais une figure.
b. Que représente (AO) pour le triangle IMA?
Prouve-le.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container37"></div> # **)

Lemma sesamath_4ieme_G2_ex37 : forall S E L I M A O,
  ~ collinear S E L -> midpoint I L S -> midpoint M S E -> midpoint A E L ->
  perpendicularBisector A O L E -> Coplanar S E L O ->
  perpendicular A O I M.
Proof.
intros S E L I M A O HNCol HI HM HA HPB HCop.
apply perp_sym, (cop_par_perp__perp L E I M A O).
- apply (triangle_mid_par L E S M I); [intro; subst; Col|Midpoint..].
- apply perp_sym, perp_bisect_perp, HPB.
- apply midpoint_col in HI; apply midpoint_col in HM; apply midpoint_col in HA.
  assert (HSE : S <> E) by (intro; subst; Col).
  assert (HSL : S <> L) by (intro; subst; Col).
  assert (HEL : E <> L) by (intro; subst; Col).
  CopR.
Qed.

(**
Exercice 38 avec une médiane
a. Construis un triangle EAU quelconque.
b. Construis la médiane [EL].
Place N milieu de [AE] et M milieu de [EU].
O est le point d'intersection de (EL) et de (MN).
c. Est-il vrai que (OL) est une médiane du triangle LMN ?
Justifie ta réponse.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container38"></div> # **)

Lemma sesamath_4ieme_G2_ex38 : forall E A U M N L,
  ~ collinear E A U -> midpoint N E A -> midpoint M E U -> midpoint L U A ->
  exists O : Tpoint, collinear O E L /\ midpoint O M N.
Proof.
intros E A U M N L HNCol HN HM HL.
destruct (sesamath_4ieme_G2_ex36_aux U E A M L N) as [_ [O [HO1 HO2]]];
[Col|Midpoint|assumption|assumption|].
exists O; split; [apply midpoint_col in HO2; Col|assumption].
Qed.

(** Exercice 39 Dans un demi-cercle
Sur la figure ci-dessous, le point A appartient au cercle de diamètre [CT]
et de centre S.
Les droites (HS) et (CA) sont perpendiculaires.
- Montre que H est le milieu du segment [CA].
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container39"></div> # **)

Lemma sesamath_4ieme_G2_ex39 : forall S C T H A,
  ~ collinear A C T -> circumcenter S C T A -> midpoint S C T ->
  collinear C H A -> perpendicular S H A C ->
  midpoint H A C.
Proof.
intros S C T H A HNCol HCirc HS HCol HPerp.
destruct (circumcenter_cong S C T A HCirc) as [_ [_ HCong]].
assert (HPer : rightAngle C A T)
  by (apply (midpoint_thales S C T A); [Col|assumption|Cong]).
assert (HAC : A <> C) by (intro; subst; Col).
assert (HAT : A <> T) by (intro; subst; Col).
apply (triangle_par_mid A T C S H); [Col|Midpoint| |Col].
apply midpoint_col in HS.
apply (l12_9 A T H S A C); [Cop|Cop|Cop|Cop| |Perp].
assert (HP := per_perp C A T (not_eq_sym HAC) HAT HPer); Perp.
Qed.

(**
Exercice 40 : ABC est un triangle quelconque. R est un point de [BC]. On appelle
S, T, M et N les milieux respectifs de [BR], [RC], [AB] et [AC].
a- Montre que (NT) est parallèle à (MS).
b- Montre que MNTS est un parallélogramme.
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container40"></div> # **)

Lemma sesamath_4ieme_G2_ex40 : forall A B C M R N S T,
  ~ collinear A B C -> betweenNonStrict C R B -> midpoint M A B ->
  midpoint N A C -> midpoint S B R -> midpoint T R C ->
  parallel M S N T /\ parallelogram M S T N.
Proof.
intros A B C M R N S T HNCol HBet HM HN HS HT.
assert (HAR : A <> R) by (intro; subst; apply HNCol; Col).
split.
- apply par_trans with A R.
  + apply par_symmetry, (triangle_mid_par A R B S M); [assumption|Midpoint..].
  + apply (triangle_mid_par A R C T N); [assumption|Midpoint|assumption].
- apply (varignon' A B R C); [right; intro; subst; Col|assumption..].
Qed.

(**
Exercice 41 :
Sur la figure suivante, THL est un triangle quelconque, O est le milieu
du segment [TH], E celui de [TL] et S est un point de [HL].
a- Montre que les angles SAE et TSH ont la même mesure.
b- Montre que A est le milieu de [TS].
*)
(** # <div style="width:748px;height:397px;display:block" id="applet_container41"></div> # **)

Lemma sesamath_4ieme_G2_ex41 :
  forall (T L H O E S A : Tpoint) (a b : Tpoint -> Tpoint -> Tpoint -> Prop),
  ~ collinear T L H -> midpoint E T L -> midpoint O T H -> A <> T -> A <> O ->
  A <> E -> A <> S -> betweenNonStrict T A S -> betweenNonStrict O A E ->
  betweenNonStrict H S L -> S <> H -> S <> L ->
  congruentAngles S A E T S H /\ midpoint A T S.
Proof.
intros T L H O E S A _ _ HNCol HE HO HAT HAO HAE HAS HBet1 HBet2 HBet3
       HSH HSL.
assert (HHL : H <> L) by (intro; subst; Col).
assert (HTH : T <> H) by (intro; subst; Col).
assert (HTO : T <> O) by (intro; subst; treat_equalities; auto).
assert (HCol1 := midpoint_col T O H HO).
assert (HNCol1 : ~ collinear H S T) by (intro; apply HNCol; ColR).
assert (HNCol2 : ~ collinear T A H) by (intro; apply HNCol1; ColR).
assert (HPar : parallel H S O A).
  {
  apply par_col_par_2 with L; [auto|Col|].
  apply par_col_par with E; [auto| |Col].
  apply (triangle_mid_par H L T E O); [assumption|Midpoint..].
  }
assert (HOS : sameSide T A O H).
  {
  apply one_side_symmetry, out_out_one_side with H;
  [apply one_side_reflexivity; Col|apply l6_6, bet_out; Between].
  }
assert (HConga1 : congruentAngles O A T H S T)
  by (apply l12_22_a; [apply bet_out|assumption|Par]; auto).
assert (HConga2 : congruentAngles O A T E A S) by (apply l11_14; auto).
split.
- apply conga_comm, conga_trans with O A T; [apply conga_sym|]; assumption.
- apply l7_2, (triangle_par_mid S H T O A); [Col|Midpoint|Par|Col].
Qed.

(**
Exercice 42 :
ABC est un triangle quelconque. [BI] et [CJ] sont deux médianes, elles se
coupent en G.
On désigne par K le milieu de [BG] et L celui de [CG].
a- Quelle est la nature du quadrilatère IJKL ?
Prouve-le.
b- Que peut-on dire de la position du point G sur chacune des médiane [BI] et
[CJ]?
*)

(** # <div style="width:748px;height:397px;display:block" id="applet_container42"></div> # **)
Lemma sesamath_4ieme_G2_ex42 : forall A B C I K L J G,
  ~ collinear A B C -> centroid G A B C -> midpoint I A C -> midpoint J A B ->
  midpoint K B G -> midpoint L C G ->
  parallelogram I J K L.
Proof.
intros A B C I K L J G HNCol _ HI HJ HK HL.
apply (varignon' C A B G); [left; intro; subst; Col|Midpoint|assumption..].
Qed.

(**
Exercice 44 :
ABCD est un parallélogramme. I est le milieu de [AD] et J le milieu de [BC].
a- Démontre que BJDI est un parallélogramme.
b- Est-il vrai que les droites (BI) et (DJ) divisent la diagonale [AC] en trois
parties égales ?
Justifie ta réponse (ce problème est posé par Euclide dans le Livre III de sas
"Eléments").
*)
(** # <div style="width:748px;height:397px;display:block" id="applet_container44"></div> # **)

Lemma sesamath_4ieme_G2_ex44_1 : forall A B C D I J E F,
  parallelogramNdg A B C D -> midpoint I A D -> midpoint J B C ->
  betweenNonStrict A E C -> betweenNonStrict I E B -> betweenNonStrict A F C ->
  betweenNonStrict D F J ->
  parallelogram B J D I.
Proof.
intros A B C D I J E F HPlgs HI HJ _ _ _ _.
pose proof (plgs_permut A B C D HPlgs) as HPlgs'.
assert (Hdup := HPlgs'); destruct Hdup as [[_ [M [HM1 HM2]]] HNCol].
destruct (half_plgs B C D A J I M) as [_ [HM _]];
[assumption|assumption|Midpoint|assumption|].
split; [left; intro; subst; Col|exists M; split; Midpoint].
Qed.

(**
Exercice 45 :
ABC est un triangle quelconque.
- I est le milieu de [BC].
- M est le symétrique de I par rapport au point A.
- J est le milieu de [AI].

La parallèle à (AC) passent par J coupe (BC) en K.
a- Démontre que K est le milieu de [IC].
b- Démontre que les droites (AK) et (MC) sont parallèles.
c- Que représente le point d'intersection des droites (CA) et (MK) pour le
triangle MIC?
*)
(** # <div style="width:748px;height:397px;display:block" id="applet_container45"></div> # **)

Lemma sesamath_4ieme_G2_ex45 : forall A B C I K J M G,
  ~ collinear A B C -> midpoint I B C -> collinear I A M -> midpoint A I M ->
  midpoint J A I -> parallel J K A C -> collinear K I C ->
  collinear G C A /\ collinear G M K ->
  midpoint K I C /\ parallel A K M C /\ centroid G C M I.
Proof.
intros A B C I K J M G HNCol HI HColM HA HJ HPar HColK [HG1 HG2].
assert (HIC : I <> C) by (intro; subst; treat_equalities; Col).
assert (HCol := midpoint_col B I C HI).
assert (HNCol1 : ~ collinear C A I) by (intro; apply HNCol; ColR).
assert (HK : midpoint K C I)
  by (apply (triangle_par_mid C A I J K); [assumption|assumption|Par|Col]).
assert (HMI : M <> I) by (intro; subst; treat_equalities; Col).
assert (HNCol2 : ~ collinear C M I) by (intro; apply HNCol1; ColR).
split; [Midpoint|split].
- apply par_symmetry, (triangle_mid_par M C I K A);
  [intro; subst; Col|assumption|Midpoint].
- split; [assumption|exists A, K].
  split; [Midpoint|split; [assumption|split; Col]].
Qed.

(**
Exercice 47 :
Sur une droite (d), on considère trois points A, B et C tels que B soit le
milieu de [AC].
Sur une droite (d'), on considère un point A'.
B' est le point d'intersection de (d') et de la parallèle à (AA') passant par B.
C' est le point d'intersection de (d') et de la parallèle à (AA') passant par C.
a- Construis cette figure.
b- Que dire de B'? Prouve-le.
*)
(** # <div style="width:748px;height:397px;display:block" id="applet_container47"></div> # **)

Lemma sesamath_4ieme_G2_ex47 : forall A B C A' B' C',
  ~ collinear A C C' -> ~ collinear A A' C' -> collinear B' A' C' ->
  midpoint B A C -> parallel A A' B B' -> parallel A A' C C' ->
  midpoint B' A' C'.
Proof.
intros A B C A' B' C' HNCol1 HNCol2 HCol HB HPar1 HPar2.
destruct (midpoint_existence A C') as [X HX].
assert (HAC' : A <> C') by (intro; subst; Col).
assert (HCC' : C <> C') by (intro; subst; Col).
assert (HXB : X <> B)
  by (intro; subst X; apply HCC', (symmetric_point_uniqueness A B); Midpoint).
assert (HXC' : X <> C') by (intro; subst; treat_equalities; Col).
assert (HPar3 : parallel A A' B X).
  {
  apply par_trans with C C'; [assumption|].
  apply (triangle_mid_par C C' A X B); [assumption|Midpoint..].
  }
assert (HColX : collinear B B' X)
  by (apply par_id, par_trans with A A'; [apply par_symmetry|]; assumption).
assert (HXB' : X <> B').
  {
  intro; subst X; apply HNCol2.
  assert (HCol' := midpoint_col A B' C' HX); ColR.
  }
apply (triangle_par_mid A' A C' X B'); [Col|Midpoint| |Col].
apply par_left_comm, par_right_comm, par_col_par with B; [auto|Par|Col].
Qed.

End Exercices.