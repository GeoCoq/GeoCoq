From Stdlib Require Import NArith.
Require Import GeoCoq.Main.Meta_theory.Models.tarski_to_col_theory.
Require Export GeoCoq.Coinc.ColR_tactic.
Require Import GeoCoq.Coinc.Utils.sets.

(*
Section Test.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Goal forall A B C D,
  A <> B ->
  collinear A B C -> collinear A B D ->
  collinear B C D.
Proof.
intros.
Time Col_refl Tpoint Col.
Defined.

(*
Set Debug Cbv.
*)

Goal True.
Proof.
time let c := (eval compute in Unnamed_thm) in
assert (c = c).
Qed.

End Test.
*)

(*
Section Test.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Set Ltac Profiling.
Set Printing All.

Goal forall P73 P106 P79 P29 P62 P88 P117 P139 P69 P9 P59 P17 P96 P48 P114 P85 P54 P16 P58 P43 P3 P99 P136 P12 P100 P32 P65 P57 P109 P40 P113 P64 P77 P18 P1 P86 P35 P121 P20 P36 P98 P14 P52 P128 P63 P132 P129 P75 P97 P7 P46 P60 P111 P34 P104 P61 P41 P44 P10 P135 P49 P84 P112 P0 P123 P116 P5 P68 P140 P22 P124 P31 P82 P137 P134 P94 P51 P70 P47 P50 P115 P130 P126 P83 P105 P55 P93 P39 P108 P11 P15 P122 P6 P21 P72 P19 P4 P80 P56 P131 P103 P37 P90 P42 P38 P133 P138 P8 P26 P71 P81 P28 P24 P125 P45 P2 P33 P74 P110 P30 P78 P66 P27 P25 P120 P92 P53 P118 P127 P107 P95 P89 P76 P13 P87 P101 P119 P91 P67 P102 P23, collinear P30 P127 P118 -> collinear P25 P2 P120 -> P103 <> P131 -> collinear P130 P15 P11 -> collinear P84 P34 P112 -> collinear P111 P128 P60 -> collinear P74 P110 P71 -> collinear P43 P3 P17 -> collinear P25 P120 P33 -> P92 <> P53 -> collinear P138 P80 P133 -> collinear P70 P55 P93 -> collinear P120 P25 P110 -> collinear P0 P31 P82 -> collinear P132 P34 P104 -> P1 <> P18 -> collinear P139 P54 P85 -> P41 <> P61 -> P52 <> P14 -> P66 <> P27 -> collinear P0 P61 P123 -> P48 <> P114 -> P88 <> P117 -> P116 <> P5 -> P118 <> P127 -> collinear P96 P117 P17 -> P78 <> P30 -> collinear P40 P113 P100 -> P15 <> P11 -> betweenNonStrict P0 P1 P2 -> collinear P97 P36 P75 -> collinear P23 P91 P102 -> P87 <> P13 -> P80 <> P56 -> collinear P49 P135 P111 -> collinear P39 P19 P4 -> P125 <> P45 -> collinear P96 P29 P17 -> P21 <> P72 -> P113 <> P40 -> collinear P119 P118 P101 -> collinear P83 P122 P6 -> collinear P114 P69 P48 -> collinear P135 P140 P68 -> collinear P77 P121 P20 -> P43 <> P3 -> collinear P72 P21 P108 -> collinear P112 P68 P140 -> P74 <> P110 -> collinear P100 P58 P12 -> collinear P93 P55 P115 -> P46 <> P7 -> collinear P45 P133 P125 -> collinear P75 P41 P61 -> collinear P136 P48 P99 -> collinear P107 P66 P95 -> collinear P127 P118 P27 -> collinear P28 P24 P42 -> collinear P109 P35 P86 -> collinear P51 P105 P83 -> P68 <> P140 -> collinear P43 P57 P109 -> collinear P57 P109 P3 -> collinear P47 P82 P70 -> collinear P52 P18 P14 -> P89 <> P76 -> P91 <> P67 -> collinear P2 P33 P81 -> collinear P110 P74 P24 -> collinear P131 P8 P26 -> collinear P5 P116 P44 -> collinear P121 P20 P40 -> collinear P102 P23 P101 -> P99 <> P136 -> P138 <> P133 -> P119 <> P101 -> collinear P88 P114 P48 -> P19 <> P4 -> collinear P105 P122 P6 -> P55 <> P93 -> collinear P19 P42 P38 -> collinear P10 P44 P7 -> collinear P47 P70 P22 -> collinear P114 P3 P43 -> P57 <> P109 -> P94 <> P51 -> P65 <> P32 -> P129 <> P132 -> collinear P19 P4 P15 -> collinear P102 P23 P89 -> collinear P55 P21 P72 -> collinear P29 P62 P79 -> collinear P82 P31 P5 -> collinear P63 P20 P128 -> P47 <> P70 -> collinear P8 P2 P33 -> P31 <> P82 -> collinear P132 P129 P121 -> P139 <> P69 -> collinear P40 P99 P113 -> collinear P7 P14 P46 -> collinear P50 P115 P134 -> collinear P54 P99 P136 -> collinear P13 P23 P102 -> collinear P76 P89 P120 -> collinear P100 P85 P12 -> collinear P13 P92 P87 -> collinear P84 P124 P22 -> collinear P129 P98 P132 -> collinear P139 P69 P73 -> collinear P53 P78 P92 -> P71 <> P81 -> collinear P122 P103 P131 -> collinear P113 P35 P86 -> collinear P42 P38 P56 -> collinear P109 P57 P136 -> collinear P61 P41 P46 -> P12 <> P100 -> P120 <> P25 -> collinear P108 P126 P39 -> collinear P68 P94 P51 -> P97 <> P75 -> collinear P137 P116 P134 -> P6 <> P122 -> P26 <> P8 -> collinear P56 P80 P11 -> collinear P90 P8 P26 -> collinear P86 P63 P128 -> P84 <> P112 -> P0 <> P123 -> collinear P66 P125 P27 -> collinear P86 P57 P35 -> P98 <> P36 -> collinear P124 P94 P51 -> collinear P65 P32 P16 -> collinear P49 P135 P60 -> collinear P124 P123 P22 -> P115 <> P50 -> P54 <> P85 -> collinear P128 P35 P63 -> collinear P104 P34 P97 -> collinear P126 P130 P137 -> collinear P39 P50 P108 -> P104 <> P34 -> P102 <> P23 -> collinear P64 P98 P36 -> collinear P102 P76 P23 -> P128 <> P63 -> P59 <> P9 -> collinear P59 P54 P85 -> collinear P129 P60 P111 -> collinear P12 P64 P77 -> P130 <> P126 -> collinear P106 P88 P117 -> collinear P138 P24 P28 -> P2 <> P33 -> collinear P47 P83 P105 -> collinear P83 P94 P105 -> collinear P67 P107 P91 -> collinear P87 P102 P23 -> collinear P8 P103 P26 -> collinear P75 P97 P52 -> collinear P31 P115 P50 -> collinear P32 P1 P18 -> collinear P71 P38 P81 -> collinear P96 P62 P17 -> collinear P102 P119 P23 -> collinear P102 P23 P67 -> collinear P90 P21 P37 -> P24 <> P28 -> collinear P95 P101 P119 -> collinear P111 P60 P63 -> collinear P65 P77 P64 -> collinear P1 P36 P98 -> P137 <> P134 -> collinear P89 P76 P53 -> collinear P37 P81 P71 -> collinear P10 P0 P123 -> P35 <> P86 -> P17 <> P96 -> collinear P49 P140 P68 -> collinear P78 P30 P45 -> P107 <> P95 -> P111 <> P60 -> P58 <> P16 -> P22 <> P124 -> collinear P6 P131 P103 -> P90 <> P37 -> P62 <> P29 -> collinear P84 P112 P41 -> collinear P53 P92 P74 -> collinear P58 P16 P9 -> collinear P135 P49 P104 -> collinear P122 P6 P93 -> collinear P87 P127 P13 -> P10 <> P44 -> collinear P25 P76 P89 -> collinear P51 P94 P140 -> collinear P96 P43 P3 -> P49 <> P135 -> collinear P30 P78 P28 -> P108 <> P39 -> P42 <> P38 -> P20 <> P121 -> collinear P33 P2 P26 -> P83 <> P105 -> P77 <> P64 -> collinear P4 P90 P37 -> collinear P72 P103 P131 -> collinear P79 P106 P73.
Proof.
intros.
Time Col_refl Tpoint Col.
Show Ltac Profile.
Time Qed.

End Test.
*)