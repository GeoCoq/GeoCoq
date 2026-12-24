Require Export GeoCoq.Elements.OriginalProofs.lemma_equalanglesreflexive.
Require Export GeoCoq.Elements.OriginalProofs.lemma_angleorderrespectscongruence.
Require Export GeoCoq.Elements.OriginalProofs.lemma_crossbar.
Require Import GeoCoq.Elements.OriginalProofs.euclidean_diffs.

Section Euclid.

Context {EN : euclidean_neutral}
        {Ax : euclidean_neutral_ruler_compass EN}.

Lemma lemma_angleordertransitive : 
   forall A B C D E F P Q R, 
   LtA A B C D E F -> LtA D E F P Q R ->
   LtA A B C P Q R.
Proof.
intros A B C D E F P Q R H H0.
let Tf:=fresh in
assert (Tf:exists U V W, (BetS U W V /\ Out Q P U /\ Out Q R V /\ CongA D E F P Q W)) by (conclude_def LtA );destruct Tf as [U[V[W]]];spliter.
let Tf:=fresh in
assert_diffs.
assert (Tf:exists G, (Out E D G /\ Cong E G Q U)) by (conclude lemma_layoff);destruct Tf as [G];spliter.
let Tf:=fresh in
assert (Tf:exists J, (Out E F J /\ Cong E J Q W)) by (conclude lemma_layoff);destruct Tf as [J];spliter.
assert (nCol D E F) by (conclude lemma_equalanglesNC).
assert (CongA D E F D E F) by (conclude lemma_equalanglesreflexive).
assert (CongA D E F G E J) by (conclude lemma_equalangleshelper).
assert (CongA G E J P Q W) by (conclude lemma_equalanglestransitive).
assert (Out Q W W) by (conclude lemma_ray4).
assert (CongA G E J U Q W) by (conclude lemma_equalangleshelper).
assert (nCol G E J) by (conclude lemma_equalanglesNC).
assert (nCol U Q W) by (conclude lemma_equalanglesNC).
assert (Triangle G E J) by (conclude_def Triangle ).
assert (Triangle U Q W) by (conclude_def Triangle ).
assert (Cong G J U W) by (conclude proposition_04).
assert (CongA D E F U Q W) by (conclude lemma_equalangleshelper).
assert (CongA D E F U Q W) by (conclude lemma_equalangleshelper).
assert (LtA A B C U Q W) by (conclude lemma_angleorderrespectscongruence).
rename_H H;
let Tf:=fresh in
assert (Tf:exists H S T, (BetS S H T /\ Out Q U S /\ Out Q W T /\ CongA A B C U Q H)) by (conclude_def LtA );destruct Tf as [H[S[T]]];spliter.
assert (Out Q U P) by (conclude lemma_ray5).
assert_diffs.
assert (Out Q H H) by (conclude lemma_ray4).
assert (CongA A B C P Q H) by (conclude lemma_equalangleshelper).
assert (CongA D E F P Q T) by (conclude lemma_equalangleshelper).
assert (nCol P Q T) by (conclude lemma_equalanglesNC).
assert (Triangle P Q T) by (conclude_def Triangle ).
assert (Out Q T W) by (conclude lemma_ray5).
assert (~ Col S Q T).
 {
 intro.
 assert (Col Q U S) by (conclude lemma_rayimpliescollinear).
 assert (Col Q P U) by (conclude lemma_rayimpliescollinear).
 assert (Col P Q T) by ColR.
 contradict.
 }
assert (Triangle S Q T) by (conclude_def Triangle ).
assert (Out Q S U) by (conclude lemma_ray5).
let Tf:=fresh in
assert (Tf:exists K, (Out Q H K /\ BetS U K W)) by (conclude lemma_crossbar);destruct Tf as [K];spliter.
assert (BetS U K V) by (conclude lemma_3_6b).
assert (Out Q P P) by (conclude lemma_ray4).
assert (CongA A B C P Q K) by (conclude lemma_equalangleshelper).
assert (LtA A B C P Q R) by (conclude_def LtA ).
close.
Qed.

End Euclid.


