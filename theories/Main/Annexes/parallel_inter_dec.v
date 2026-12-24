Require Export GeoCoq.Main.Tarski_dev.Ch12_parallel_inter_dec.

(** Results about parallelism in Euclidean geometry that are not in chapter 12
    of SST. *)

Section T12.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma par_dec : forall A B C D, parallel A B C D \/ ~ parallel A B C D.
Proof. exact (par_trans__par_dec par_trans). Qed.

Lemma par_not_par : forall A B C D P Q,
  parallel A B C D -> ~ parallel A B P Q -> ~ parallel C D P Q.
Proof.
intros A B C D P Q HP HNP HP'.
apply HNP, (par_trans A B C D P Q); [exact HP|exact HP'].
Qed.

Lemma cop_par__inter : forall A B C D P Q,
  parallel A B C D -> ~ parallel A B P Q -> Coplanar C D P Q ->
  exists Y, collinear P Q Y /\ collinear C D Y.
Proof.
intros A B C D P Q HP HNP HCop.
destruct (cop_npar__inter_exists C D P Q HCop) as [Y [HY1 HY2]];
[intro HP'; apply HNP, (par_trans A B C D P Q); assumption|].
exists Y; split; Col.
Qed.

Lemma cop2_npar__inter : forall A B A' B' X Y,
  Coplanar A B X Y -> Coplanar A' B' X Y -> ~ parallel A B A' B' ->
  exists P, collinear P X Y /\ (collinear P A B \/ collinear P A' B').
Proof.
intros A B A' B' X Y HCop1 HCop2 HNP.
destruct (par_dec A B X Y) as [HP|HNP'].
- assert (HNP' : ~ parallel A' B' X Y)
    by (intro HP'; apply HNP, (par_trans A B X Y A' B'); [exact HP|Par]).
  destruct (cop_npar__inter_exists A' B' X Y HCop2 HNP') as [P [HP1 HP2]].
  exists P; split; [Col|right; Col].
- destruct (cop_npar__inter_exists A B X Y HCop1 HNP') as [P [HP1 HP2]].
  exists P; split; [Col|left; Col].
Qed.

Lemma not_par_one_not_par : forall A B A' B' X Y,
  ~ parallel A B A' B' -> ~ parallel A B X Y \/ ~ parallel A' B' X Y.
Proof.
intros A B A' B' X Y HNP.
destruct (par_dec A B X Y) as [HP|HNP']; [right|left; exact HNP'].
intro HP'; apply HNP, (par_trans A B X Y A' B'); [exact HP|Par].
Qed.

Lemma col_par_par_col : forall A B C A' B' C',
  collinear A B C -> parallel A B A' B' -> parallel B C B' C' ->
  collinear A' B' C'.
Proof.
intros A B C A' B' C' HC HP1 HP2.
destruct (par_distinct A B A' B' HP1) as [HAB HA'B'].
destruct (par_distinct B C B' C' HP2) as [HBC HB'C'].
assert (HP3 : parallel A' B' B' C').
  {
  apply (par_trans _ _ A B); [Par|].
  apply (par_trans _ _ B C); [apply col_par; assumption|exact HP2].
  }
destruct HP3 as [[_ HNI]|[_ [_ [HC' _]]]]; [|exact HC'].
exfalso; apply HNI; exists B'; split; Col.
Qed.

Lemma cop_par_perp__perp : forall A B C D P Q,
  parallel A B C D -> perpendicular A B P Q -> Coplanar C D P Q ->
  perpendicular C D P Q.
Proof.
intros A B C D P Q HPar1 HPerp1 HCop1.
destruct HPar1 as [HParS|[HAB [HCD [HC1 HC2]]]]; [|apply (perp_col2 A B); ColR].
assert (HPar1 : parallel A B C D) by Par.
assert (HX : exists X, Inter A B P Q X); [|destruct HX as [X HX]].
  {
  assert (HNCD : ~ collinear A B P \/ ~ collinear A B Q)
    by (exact (perp_not_col2 A B P Q HPerp1)).
  destruct HNCD as [HNC|HNC];
  destruct HPerp1 as [X [HAB [HPQ [HC1 [HC2 _]]]]]; exists X.
  - split; [exact HPQ|split; [|split; Col]].
    exists P; split; Col.
  - split; [exact HPQ|split; [|split; Col]].
    exists Q; split; Col.
  }
assert (HY : exists Y, Inter C D P Q Y)
  by (apply (l12_16 A B C D P Q X HPar1); [Cop|exact HX]).
destruct HY as [Y HY].
assert (HXY : X <> Y).
  {
  intro HE; treat_equalities.
  destruct HX as [_ [_ [HC1 _]]].
  destruct HY as [_ [_ [HC2 _]]].
  apply (par_not_col A B C D X HParS); Col.
  }
assert (HE : exists E, E <> X /\ collinear A B E).
  {
  destruct (eq_dec_points A X) as [HAX|HAX]; [|exists A; Col].
  destruct (eq_dec_points B X) as [HBX|HBX]; [|exists B; Col].
  exfalso; treat_equalities; assert_diffs; auto.
  }
destruct HE as [E [HEX HABE]].
destruct (ex_perp_cop X Y C E HXY) as [F [HPerp2 HCop2]].
assert (HPar2 : parallel A B C F).
  {
  assert (HCop3: Coplanar A B C X) by (destruct HX as [_ [_ [HC _]]]; Cop).
  assert (HCop4: Coplanar A B C Y).
    {
    destruct HY as [_ [_ [HC _]]].
    apply (col_cop__cop A B C D); Cop.
    assert_diffs; auto.
    }
  destruct (par_strict_not_cols A B C D HParS) as [HNC1 [HNC2 [HNC3 HNC4]]].
  assert (HCop5 : Coplanar X Y A C)
    by (apply (coplanar_pseudo_trans X Y A C A B C); Col; Cop).
  assert (HCop6 : Coplanar X Y B C)
    by (apply (coplanar_pseudo_trans X Y B C A B C); Col; Cop).
  assert (HCop7 : Coplanar X Y A F).
    {
    cut (Coplanar F Y X A); [Cop|].
    apply (col_cop__cop F Y X E A); [Cop|auto|].
    destruct HX as [_ [_ [HC _]]]; ColR.
    }
  assert (HCop8 : Coplanar X Y B F).
    {
    cut (Coplanar F Y X B); [Cop|].
    apply (col_cop__cop F Y X E B); [Cop|auto|].
    destruct HX as [_ [_ [HC _]]]; ColR.
    }
  apply (l12_9 A B C F X Y); Perp; Cop.
  destruct HX as [_ [_ [_ HC1]]].
  destruct HY as [_ [_ [_ HC2]]].
  apply (perp_col4 A B P Q);
  [assert_diffs; auto|assert_diffs; auto|Col..|Perp].
  }
assert (HC : collinear C C D /\ collinear F C D)
  by (apply (parallel_uniqueness A B C D C F C); Col).
destruct HX as [_ [_ [HC1 HC2]]].
destruct HY as [_ [_ [HC3 HC4]]].
destruct HC as [_ HC5].
apply (perp_col4 C F X Y);
[assert_diffs; auto|assert_diffs; auto|Col|Col|ColR|ColR|Perp].
Qed.

Lemma cop4_par_perp2__par : forall A B C D E F G H,
  parallel A B C D -> perpendicular A B E F -> perpendicular C D G H ->
  Coplanar A B E G -> Coplanar A B E H ->
  Coplanar A B F G -> Coplanar A B F H ->
  parallel E F G H.
Proof.
apply par_perp_perp_implies_par_perp_2_par.
intros A B C D P Q HP HPerp HCop; apply (cop_par_perp__perp A B); assumption.
Qed.

Lemma CongA_OS_ParTS__Bet : forall A B C a b,
  congruentAngles a A B b B C -> sameSide A B a b -> parallel A a B b ->
  oppositeSides b B A C ->
  betweenNonStrict A B C.
Proof.
intros A B C a b HC1 HOS HP HTS.
elim (eq_dec_points B C); [intro; treat_equalities; Between|intro HBC].
assert (HNC1 : ~ collinear a A B) by (apply one_side_not_col123 in HOS; Col).
assert (HNC2 : ~ collinear b B C)
  by (intro HF; apply HNC1, col_conga_col with b B C; CongA).
apply (par_not_col_strict _ _ _ _ B) in HP; Col.
destruct (point_construction_different A B) as [C' [HC' HBC']].
assert (HC2 : congruentAngles a A B b B C').
  {
  apply conga_trans with a A C'.
  - apply out2__conga; [apply out_trivial; assert_diffs; auto|].
    assert_diffs; repeat (split; Between).
  - apply l12_22_a; [assert_diffs; repeat (split; Between)| |Par].
    apply col2_os__os with A B; Col; assert_diffs; auto.
  }
assert (HC3 : congruentAngles b B C b B C')
  by (apply conga_trans with a A B; CongA).
apply conga_os__out in HC3.
- apply between_symmetry, (bet_out__bet C' C A B); [|apply l6_6]; Between.
- apply l9_8_1 with A; [Side|split].
  + cut (~ collinear b B C'); [Col|apply ncol_conga_ncol with a A B; Col].
  + split; [apply (par_not_col _ _ _ _ A) in HP; Col|].
    exists B; split; [Col|Between].
Qed.

End T12.

Section T12_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(* Unused in GeoCoq. *)
Lemma not_par_strict_inter_exists : forall A1 B1 A2 B2,
  ~ parallelNonReflexive A1 B1 A2 B2 ->
  exists X, collinear X A1 B1 /\ collinear X A2 B2.
Proof. intros A1 B1 A2 B2; apply cop_npars__inter_exists, all_coplanar. Qed.

Lemma not_par_inter_exists : forall A1 B1 A2 B2,
  ~ parallel A1 B1 A2 B2 -> exists X, collinear X A1 B1 /\ collinear X A2 B2.
Proof. intros A1 B1 A2 B2; apply cop_npar__inter_exists, all_coplanar. Qed.

(* Unused in GeoCoq. *)
Lemma l12_16_2D : forall A1 A2 B1 B2 C1 C2 X,
  parallel A1 A2 B1 B2 -> Inter A1 A2 C1 C2 X ->
  exists Y, Inter B1 B2 C1 C2 Y.
Proof.
intros A1 A2 B1 B2 C1 C2 X HP HI.
apply (l12_16 A1 A2 B1 B2 C1 C2 X HP (all_coplanar B1 B2 C1 C2) HI).
Qed.

(* Unused in GeoCoq. *)
Lemma par_inter : forall A B C D P Q,
  parallel A B C D -> ~ parallel A B P Q ->
  exists Y, collinear P Q Y /\ collinear C D Y.
Proof.
intros A B C D P Q HP HNP.
apply (cop_par__inter A B C D P Q HP HNP (all_coplanar C D P Q)).
Qed.

Lemma not_par_inter : forall A B A' B' X Y,
  ~ parallel A B A' B' ->
  exists P, collinear P X Y /\ (collinear P A B \/ collinear P A' B').
Proof.
intros A B A' B' X Y HNP.
apply (cop2_npar__inter A B A' B' X Y);
[apply all_coplanar|apply all_coplanar|exact HNP].
Qed.

Lemma par_perp__perp : forall A B C D P Q,
  parallel A B C D -> perpendicular A B P Q -> perpendicular C D P Q.
Proof.
intros A B C D P Q HP HPerp.
apply (cop_par_perp__perp A B C D P Q HP HPerp (all_coplanar C D P Q)).
Qed.

Lemma par_perp2__par : forall A B C D E F G H,
  parallel A B C D -> perpendicular A B E F -> perpendicular C D G H ->
  parallel E F G H.
Proof.
intros A B C D E F G H HP HPerp1 HPerp2.
apply (cop4_par_perp2__par A B C D);
[exact HP|exact HPerp1|exact HPerp2|apply all_coplanar..].
Qed.

End T12_2D.