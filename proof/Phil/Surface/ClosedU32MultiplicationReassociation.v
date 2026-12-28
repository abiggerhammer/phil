From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32SiteTransport.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation child := traversalChild.
Local Abbreviation product := (TraverseBinary TraverseMultiply).

Local Definition productResult p left right :=
  let a := traversalNumber left in
  let b := traversalNumber right in
  {| traversalNumber := a * b;
     traversalAlias := None;
     traversalEvents := traversalEvents left ++ traversalEvents right ++
       [TraverseCalc p (child p LeftOperand) (child p RightOperand)
          TraverseMultiply a b (a * b)] |}.

Local Lemma checked_product env p a b left right :
  traversalExpression env (child p LeftOperand) a = TraverseSuccess left ->
  traversalExpression env (child p RightOperand) b = TraverseSuccess right ->
  traversalExpression env p (product a b) =
    if traversalInRange (traversalNumber left * traversalNumber right) then
      TraverseSuccess (productResult p left right)
    else TraverseFailure (TraverseOperationRange p TraverseMultiply
      (traversalNumber left) (traversalNumber right)
      (traversalNumber left * traversalNumber right)).
Proof.
  intros Ha Hb. cbn [traversalExpression].
  rewrite Ha. cbn [traversalThen]. rewrite Hb.
  cbn [traversalThen traversalMath].
  now destruct (traversalInRange (traversalNumber left * traversalNumber right)).
Qed.

(* If the common final product fits, each association still checks its
   own inner multiplication. Successful operands retain their binding
   identities and are placed at the actual operand paths for that tree. *)
Theorem u32_multiplication_reassociation_exact env p ea eb ec ra rb rc :
  traversalExpression env (traversalStatement 0) ea = TraverseSuccess ra ->
  traversalExpression env (traversalStatement 0) eb = TraverseSuccess rb ->
  traversalExpression env (traversalStatement 0) ec = TraverseSuccess rc ->
  let a := traversalNumber ra in let b := traversalNumber rb in
  let c := traversalNumber rc in
  traversalInRange (a * b * c) = true ->
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let atSite := fun site => u32TransportResult (u32PlaceAt site) in
  traversalExpression env p (product (product ea eb) ec) =
    (if traversalInRange (a * b) then
       TraverseSuccess (productResult p
         (productResult lp (atSite (child lp LeftOperand) ra)
           (atSite (child lp RightOperand) rb)) (atSite rp rc))
     else TraverseFailure (TraverseOperationRange lp TraverseMultiply a b (a * b))) /\
  traversalExpression env p (product ea (product eb ec)) =
    (if traversalInRange (b * c) then
       TraverseSuccess (productResult p (atSite lp ra)
         (productResult rp (atSite (child rp LeftOperand) rb)
           (atSite (child rp RightOperand) rc)))
     else TraverseFailure (TraverseOperationRange rp TraverseMultiply b c (b * c))).
Proof.
  cbn zeta. intros Ha Hb Hc Htotal.
  assert (HA : forall site, traversalExpression env site ea =
      TraverseSuccess (u32TransportResult (u32PlaceAt site) ra)).
  { intro site. now rewrite (u32_expression_place_at env ea site 0), Ha. }
  assert (HB : forall site, traversalExpression env site eb =
      TraverseSuccess (u32TransportResult (u32PlaceAt site) rb)).
  { intro site. now rewrite (u32_expression_place_at env eb site 0), Hb. }
  assert (HC : forall site, traversalExpression env site ec =
      TraverseSuccess (u32TransportResult (u32PlaceAt site) rc)).
  { intro site. now rewrite (u32_expression_place_at env ec site 0), Hc. }
  pose proof (fun site => checked_product env site ea eb _ _
    (HA (child site LeftOperand)) (HB (child site RightOperand))) as Hab.
  pose proof (fun site => checked_product env site eb ec _ _
    (HB (child site LeftOperand)) (HC (child site RightOperand))) as Hbc.
  cbn [u32TransportResult traversalNumber] in Hab, Hbc.
  set (lp := child p LeftOperand).
  set (rp := child p RightOperand).
  split.
  - destruct (traversalInRange (traversalNumber ra * traversalNumber rb)) eqn:Hpair.
    + specialize (Hab lp).
      rewrite (checked_product env p (product ea eb) ec _ _ Hab (HC rp)).
      cbn [productResult u32TransportResult traversalNumber]. now rewrite Htotal.
    + apply traversal_left_refusal. exact (Hab lp).
  - destruct (traversalInRange (traversalNumber rb * traversalNumber rc)) eqn:Hpair.
    + specialize (Hbc rp).
      rewrite (checked_product env p ea (product eb ec) _ _ (HA lp) Hbc).
      cbn [productResult u32TransportResult traversalNumber].
      now rewrite Z.mul_assoc, Htotal.
    + eapply traversal_right_refusal; [apply HA|].
      exact (Hbc rp).
Qed.

(* An out-of-range pair with an in-range total requires a zero outside
   that pair. In particular, both associations cannot refuse a fitting
   product solely because of their inner multiplications. *)
Theorem u32_fitting_product_refusal_requires_zero a b c :
  0 <= a -> 0 <= b -> 0 <= c ->
  traversalInRange (a * b * c) = true ->
  (traversalInRange (a * b) = false ->
     c = 0 /\ traversalInRange (b * c) = true) /\
  (traversalInRange (b * c) = false ->
     a = 0 /\ traversalInRange (a * b) = true).
Proof.
  intros Ha Hb Hc Htotal.
  unfold traversalInRange in *.
  apply andb_true_iff in Htotal as [_ Htotal]. apply Z.ltb_lt in Htotal.
  assert (Hab : (0 <=? a * b) = true) by (apply Z.leb_le; nia).
  assert (Hbc : (0 <=? b * c) = true) by (apply Z.leb_le; nia).
  rewrite Hab, Hbc. cbn [andb].
  split; intros Hpair; apply Z.ltb_ge in Hpair.
  - assert (c = 0) by nia. subst c. now rewrite Z.mul_0_r.
  - assert (a = 0) by nia. subst a. now rewrite Z.mul_0_l.
Qed.

Open Scope string_scope.

Example u32_zero_binding_does_not_rescue_overflowing_pair :
  let decl := {| traversalName := "zero"; traversalTokenStart := 7;
                 traversalExpressionRhs := TraverseNumber 0 |} in
  let zero := {| traversalBinder := (0, 7)%nat;
                 traversalRhs := traversalStatement 0;
                 traversalRoot := NamedRoot "zero"; traversalValue := 0 |} in
  let p := traversalStatement 1 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let max := TraverseNumber 4294967295 in let two := TraverseNumber 2 in
  let factor := TraverseGroup (TraverseName "zero") in
  traversalReconstruct [] 0 [decl] (product (product max two) factor) =
    TraverseFailure (TraverseOperationRange lp TraverseMultiply
      4294967295 2 8589934590) /\
  traversalLower traversalEmpty 0 [] [decl] (product max (product two factor)) =
    TraverseSuccess
      [TraverseBind "zero" zero None;
       TraverseRead (child (child rp RightOperand) ThroughGroup) "zero" zero;
       TraverseCalc rp (child rp LeftOperand) (child rp RightOperand)
         TraverseMultiply 2 0 0;
       TraverseCalc p lp rp TraverseMultiply 4294967295 0 0;
       TraverseReturn SyntheticRoot 0].
Proof. split; reflexivity. Qed.

Example u32_zero_left_does_not_rescue_overflowing_right_pair :
  let p := traversalStatement 0 in
  let zero := TraverseNumber 0 in let max := TraverseNumber 4294967295 in
  let two := TraverseNumber 2 in
  traversalLower traversalEmpty 0 [] [] (product zero (product max two)) =
    TraverseFailure (TraverseOperationRange (child p RightOperand)
      TraverseMultiply 4294967295 2 8589934590).
Proof. reflexivity. Qed.

Print Assumptions u32_multiplication_reassociation_exact.
Print Assumptions u32_fitting_product_refusal_requires_zero.
