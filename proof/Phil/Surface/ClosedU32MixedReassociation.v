From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32SiteTransport.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation child := traversalChild.
Local Abbreviation atSite site := (u32TransportResult (u32PlaceAt site)).
Local Abbreviation add := (TraverseBinary TraverseAdd).
Local Abbreviation sub := (TraverseBinary TraverseSubtract).

Local Definition calculation p op left right value :=
  {| traversalNumber := value; traversalAlias := None;
     traversalEvents := traversalEvents left ++ traversalEvents right ++
       [TraverseCalc p (child p LeftOperand) (child p RightOperand) op
          (traversalNumber left) (traversalNumber right) value] |}.

Local Lemma calculate env p op a b left right :
  traversalExpression env (child p LeftOperand) a = TraverseSuccess left ->
  traversalExpression env (child p RightOperand) b = TraverseSuccess right ->
  let x := traversalNumber left in let y := traversalNumber right in
  let value := traversalMath op x y in
  traversalExpression env p (TraverseBinary op a b) =
    if traversalInRange value then TraverseSuccess (calculation p op left right value)
    else TraverseFailure (TraverseOperationRange p op x y value).
Proof.
  intros Ha Hb. cbn [traversalExpression].
  rewrite Ha. cbn [traversalThen]. rewrite Hb. cbn [traversalThen].
  now destruct (traversalInRange (traversalMath op (traversalNumber left) (traversalNumber right))).
Qed.

(* Checked evaluation of two groupings of a + b - c with a fitting final
   value. The left grouping can overflow at its addition and the right
   grouping can underflow at its subtraction, even for the same operands.
   Successful evaluations retain each operand's events at its actual site. *)
Theorem u32_mixed_reassociation_fitting_exact env p ea eb ec ra rb rc :
  traversalExpression env (traversalStatement 0) ea = TraverseSuccess ra ->
  traversalExpression env (traversalStatement 0) eb = TraverseSuccess rb ->
  traversalExpression env (traversalStatement 0) ec = TraverseSuccess rc ->
  let a := traversalNumber ra in let b := traversalNumber rb in let c := traversalNumber rc in
  let total := a + b - c in
  traversalInRange total = true ->
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let left := calculation lp TraverseAdd
    (atSite (child lp LeftOperand) ra) (atSite (child lp RightOperand) rb) (a + b) in
  let right := calculation rp TraverseSubtract
    (atSite (child rp LeftOperand) rb) (atSite (child rp RightOperand) rc) (b - c) in
  traversalExpression env p (sub (add ea eb) ec) =
    (if traversalInRange (a + b) then
       TraverseSuccess (calculation p TraverseSubtract left (atSite rp rc) total)
     else TraverseFailure (TraverseOperationRange lp TraverseAdd a b (a + b))) /\
  traversalExpression env p (add ea (sub eb ec)) =
    (if traversalInRange (b - c) then
       TraverseSuccess (calculation p TraverseAdd (atSite lp ra) right total)
     else TraverseFailure (TraverseOperationRange rp TraverseSubtract b c (b - c))).
Proof.
  cbn zeta. intros Ha Hb Hc Htotal.
  assert (at_operand : forall e result,
    traversalExpression env (traversalStatement 0) e = TraverseSuccess result ->
    forall site, traversalExpression env site e = TraverseSuccess (atSite site result)).
  { intros e result He site. now rewrite (u32_expression_place_at env e site 0), He. }
  pose proof (at_operand _ _ Ha) as HA.
  pose proof (at_operand _ _ Hb) as HB.
  pose proof (at_operand _ _ Hc) as HC.
  set (lp := child p LeftOperand).
  set (rp := child p RightOperand).
  pose proof (calculate env lp TraverseAdd ea eb _ _
    (HA _) (HB _)) as Hleft.
  pose proof (calculate env rp TraverseSubtract eb ec _ _
    (HB _) (HC _)) as Hright.
  cbn [u32TransportResult traversalNumber traversalMath] in Hleft, Hright.
  split.
  - destruct (traversalInRange (traversalNumber ra + traversalNumber rb)).
    + rewrite (calculate env p TraverseSubtract _ _ _ _ Hleft (HC _)).
      cbn [calculation u32TransportResult traversalNumber traversalMath].
      now rewrite Htotal.
    + now apply traversal_left_refusal.
  - destruct (traversalInRange (traversalNumber rb - traversalNumber rc)).
    + rewrite (calculate env p TraverseAdd _ _ _ _ (HA _) Hright).
      cbn [calculation u32TransportResult traversalNumber traversalMath].
      replace (traversalNumber ra + (traversalNumber rb - traversalNumber rc))
        with (traversalNumber ra + traversalNumber rb - traversalNumber rc) by lia.
      now rewrite Htotal.
    + exact (traversal_right_refusal env p TraverseAdd ea (sub eb ec) _ _ (HA lp) Hright).
Qed.

Example u32_mixed_reassociation_can_refuse_both_groupings :
  let p := traversalStatement 0 in
  let a := TraverseNumber 4294967295 in
  let b := TraverseNumber 1 in
  let c := TraverseNumber 2 in
  traversalReconstruct [] 0 [] (sub (add a b) c) =
    TraverseFailure (TraverseOperationRange (child p LeftOperand) TraverseAdd
      4294967295 1 4294967296) /\
  traversalReconstruct [] 0 [] (add a (sub b c)) =
    TraverseFailure (TraverseOperationRange (child p RightOperand) TraverseSubtract
      1 2 (-1)).
Proof. split; reflexivity. Qed.

Example u32_mixed_reassociation_retains_the_binding_at_its_new_operand :
  let p := traversalStatement 1 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let b := {| traversalBinder := (0, 7)%nat;
              traversalRhs := traversalStatement 0;
              traversalRoot := NamedRoot "b"%string; traversalValue := 1 |} in
  traversalReconstruct [("b"%string, b)] 1 []
    (add (TraverseNumber 4294967295)
         (sub (TraverseName "b"%string) (TraverseNumber 1))) =
    TraverseSuccess
      [TraverseRead (child rp LeftOperand) "b"%string b;
       TraverseCalc rp (child rp LeftOperand) (child rp RightOperand) TraverseSubtract 1 1 0;
       TraverseCalc p lp rp TraverseAdd 4294967295 0 4294967295;
       TraverseReturn SyntheticRoot 4294967295].
Proof. reflexivity. Qed.

Print Assumptions u32_mixed_reassociation_fitting_exact.
