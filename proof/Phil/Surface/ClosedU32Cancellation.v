From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation child := traversalChild.

(* The outer operand may fail, or it may restore the original value using
   a different source occurrence. In either case it is reached only after
   the inner range check. Successful cancellation still emits both
   calculation events and all three operand traces in source order. *)
Theorem u32_checked_restoration_exact env p inner outer x y undo rx ry :
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let ll := child lp LeftOperand in let lr := child lp RightOperand in
  let a := traversalNumber rx in let b := traversalNumber ry in
  let mid := traversalMath inner a b in
  traversalExpression env ll x = TraverseSuccess rx ->
  traversalExpression env lr y = TraverseSuccess ry ->
  traversalInRange a = true ->
  (forall ru, traversalExpression env rp undo = TraverseSuccess ru ->
    traversalMath outer mid (traversalNumber ru) = a) ->
  traversalExpression env p (TraverseBinary outer (TraverseBinary inner x y) undo) =
    if traversalInRange mid then
      traversalThen (traversalExpression env rp undo) (fun ru =>
        TraverseSuccess
          {| traversalNumber := a; traversalAlias := None;
             traversalEvents :=
               (traversalEvents rx ++ traversalEvents ry ++
                [TraverseCalc lp ll lr inner a b mid]) ++ traversalEvents ru ++
               [TraverseCalc p lp rp outer mid (traversalNumber ru) a] |})
    else TraverseFailure (TraverseOperationRange lp inner a b mid).
Proof.
  cbn zeta. intros Hx Hy Ha Hundo.
  cbn [traversalExpression].
  rewrite Hx. cbn [traversalThen]. rewrite Hy.
  cbn [traversalThen]. destruct (traversalInRange (traversalMath inner
    (traversalNumber rx) (traversalNumber ry))); [|reflexivity].
  cbn [decidePlainInteger andb traversalThen].
  destruct (traversalExpression env (child p RightOperand) undo) as [ru|err];
    [|reflexivity].
  cbn [traversalThen traversalNumber traversalEvents].
  now rewrite (Hundo ru eq_refl), Ha.
Qed.

(* For U32 operands with equal-valued compensation, the two orderings
   have different success conditions. The final value fits in both. *)
Theorem u32_add_subtract_cancellation_boundary env p x y undo rx ry ru :
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let a := traversalNumber rx in let b := traversalNumber ry in
  traversalExpression env (child lp LeftOperand) x = TraverseSuccess rx ->
  traversalExpression env (child lp RightOperand) y = TraverseSuccess ry ->
  traversalExpression env rp undo = TraverseSuccess ru ->
  traversalNumber ru = b ->
  traversalInRange a = true -> traversalInRange b = true ->
  let result := traversalExpression env p
    (TraverseBinary TraverseSubtract (TraverseBinary TraverseAdd x y) undo) in
  if a + b <? 2 ^ 32
  then exists r, result = TraverseSuccess r /\ traversalNumber r = a
  else result = TraverseFailure (TraverseOperationRange lp TraverseAdd a b (a + b)).
Proof.
  cbn zeta. intros Hx Hy Hu Heq Ha Hb.
  rewrite (u32_checked_restoration_exact _ _ _ _ _ _ _ _ _ Hx Hy Ha).
  2: { intros r Hr. rewrite Hu in Hr. injection Hr as <-.
       cbn [traversalMath]. lia. }
  assert (Hnonnegative : (0 <=? traversalNumber rx + traversalNumber ry) = true).
  { unfold traversalInRange in Ha, Hb.
    apply andb_true_iff in Ha, Hb. destruct Ha as [Ha _], Hb as [Hb _].
    apply Z.leb_le in Ha, Hb. apply Z.leb_le. lia. }
  cbn [traversalMath]. unfold traversalInRange.
  rewrite Hnonnegative. cbn [andb].
  destruct (traversalNumber rx + traversalNumber ry <? 2 ^ 32);
    [rewrite Hu; eexists; split; reflexivity|reflexivity].
Qed.

Theorem u32_subtract_add_cancellation_boundary env p x y undo rx ry ru :
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let a := traversalNumber rx in let b := traversalNumber ry in
  traversalExpression env (child lp LeftOperand) x = TraverseSuccess rx ->
  traversalExpression env (child lp RightOperand) y = TraverseSuccess ry ->
  traversalExpression env rp undo = TraverseSuccess ru ->
  traversalNumber ru = b ->
  traversalInRange a = true -> traversalInRange b = true ->
  let result := traversalExpression env p
    (TraverseBinary TraverseAdd (TraverseBinary TraverseSubtract x y) undo) in
  if b <=? a
  then exists r, result = TraverseSuccess r /\ traversalNumber r = a
  else result = TraverseFailure (TraverseOperationRange lp TraverseSubtract a b (a - b)).
Proof.
  cbn zeta. intros Hx Hy Hu Heq Ha Hb.
  rewrite (u32_checked_restoration_exact _ _ _ _ _ _ _ _ _ Hx Hy Ha).
  2: { intros r Hr. rewrite Hu in Hr. injection Hr as <-.
       cbn [traversalMath]. lia. }
  assert (Hrange : traversalInRange (traversalNumber rx - traversalNumber ry) =
      (traversalNumber ry <=? traversalNumber rx)).
  { unfold traversalInRange in *.
    apply andb_true_iff in Ha, Hb. destruct Ha as [_ Ha], Hb as [Hb _].
    apply Z.ltb_lt in Ha. apply Z.leb_le in Hb.
    assert (Hupper : (traversalNumber rx - traversalNumber ry <? 2 ^ 32) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hupper, andb_true_r. apply eq_true_iff_eq.
    rewrite !Z.leb_le. lia. }
  cbn [traversalMath]. rewrite Hrange.
  destruct (traversalNumber ry <=? traversalNumber rx);
    [rewrite Hu; eexists; split; reflexivity|reflexivity].
Qed.

Example u32_cancellation_checks_underflow_before_missing_compensation :
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd
      (TraverseBinary TraverseSubtract (TraverseNumber 0) (TraverseNumber 1))
      (TraverseName "missing"%string)) =
  TraverseFailure (TraverseOperationRange (0%nat, [LeftOperand])
    TraverseSubtract 0 1 (-1)) /\
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd
      (TraverseBinary TraverseSubtract (TraverseNumber 1) (TraverseNumber 1))
      (TraverseName "missing"%string)) =
  TraverseFailure (TraverseUnbound (0%nat, [RightOperand]) "missing"%string).
Proof. split; reflexivity. Qed.

Example u32_cancellation_distinguishes_equal_compensation_bindings :
  let x := traversalDecl "x"%string 5 (TraverseNumber 1) in
  let y := traversalDecl "y"%string 9 (TraverseNumber 1) in
  let literal := {| traversalNumber := 1; traversalAlias := None;
                    traversalEvents := [] |} in
  let bx := traversalBindingOf 0 x literal in
  let compensation := traversalBindingOf 1 y literal in
  let p := traversalStatement 2 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let ll := child lp LeftOperand in let lr := child lp RightOperand in
  traversalReconstruct [] 0 [x; y]
    (TraverseBinary TraverseSubtract
      (TraverseBinary TraverseAdd (TraverseNumber 4294967294) (TraverseName "x"%string))
      (TraverseName "y"%string)) =
  TraverseSuccess
    [TraverseBind "x"%string bx None; TraverseBind "y"%string compensation None;
     TraverseRead lr "x"%string bx;
     TraverseCalc lp ll lr TraverseAdd 4294967294 1 4294967295;
     TraverseRead rp "y"%string compensation;
     TraverseCalc p lp rp TraverseSubtract 4294967295 1 4294967294;
     TraverseReturn SyntheticRoot 4294967294].
Proof. reflexivity. Qed.
