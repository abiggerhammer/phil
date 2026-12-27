From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement.
Import ListNotations.
Open Scope Z_scope.

Definition u32ProductOfDifference a b factor :=
  TraverseBinary TraverseMultiply (TraverseBinary TraverseSubtract a b) factor.

Definition u32DifferenceOfProducts a b factor :=
  TraverseBinary TraverseSubtract
    (TraverseBinary TraverseMultiply a factor)
    (TraverseBinary TraverseMultiply b factor).

Local Abbreviation child := traversalChild.

Local Lemma difference_product_range n :
  traversalInRange n = true <-> 0 <= n < 2 ^ 32.
Proof. unfold traversalInRange. now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. Qed.

(* Even a zero factor leaves the inner subtraction subject to its own
   range check. The factor's events follow the checked subtraction. *)
Theorem u32_product_of_difference_exact env p ea eb ef ra rb rf :
  let lp := child p LeftOperand in let rp := child p RightOperand in
  traversalExpression env (child lp LeftOperand) ea = TraverseSuccess ra ->
  traversalExpression env (child lp RightOperand) eb = TraverseSuccess rb ->
  traversalExpression env rp ef = TraverseSuccess rf ->
  let a := traversalNumber ra in let b := traversalNumber rb in
  let c := traversalNumber rf in let total := (a - b) * c in
  traversalInRange a = true -> traversalInRange b = true ->
  traversalInRange total = true ->
  traversalExpression env p (u32ProductOfDifference ea eb ef) =
    if b <=? a then
      TraverseSuccess
        {| traversalNumber := total; traversalAlias := None;
           traversalEvents :=
             (traversalEvents ra ++ traversalEvents rb ++
              [TraverseCalc lp (child lp LeftOperand) (child lp RightOperand)
                 TraverseSubtract a b (a - b)]) ++
             traversalEvents rf ++
             [TraverseCalc p lp rp TraverseMultiply (a - b) c total] |}
    else TraverseFailure (TraverseOperationRange lp TraverseSubtract a b (a - b)).
Proof.
  cbn zeta. intros Ea Eb Ef Ha Hb Htotal.
  apply difference_product_range in Ha, Hb.
  assert (Hr : traversalInRange (traversalNumber ra - traversalNumber rb) =
      (traversalNumber rb <=? traversalNumber ra)).
  { unfold traversalInRange.
    assert (Horder : (0 <=? traversalNumber ra - traversalNumber rb) =
        (traversalNumber rb <=? traversalNumber ra)).
    { apply eq_true_iff_eq. rewrite !Z.leb_le. lia. }
    assert ((traversalNumber ra - traversalNumber rb <? 2 ^ 32) = true)
      by (apply Z.ltb_lt; lia).
    now rewrite Horder, H, andb_true_r. }
  cbn [u32ProductOfDifference traversalExpression].
  rewrite Ea. cbn [traversalThen]. rewrite Eb.
  cbn [traversalThen traversalMath]. rewrite Hr.
  destruct (traversalNumber rb <=? traversalNumber ra); [|reflexivity].
  cbn [traversalThen decidePlainInteger andb]. rewrite Ef.
  cbn [traversalThen traversalNumber traversalEvents traversalMath].
  now rewrite Htotal.
Qed.

(* If the final difference fits, the left product bounds the right
   product. The repeated factor can produce distinct events at its two
   source sites, even though its numerical result is the same. *)
Theorem u32_difference_of_products_exact env p ea eb ef ra rb rfl rfr :
  let lp := child p LeftOperand in let rp := child p RightOperand in
  traversalExpression env (child lp LeftOperand) ea = TraverseSuccess ra ->
  traversalExpression env (child rp LeftOperand) eb = TraverseSuccess rb ->
  traversalExpression env (child lp RightOperand) ef = TraverseSuccess rfl ->
  traversalExpression env (child rp RightOperand) ef = TraverseSuccess rfr ->
  let a := traversalNumber ra in let b := traversalNumber rb in
  let c := traversalNumber rfl in let total := (a - b) * c in
  traversalNumber rfr = c ->
  traversalInRange a = true -> traversalInRange b = true ->
  traversalInRange c = true -> traversalInRange total = true ->
  traversalExpression env p (u32DifferenceOfProducts ea eb ef) =
    if a * c <? 2 ^ 32 then
      TraverseSuccess
        {| traversalNumber := total; traversalAlias := None;
           traversalEvents :=
             (traversalEvents ra ++ traversalEvents rfl ++
              [TraverseCalc lp (child lp LeftOperand) (child lp RightOperand)
                 TraverseMultiply a c (a * c)]) ++
             (traversalEvents rb ++ traversalEvents rfr ++
              [TraverseCalc rp (child rp LeftOperand) (child rp RightOperand)
                 TraverseMultiply b c (b * c)]) ++
             [TraverseCalc p lp rp TraverseSubtract (a * c) (b * c) total] |}
    else TraverseFailure (TraverseOperationRange lp TraverseMultiply a c (a * c)).
Proof.
  cbn zeta. intros Ea Eb Efl Efr Hsame Ha Hb Hc Htotal.
  set (a := traversalNumber ra) in *.
  set (b := traversalNumber rb) in *.
  set (c := traversalNumber rfl) in *.
  apply difference_product_range in Ha, Hb, Hc.
  pose proof (proj1 (difference_product_range _) Htotal) as Hbounded.
  assert (Hleft : traversalInRange (a * c) = (a * c <? 2 ^ 32)).
  { unfold traversalInRange.
    assert ((0 <=? a * c) = true) by (apply Z.leb_le; nia).
    now rewrite H. }
  cbn [u32DifferenceOfProducts traversalExpression].
  rewrite Ea, Eb. cbn [traversalThen]. rewrite Efl.
  cbn [traversalThen traversalMath]. fold a c. rewrite Hleft.
  destruct (a * c <? 2 ^ 32) eqn:Hcheck; [|reflexivity].
  apply Z.ltb_lt in Hcheck.
  assert (Hright : traversalInRange (b * c) = true)
    by (apply difference_product_range; nia).
  cbn [traversalThen decidePlainInteger andb]. rewrite Efr.
  cbn [traversalThen traversalMath]. fold b. rewrite Hsame, Hright.
  cbn [traversalThen traversalNumber traversalEvents traversalMath decidePlainInteger andb].
  fold a b c.
  replace (a * c - b * c) with ((a - b) * c) by ring.
  now rewrite Htotal.
Qed.

(* A negative subtraction times zero is the reverse failure direction
   from expansion overflow. The expanded form keeps both reads of the
   very same binding at distinct operand sites. *)
Example u32_zero_factor_does_not_rescue_checked_subtraction :
  let zero := {| traversalBinder := (0, 7)%nat;
                 traversalRhs := traversalStatement 0;
                 traversalRoot := NamedRoot "zero"; traversalValue := 0 |} in
  let env := [("zero"%string, zero)] in
  let p := traversalStatement 1 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let a := TraverseNumber 0 in let b := TraverseNumber 1 in
  let factor := TraverseName "zero" in
  traversalReconstruct env 1 [] (u32ProductOfDifference a b factor) =
    TraverseFailure (TraverseOperationRange lp TraverseSubtract 0 1 (-1)) /\
  traversalReconstruct env 1 [] (u32DifferenceOfProducts a b factor) =
    TraverseSuccess
      [TraverseRead (child lp RightOperand) "zero" zero;
       TraverseCalc lp (child lp LeftOperand) (child lp RightOperand)
         TraverseMultiply 0 0 0;
       TraverseRead (child rp RightOperand) "zero" zero;
       TraverseCalc rp (child rp LeftOperand) (child rp RightOperand)
         TraverseMultiply 1 0 0;
       TraverseCalc p lp rp TraverseSubtract 0 0 0;
       TraverseReturn SyntheticRoot 0].
Proof. split; reflexivity. Qed.

Example u32_equal_products_do_not_rescue_checked_multiplication :
  let p := traversalStatement 0 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let max := TraverseNumber 4294967295 in let two := TraverseNumber 2 in
  traversalLower traversalEmpty 0 [] [] (u32ProductOfDifference max max two) =
    TraverseSuccess
      [TraverseCalc lp (child lp LeftOperand) (child lp RightOperand)
         TraverseSubtract 4294967295 4294967295 0;
       TraverseCalc p lp rp TraverseMultiply 0 2 0;
       TraverseReturn SyntheticRoot 0] /\
  traversalLower traversalEmpty 0 [] [] (u32DifferenceOfProducts max max two) =
    TraverseFailure (TraverseOperationRange lp TraverseMultiply
      4294967295 2 8589934590).
Proof. split; reflexivity. Qed.
