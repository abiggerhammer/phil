From Stdlib Require Import Lists.List ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement.
Import ListNotations.
Open Scope Z_scope.

Definition u32SubtractDifference a b c :=
  TraverseBinary TraverseSubtract (TraverseNumber a)
    (TraverseBinary TraverseSubtract (TraverseNumber b) (TraverseNumber c)).

Definition u32SubtractThenAdd a b c :=
  TraverseBinary TraverseAdd
    (TraverseBinary TraverseSubtract (TraverseNumber a) (TraverseNumber b))
    (TraverseNumber c).

Local Lemma range_bounds n :
  traversalInRange n = true <-> 0 <= n < 2 ^ 32.
Proof. unfold traversalInRange. now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. Qed.

(* Once the right-hand difference is admitted and the final difference
   fits, checking a-b is the additional condition for moving the inner
   subtraction to the left. Both calculation records keep their own sites
   and operand values. *)
Theorem u32_subtraction_reassociation_exact lookup p a b c :
  traversalInRange a = true ->
  traversalInRange b = true ->
  traversalInRange c = true ->
  c <= b ->
  b - c <= a ->
  let lp := traversalChild p LeftOperand in
  let rp := traversalChild p RightOperand in
  traversalExpression lookup p (u32SubtractDifference a b c) =
    TraverseSuccess
      {| traversalNumber := a - (b - c);
         traversalAlias := None;
         traversalEvents :=
           [TraverseCalc rp (traversalChild rp LeftOperand)
             (traversalChild rp RightOperand) TraverseSubtract b c (b - c);
            TraverseCalc p lp rp TraverseSubtract a (b - c) (a - (b - c))] |} /\
  traversalExpression lookup p (u32SubtractThenAdd a b c) =
    if b <=? a then
      TraverseSuccess
        {| traversalNumber := a - (b - c);
           traversalAlias := None;
           traversalEvents :=
             [TraverseCalc lp (traversalChild lp LeftOperand)
               (traversalChild lp RightOperand) TraverseSubtract a b (a - b);
              TraverseCalc p lp rp TraverseAdd (a - b) c (a - (b - c))] |}
    else TraverseFailure (TraverseOperationRange lp TraverseSubtract a b (a - b)).
Proof.
  intros Ha Hb Hc Horder Hfinal. cbn zeta.
  assert (Hinner : traversalInRange (b - c) = true).
  { apply range_bounds. apply range_bounds in Hb, Hc. lia. }
  assert (Hout : traversalInRange (a - (b - c)) = true).
  { apply range_bounds. apply range_bounds in Ha. lia. }
  cbn [u32SubtractDifference u32SubtractThenAdd traversalExpression traversalThen].
  rewrite Ha, Hb, Hc.
  cbn [traversalThen traversalNumber traversalMath].
  rewrite Hinner.
  cbn [traversalThen traversalNumber traversalAlias traversalEvents
    traversalMath decidePlainInteger andb app].
  rewrite Hout.
  split; [reflexivity|].
  destruct (b <=? a) eqn:Horder'.
  - apply Z.leb_le in Horder'.
    assert (Hleft : traversalInRange (a - b) = true).
    { apply range_bounds. apply range_bounds in Ha, Hb. lia. }
    rewrite Hleft.
    cbn [traversalThen traversalNumber traversalEvents traversalMath
      decidePlainInteger andb app].
    replace (a - b + c) with (a - (b - c)) by ring.
    now rewrite Hout.
  - apply Z.leb_gt in Horder'.
    assert (Hleft : traversalInRange (a - b) = false).
    { unfold traversalInRange. apply andb_false_intro1. apply Z.leb_gt. lia. }
    now rewrite Hleft.
Qed.

(* This exact bound distinguishes a successful reassociation from a checked
   underflow even if adding c would bring the mathematical result to zero. *)
Corollary u32_subtraction_reassociation_accepts_iff lookup p a b c :
  traversalInRange a = true ->
  traversalInRange b = true ->
  traversalInRange c = true ->
  c <= b ->
  b - c <= a ->
  (exists result,
    traversalExpression lookup p (u32SubtractThenAdd a b c) = TraverseSuccess result)
    <-> b <= a.
Proof.
  intros Ha Hb Hc Horder Hfinal.
  destruct (u32_subtraction_reassociation_exact lookup p a b c Ha Hb Hc Horder Hfinal)
    as [_ Hexpanded].
  cbn zeta in Hexpanded. rewrite Hexpanded.
  destruct (b <=? a) eqn:Hcheck.
  - apply Z.leb_le in Hcheck. split; [now intros _|intros _; now eexists].
  - apply Z.leb_gt in Hcheck. split; [intros [? H]; discriminate|lia].
Qed.

Example u32_subtraction_reassociation_closed_body_underflow :
  traversalLower traversalEmpty 0 [] [] (u32SubtractDifference 1 2 1) =
    TraverseSuccess
      [TraverseCalc (traversalChild (traversalStatement 0) RightOperand)
        (traversalChild (traversalChild (traversalStatement 0) RightOperand) LeftOperand)
        (traversalChild (traversalChild (traversalStatement 0) RightOperand) RightOperand)
        TraverseSubtract 2 1 1;
       TraverseCalc (traversalStatement 0)
        (traversalChild (traversalStatement 0) LeftOperand)
        (traversalChild (traversalStatement 0) RightOperand)
        TraverseSubtract 1 1 0;
       TraverseReturn SyntheticRoot 0] /\
  traversalLower traversalEmpty 0 [] [] (u32SubtractThenAdd 1 2 1) =
    TraverseFailure (TraverseOperationRange
      (traversalChild (traversalStatement 0) LeftOperand) TraverseSubtract 1 2 (-1)).
Proof. split; reflexivity. Qed.
