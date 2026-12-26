From Stdlib Require Import Lists.List ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement.
Open Scope Z_scope.

Local Definition numberOp op a b :=
  TraverseBinary op (TraverseNumber a) (TraverseNumber b).

Definition u32FactoredSubtraction a b c :=
  TraverseBinary TraverseMultiply (TraverseNumber a) (numberOp TraverseSubtract b c).

Definition u32DistributedSubtraction a b c :=
  TraverseBinary TraverseSubtract (numberOp TraverseMultiply a b) (numberOp TraverseMultiply a c).

Local Lemma range_bounds n :
  traversalInRange n = true <-> 0 <= n < 2 ^ 32.
Proof. unfold traversalInRange. now rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. Qed.

Local Lemma range_above n :
  2 ^ 32 <= n -> traversalInRange n = false.
Proof.
  intro H. unfold traversalInRange. apply Z.ltb_ge in H.
  now rewrite H, andb_false_r.
Qed.

(* For ordered inputs, checking the wider product is the additional
   condition needed to distribute a checked U32 subtraction. The
   smaller product and the difference then necessarily fit as well. *)
Theorem u32_distributivity_when_wider_product_fits lookup p a b c :
  traversalInRange a = true ->
  traversalInRange b = true ->
  traversalInRange c = true ->
  c <= b ->
  traversalInRange (a * b) = true ->
  exists direct expanded,
    traversalExpression lookup p (u32FactoredSubtraction a b c) = TraverseSuccess direct /\
    traversalExpression lookup p (u32DistributedSubtraction a b c) = TraverseSuccess expanded /\
    traversalNumber direct = a * (b - c) /\
    traversalNumber expanded = traversalNumber direct.
Proof.
  intros Ha Hb Hc Horder Hab.
  assert (Hr : traversalInRange (b - c) = true).
  { apply range_bounds. apply range_bounds in Hb, Hc. lia. }
  assert (Hac : traversalInRange (a * c) = true).
  { apply range_bounds. apply range_bounds in Ha, Hc, Hab. nia. }
  assert (Hdiff : traversalInRange (a * (b - c)) = true).
  { apply range_bounds. apply range_bounds in Ha, Hc, Hab. nia. }
  assert (Hdiff' : traversalInRange (a * b - a * c) = true).
  { replace (a * b - a * c) with (a * (b - c)) by ring. exact Hdiff. }
  cbn [u32FactoredSubtraction u32DistributedSubtraction numberOp traversalExpression traversalThen].
  rewrite Ha, Hb, Hc.
  cbn [traversalThen traversalNumber traversalMath].
  rewrite Hr, Hab, Hac.
  cbn [traversalThen traversalNumber decidePlainInteger andb].
  cbn [traversalMath].
  rewrite Hdiff, Hdiff'.
  do 2 eexists. repeat split. cbn [traversalNumber]. ring.
Qed.

(* If the wider product exceeds U32, distribution introduces an
   exact left-child refusal even though the factored expression admits
   the same mathematical value. This applies at every statement site. *)
Theorem u32_distribution_introduces_left_product_refusal lookup p a b c :
  traversalInRange a = true ->
  traversalInRange b = true ->
  traversalInRange c = true ->
  c <= b ->
  traversalInRange (a * (b - c)) = true ->
  2 ^ 32 <= a * b ->
  exists direct,
    traversalExpression lookup p (u32FactoredSubtraction a b c) = TraverseSuccess direct /\
    traversalNumber direct = a * (b - c) /\
    traversalExpression lookup p (u32DistributedSubtraction a b c) =
      TraverseFailure (TraverseOperationRange (traversalChild p LeftOperand)
        TraverseMultiply a b (a * b)).
Proof.
  intros Ha Hb Hc Horder Hdiff Hover.
  assert (Hr : traversalInRange (b - c) = true).
  { apply range_bounds. apply range_bounds in Hb, Hc. lia. }
  cbn [u32FactoredSubtraction u32DistributedSubtraction numberOp traversalExpression traversalThen].
  rewrite Ha, Hb, Hc.
  cbn [traversalThen traversalNumber traversalMath].
  rewrite Hr, (range_above _ Hover).
  cbn [traversalThen traversalNumber decidePlainInteger andb traversalMath].
  rewrite Hdiff.
  eexists. repeat split.
Qed.

(* This describes the exact set on which distribution preserves an
   admitted result under the ordered-input and factored-range hypotheses. *)
Corollary u32_distribution_accepts_iff_wider_product_fits lookup p a b c :
  traversalInRange a = true ->
  traversalInRange b = true ->
  traversalInRange c = true ->
  c <= b ->
  traversalInRange (a * (b - c)) = true ->
  (exists expanded,
    traversalExpression lookup p (u32DistributedSubtraction a b c) = TraverseSuccess expanded) <->
  a * b < 2 ^ 32.
Proof.
  intros Ha Hb Hc Horder Hdiff. split.
  - intros [expanded Hexpanded].
    destruct (Z_lt_ge_dec (a * b) (2 ^ 32)) as [Hfit | Hlarge]; [exact Hfit|].
    assert (Hover : 2 ^ 32 <= a * b) by lia.
    destruct (u32_distribution_introduces_left_product_refusal
      lookup p a b c Ha Hb Hc Horder Hdiff Hover) as [direct [_ [_ Hrefusal]]].
    rewrite Hexpanded in Hrefusal. discriminate.
  - intro Hfit.
    assert (Hab : traversalInRange (a * b) = true).
    { apply range_bounds. apply range_bounds in Ha, Hb. nia. }
    destruct (u32_distributivity_when_wider_product_fits
      lookup p a b c Ha Hb Hc Horder Hab) as [direct [expanded [_ [Hexpanded _]]]].
    now exists expanded.
Qed.

Example u32_distribution_closed_body_overflow :
  traversalLower traversalEmpty 0 nil nil (u32FactoredSubtraction (2 ^ 31) 2 1) =
    TraverseSuccess
      (TraverseCalc (traversalChild (traversalStatement 0) RightOperand)
        (traversalChild (traversalChild (traversalStatement 0) RightOperand) LeftOperand)
        (traversalChild (traversalChild (traversalStatement 0) RightOperand) RightOperand)
        TraverseSubtract 2 1 1 ::
       TraverseCalc (traversalStatement 0)
        (traversalChild (traversalStatement 0) LeftOperand)
        (traversalChild (traversalStatement 0) RightOperand)
        TraverseMultiply (2 ^ 31) 1 (2 ^ 31) ::
       TraverseReturn SyntheticRoot (2 ^ 31) :: nil)%list /\
  traversalLower traversalEmpty 0 nil nil (u32DistributedSubtraction (2 ^ 31) 2 1) =
    TraverseFailure (TraverseOperationRange (traversalChild (traversalStatement 0) LeftOperand)
      TraverseMultiply (2 ^ 31) 2 (2 ^ 32)).
Proof. split; reflexivity. Qed.
