From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32FirstRangeFailure ClosedU32TraversalAgreement.
Import ListNotations.
Open Scope Z_scope.

(* #2077 N1-A. Connect the ordered Core range proof to the normalized
   producer/verifier traversal on an already resolved expression. The
   site encoder is a caller-supplied numbering of occurrence paths; the
   exactness theorem below states the injectivity requirement explicitly.
   No assumption about unresolved suffixes, Text or concrete parsing. *)
Definition resolvedOperator (op : TraversalOperator) : ClosedUIntOp :=
  match op with
  | TraverseAdd => ClosedAdd
  | TraverseSubtract => ClosedSub
  | TraverseMultiply => ClosedMul
  end.

Lemma resolved_operator_math op a b :
  closedUIntMath (resolvedOperator op) a b = traversalMath op a b.
Proof. destruct op; reflexivity. Qed.

Fixpoint resolveRangeExpression (lookup : TraversalMap)
    (siteKey : TraversalSite -> nat) (p : TraversalSite)
    (e : TraversalExpr) : option ClosedUIntExpr :=
  match e with
  | TraverseNumber z => Some (ClosedLeaf (siteKey p) z)
  | TraverseName n =>
      match lookup n with
      | Some b => Some (ClosedLeaf (siteKey p) (traversalValue b))
      | None => None
      end
  | TraverseGroup inner =>
      option_map ClosedGroup
        (resolveRangeExpression lookup siteKey (traversalChild p ThroughGroup) inner)
  | TraverseBinary op l r =>
      match resolveRangeExpression lookup siteKey (traversalChild p LeftOperand) l,
            resolveRangeExpression lookup siteKey (traversalChild p RightOperand) r with
      | Some a, Some b => Some (ClosedBinary (siteKey p) (resolvedOperator op) a b)
      | _, _ => None
      end
  end.

(* The projected refusal retains operation, ordered inputs and the site.
   Checking z explicitly ensures that a forged diagnostic result cannot
   be silently discarded by the correspondence projection. *)
Definition projectRangeRefusal (siteKey : TraversalSite -> nat)
    (err : TraversalRefusal) : option ClosedUIntCheck :=
  match err with
  | TraverseLiteralRange p z => Some (LeafRangeCheck (siteKey p) z)
  | TraverseOperationRange p op a b z =>
      if Z.eqb z (traversalMath op a b) then
        Some (OperationRangeCheck (siteKey p) (resolvedOperator op) a b)
      else None
  | _ => None
  end.

Definition projectRangeOutcome siteKey (out : TraversalOutcome TraversalResult)
    : option ClosedUIntOutcome :=
  match out with
  | TraverseSuccess result => Some (ClosedEstablished (traversalNumber result))
  | TraverseFailure error => option_map ClosedRefused (projectRangeRefusal siteKey error)
  end.

Theorem resolved_range_expression_agreement lookup siteKey p e resolved :
  TraversalWellTyped lookup ->
  resolveRangeExpression lookup siteKey p e = Some resolved ->
  projectRangeOutcome siteKey (traversalExpression lookup p e) =
    Some (evaluateClosedUInt resolved).
Proof.
  intros Htyped. revert p resolved.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p resolved Hr.
  - simpl in Hr. inversion Hr; subst. simpl.
    unfold admitCalculation, checkRejected, traversalInRange, closedUIntRange.
    destruct ((0 <=? z) && (z <? 2 ^ 32)); reflexivity.
  - simpl in Hr. destruct (lookup name) as [b|] eqn:Hb; [|discriminate].
    inversion Hr; subst. simpl. rewrite Hb.
    unfold admitCalculation, checkRejected.
    pose proof (Htyped name b Hb) as Hv. unfold traversalInRange in Hv.
    unfold closedUIntRange. rewrite Hv. reflexivity.
  - simpl in Hr.
    destruct (resolveRangeExpression lookup siteKey (traversalChild p ThroughGroup) inner)
      as [child|] eqn:Hchild; [|discriminate].
    inversion Hr; subst. simpl. exact (IH _ _ Hchild).
  - simpl in Hr.
    destruct (resolveRangeExpression lookup siteKey (traversalChild p LeftOperand) l)
      as [left|] eqn:Hl; [|discriminate].
    destruct (resolveRangeExpression lookup siteKey (traversalChild p RightOperand) r)
      as [right|] eqn:Hright; [|discriminate].
    inversion Hr; subst. simpl.
    specialize (IHl _ _ Hl). specialize (IHr _ _ Hright).
    destruct (traversalExpression lookup (traversalChild p LeftOperand) l)
      as [lv|le] eqn:Hlv; simpl in IHl; simpl.
    + injection IHl as Hel. rewrite <- Hel.
      destruct (traversalExpression lookup (traversalChild p RightOperand) r)
        as [rv|re] eqn:Hrv; simpl in IHr; simpl.
      * injection IHr as Her. rewrite <- Her.
        unfold admitCalculation, checkRejected. rewrite resolved_operator_math.
        unfold traversalInRange, closedUIntRange.
        destruct ((0 <=? traversalMath op (traversalNumber lv) (traversalNumber rv)) &&
            (traversalMath op (traversalNumber lv) (traversalNumber rv) <? 2 ^ 32));
          simpl; [now rewrite resolved_operator_math|now rewrite Z.eqb_refl].
      * destruct (projectRangeRefusal siteKey re) as [failure|] eqn:Hf;
          simpl in IHr; [|discriminate].
        injection IHr as Her. rewrite <- Her. reflexivity.
    + destruct (projectRangeRefusal siteKey le) as [failure|] eqn:Hf;
        simpl in IHl; [|discriminate].
      injection IHl as Hel. rewrite <- Hel. reflexivity.
Qed.

(* Success is equivalent to an empty first-failure search, not just to
   the unchecked final value fitting U32. This relates the actual ordered
   observation-producing evaluator to every mathematical check in its tree. *)
Theorem resolved_range_success_iff lookup siteKey p e resolved :
  TraversalWellTyped lookup ->
  resolveRangeExpression lookup siteKey p e = Some resolved ->
  ((exists result, traversalExpression lookup p e = TraverseSuccess result) <->
    firstRangeFailure resolved = None).
Proof.
  intros Htyped Hres.
  pose proof (resolved_range_expression_agreement _ _ _ _ _ Htyped Hres) as H.
  rewrite closed_uint_first_range_failure in H.
  destruct (traversalExpression lookup p e) as [result|err] eqn:He;
    destruct (firstRangeFailure resolved) as [first|] eqn:Hfirst; simpl in H.
  - discriminate.
  - split; [intros _; reflexivity|intros _; eauto].
  - split; [intros [r Hr]; discriminate|discriminate].
  - destruct (projectRangeRefusal siteKey err); discriminate.
Qed.

Theorem resolved_range_success_exact lookup siteKey p e resolved result :
  TraversalWellTyped lookup ->
  resolveRangeExpression lookup siteKey p e = Some resolved ->
  traversalExpression lookup p e = TraverseSuccess result ->
  traversalNumber result = uncheckedClosedUInt resolved /\
  firstRangeFailure resolved = None.
Proof.
  intros Htyped Hres He.
  pose proof (resolved_range_expression_agreement _ _ _ _ _ Htyped Hres) as H.
  rewrite He, closed_uint_first_range_failure in H.
  destruct (firstRangeFailure resolved); simpl in H; [discriminate|].
  inversion H. auto.
Qed.

(* A rejected check inside a fully resolved expression remains a refusal
   in both environment representations even when unchecked final arithmetic
   would be representable. The exact first check, not an arbitrary invalid
   one, is recovered by the range projection. *)
Theorem resolved_range_no_repair map bindings siteKey p e resolved bad :
  TraversalEnvironmentsAgree map bindings -> TraversalWellTyped map ->
  resolveRangeExpression map siteKey p e = Some resolved ->
  In bad (closedUIntChecks resolved) ->
  closedUIntRange (checkedMath bad) = false ->
  closedUIntRange (uncheckedClosedUInt resolved) = true ->
  exists first err,
    firstRangeFailure resolved = Some first /\
    traversalExpression map p e = TraverseFailure err /\
    traversalExpression (traversalLookup bindings) p e = TraverseFailure err /\
    projectRangeRefusal siteKey err = Some first.
Proof.
  intros Hagree Htyped Hres Hin Hbad Hfinal.
  destruct (closed_uint_no_repair_even_when_final_in_range resolved bad Hin Hbad Hfinal)
    as [first Hfirst].
  pose proof (resolved_range_expression_agreement _ _ _ _ _ Htyped Hres) as H.
  rewrite Hfirst in H.
  destruct (traversalExpression map p e) as [result|err] eqn:Herr;
    simpl in H; [discriminate|].
  destruct (projectRangeRefusal siteKey err) as [check|] eqn:Hcheck;
    simpl in H; [|discriminate].
  inversion H; subst check. exists first, err. repeat split.
  - now apply closed_uint_refusal_exact.
  - rewrite <- (traversal_expression_agrees _ _ _ _ Hagree). exact Herr.
  - exact Hcheck.
Qed.

Theorem resolved_range_refusal_identity siteKey :
  (forall p q, siteKey p = siteKey q -> p = q) ->
  forall err other check,
    projectRangeRefusal siteKey err = Some check ->
    projectRangeRefusal siteKey other = Some check -> err = other.
Proof.
  intros Hkey err other check H Hother.
  destruct err; destruct other; simpl in H, Hother; try discriminate.
  - inversion H; inversion Hother; subst. f_equal; [apply Hkey; congruence|congruence].
  - destruct (result =? traversalMath op left right); congruence.
  - destruct (result =? traversalMath op left right); congruence.
  - destruct (result =? traversalMath op left right) eqn:Hz; [|discriminate].
    destruct (result0 =? traversalMath op0 left0 right0) eqn:Hz0; [|discriminate].
    injection H as Hcheck. rewrite <- Hcheck in Hother.
    injection Hother as Hsite Hop Hl Hr.
    apply Hkey in Hsite. subst. destruct op, op0; simpl in Hop; try discriminate;
      apply Z.eqb_eq in Hz; apply Z.eqb_eq in Hz0; subst; reflexivity.
Qed.

(* Concrete normalized control: an already admitted full-width binder is
   read by name, the enclosing subtraction would restore range, but the
   exact nested addition is rejected by both traversals. The path-length
   numbering here is only for this fixture, not an injective encoder. *)
Open Scope string_scope.
Definition bridgeMaxBinding : TraversalBinding :=
  {| traversalBinder := (0%nat, 5%nat);
     traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "max";
     traversalValue := 4294967295 |}.
Definition bridgeRepairExpr :=
  TraverseBinary TraverseSubtract
    (TraverseBinary TraverseAdd (TraverseName "max") (TraverseNumber 1))
    (TraverseNumber 1).
Definition bridgeExampleKey (p : TraversalSite) : nat := List.length (snd p).

Example resolved_range_named_repair_control :
  let lookup := traversalLookup [("max",bridgeMaxBinding)] in
  let p := traversalStatement 1 in
  let expected := OperationRangeCheck 1 ClosedAdd 4294967295 1 in
  let resolved := ClosedBinary 0 ClosedSub
      (ClosedBinary 1 ClosedAdd (ClosedLeaf 2 4294967295) (ClosedLeaf 2 1))
      (ClosedLeaf 1 1) in
  resolveRangeExpression lookup bridgeExampleKey p bridgeRepairExpr = Some resolved /\
  closedUIntRange (uncheckedClosedUInt resolved) = true /\
  firstRangeFailure resolved = Some expected /\
  traversalExpression lookup p bridgeRepairExpr =
    TraverseFailure (TraverseOperationRange (traversalChild p LeftOperand)
      TraverseAdd 4294967295 1 4294967296) /\
  projectRangeOutcome bridgeExampleKey (traversalExpression lookup p bridgeRepairExpr) =
    Some (ClosedRefused expected).
Proof. repeat split; reflexivity. Qed.

Example resolved_range_forged_result_refused :
  projectRangeRefusal bridgeExampleKey
    (TraverseOperationRange (traversalStatement 0) TraverseAdd 4294967295 1 0) = None.
Proof. reflexivity. Qed.

Example resolved_range_equal_sum_wrong_order_distinguished :
  projectRangeRefusal bridgeExampleKey
    (TraverseOperationRange (traversalStatement 0) TraverseAdd 4294967295 1 4294967296) <>
  projectRangeRefusal bridgeExampleKey
    (TraverseOperationRange (traversalStatement 0) TraverseAdd 1 4294967295 4294967296).
Proof. discriminate. Qed.
