From Stdlib Require Import Lists.List ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents.
Import ListNotations.

(* Two contexts agree on what is evaluated before a common refusal site.
   A strict ancestor's operator and a skipped right sibling are free to
   differ. Traversing right requires both left siblings to succeed and
   emit identical events, including the sites and bindings of reads. *)
Inductive U32SameRefusalContext (env : TraversalMap) :
    TraversalSite -> TraversalExpr -> TraversalExpr ->
    list TraversalDirection -> Prop :=
| u32_same_refusal_here p focus :
    U32SameRefusalContext env p focus focus []
| u32_same_refusal_group p old new path :
    U32SameRefusalContext env (traversalChild p ThroughGroup) old new path ->
    U32SameRefusalContext env p (TraverseGroup old) (TraverseGroup new)
      (ThroughGroup :: path)
| u32_same_refusal_left p old new path op op' r r' :
    U32SameRefusalContext env (traversalChild p LeftOperand) old new path ->
    U32SameRefusalContext env p
      (TraverseBinary op old r) (TraverseBinary op' new r') (LeftOperand :: path)
| u32_same_refusal_right p old new path op op' l l' left left' :
    traversalExpression env (traversalChild p LeftOperand) l = TraverseSuccess left ->
    traversalExpression env (traversalChild p LeftOperand) l' = TraverseSuccess left' ->
    traversalEvents left = traversalEvents left' ->
    U32SameRefusalContext env (traversalChild p RightOperand) old new path ->
    U32SameRefusalContext env p
      (TraverseBinary op l old) (TraverseBinary op' l' new) (RightOperand :: path).

Theorem u32_same_refusal_context_exact env p old new path :
  U32SameRefusalContext env p old new path ->
  (forall error, U32RefusalPath env p old path error <->
                 U32RefusalPath env p new path error) /\
  u32ReachedEvents env p old path = u32ReachedEvents env p new path.
Proof.
  intro Hcontext.
  induction Hcontext as [p focus|p old new path Hcontext [Hpath Hevents]|
    p old new path op op' r r' Hcontext [Hpath Hevents]|
    p old new path op op' l l' left left' Hl Hl' Htrace Hcontext [Hpath Hevents]].
  - split; reflexivity.
  - split; [|exact Hevents].
    intro error. split; intro H; inversion H; subst; constructor;
      apply Hpath; assumption.
  - split; [|exact Hevents].
    intro error. split; intro H; inversion H; subst; constructor;
      apply Hpath; assumption.
  - split.
    + intro error. split; intro H; inversion H; subst.
      * eapply u32_path_right; [exact Hl'|apply Hpath; assumption].
      * eapply u32_path_right; [exact Hl|apply Hpath; assumption].
    + cbn [u32ReachedEvents]. now rewrite Hl, Hl', Htrace, Hevents.
Qed.

Open Scope Z_scope.

(* Changing the enclosing addition to a product with zero would make
   the integer result zero. Reaching the grouped right operand still
   requires its checked addition, which overflows at the same site. *)
Example u32_zero_product_context_keeps_grouped_overflow :
  let p := traversalStatement 0 in
  let path := [RightOperand; ThroughGroup] in
  let error := TraverseOperationRange (u32PathSite p path)
    TraverseAdd (2^32 - 1) 1 (2^32) in
  let old := TraverseBinary TraverseAdd (TraverseNumber 7) (TraverseGroup u32OverflowChild) in
  let new := TraverseBinary TraverseMultiply (TraverseNumber 0) (TraverseGroup u32OverflowChild) in
  U32RefusalPath traversalEmpty p old path error /\
  U32RefusalPath traversalEmpty p new path error /\
  u32ReachedEvents traversalEmpty p old path = u32ReachedEvents traversalEmpty p new path.
Proof.
  cbn zeta.
  assert (Hcontext : U32SameRefusalContext traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd (TraverseNumber 7) (TraverseGroup u32OverflowChild))
    (TraverseBinary TraverseMultiply (TraverseNumber 0) (TraverseGroup u32OverflowChild))
    [RightOperand; ThroughGroup]).
  { eapply u32_same_refusal_right; [reflexivity|reflexivity|reflexivity|].
    constructor. constructor. }
  destruct (u32_same_refusal_context_exact _ _ _ _ _ Hcontext) as [Hpath Hevents].
  cut (U32RefusalPath traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd (TraverseNumber 7) (TraverseGroup u32OverflowChild))
    [RightOperand; ThroughGroup]
    (TraverseOperationRange (u32PathSite (traversalStatement 0) [RightOperand; ThroughGroup])
      TraverseAdd (2^32 - 1) 1 (2^32))).
  - intro Hold. exact (conj Hold (conj (proj1 (Hpath _) Hold) Hevents)).
  - eapply u32_path_right; [reflexivity|].
    apply u32_path_group, u32_path_here.
    unfold u32OverflowChild.
    apply (u32_here_operation traversalEmpty _ TraverseAdd
      (TraverseNumber 4294967295) (TraverseNumber 1)
      {| traversalNumber := 4294967295; traversalAlias := None; traversalEvents := [] |}
      {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |});
      reflexivity.
Qed.

Print Assumptions u32_same_refusal_context_exact.
Print Assumptions u32_zero_product_context_keeps_grouped_overflow.
