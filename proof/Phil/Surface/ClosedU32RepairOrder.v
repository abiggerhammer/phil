From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachableRefusal ClosedU32ReachedEvents
  ClosedU32RefusalReplacement.
Import ListNotations.

(* Expressions are checked left to right, with each enclosing operation
   checked after its operands. On valid paths, these are exactly the
   ways a new refusal can follow a repaired occurrence. *)
Inductive U32AfterRepair : list TraversalDirection -> list TraversalDirection -> Prop :=
| u32_after_at_parent d rest : U32AfterRepair (d :: rest) []
| u32_after_in_right repaired failure :
    U32AfterRepair (LeftOperand :: repaired) (RightOperand :: failure)
| u32_after_in_same_child d repaired failure :
    U32AfterRepair repaired failure ->
    U32AfterRepair (d :: repaired) (d :: failure).

Lemma u32_successful_replacement_advances_refusal env p e repaired replacement updated
    value failure error :
  u32ReplaceAtPath e repaired replacement = Some updated ->
  U32Reaches env p e repaired ->
  traversalExpression env (u32PathSite p repaired) replacement = TraverseSuccess value ->
  U32RefusalPath env p updated failure error ->
  U32AfterRepair repaired failure.
Proof.
  revert p e updated failure.
  induction repaired as [|d repaired IH]; intros p e updated failure Hreplace Hreach Hvalue Hfail.
  - simpl in Hreplace. injection Hreplace as <-.
    rewrite u32_path_site_nil in Hvalue.
    apply u32_refusal_path_sound in Hfail. congruence.
  - rewrite <- u32_path_site_cons in Hvalue.
    destruct d, e; simpl in Hreplace, Hreach; try discriminate.
    + destruct (u32ReplaceAtPath e repaired replacement) as [child|] eqn:Hchild;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      inversion Hfail; subst.
      * match goal with H : U32RefusalHere _ _ (TraverseGroup _) _ |- _ => inversion H end.
      * apply u32_after_in_same_child. eapply IH; eauto.
    + destruct (u32ReplaceAtPath e1 repaired replacement) as [child|] eqn:Hchild;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      inversion Hfail; subst.
      * apply u32_after_at_parent.
      * apply u32_after_in_same_child. eapply IH; eauto.
      * apply u32_after_in_right.
    + destruct (u32ReplaceAtPath e2 repaired replacement) as [child|] eqn:Hchild;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      destruct Hreach as [[left Hleft] Hreach].
      inversion Hfail; subst.
      * apply u32_after_at_parent.
      * match goal with H : U32RefusalPath _ _ e1 _ _ |- _ =>
          apply u32_refusal_path_sound in H; congruence end.
      * apply u32_after_in_same_child. eapply IH; eauto.
Qed.

(* Repairing the first checked refusal can admit the whole expression.
   If a new check fails, its unique site is later in evaluation order:
   either in a newly reached right subtree or at an enclosing operator. *)
Theorem u32_repair_first_refusal_progress env p e repaired originalError replacement
    updated value nextError :
  U32RefusalPath env p e repaired originalError ->
  u32ReplaceAtPath e repaired replacement = Some updated ->
  traversalExpression env (u32PathSite p repaired) replacement = TraverseSuccess value ->
  traversalExpression env p updated = TraverseFailure nextError ->
  exists! failure,
    U32RefusalPath env p updated failure nextError /\ U32AfterRepair repaired failure.
Proof.
  intros Hrefusal Hreplace Hvalue Hnext.
  apply u32_refusal_path_reaches in Hrefusal.
  destruct (u32_refusal_path_complete _ _ _ _ Hnext) as [failure Hfailure].
  exists failure. split.
  - split; [exact Hfailure|]. eapply u32_successful_replacement_advances_refusal; eauto.
  - intros other [Hother _]. eapply u32_refusal_path_unique; eauto.
Qed.

Open Scope string_scope.
Open Scope Z_scope.

(* Repairing the overflow reveals the previously skipped unbound name. *)
Example u32_repair_exposes_skipped_right_operand :
  exists! failure, U32RefusalPath u32ReachedFixtureEnv u32ReachedFixtureSite
    (TraverseBinary TraverseMultiply
      (TraverseBinary TraverseAdd (TraverseName "a") (TraverseNumber 1))
      (TraverseName "unvisited"))
    failure (TraverseUnbound (traversalChild u32ReachedFixtureSite RightOperand) "unvisited") /\
    U32AfterRepair u32ReachedFixturePath failure.
Proof.
  eapply u32_repair_first_refusal_progress with
    (e := u32ReachedFixture) (originalError := u32ReachedFixtureError)
    (replacement := TraverseNumber 1); try reflexivity.
  apply u32_path_left.
  eapply u32_path_right; [reflexivity|].
  apply u32_path_here.
  refine (u32_here_operation _ _ _ _ _
    {| traversalNumber := traversalValue u32ReachedFixtureB;
       traversalAlias := Some u32ReachedFixtureB;
       traversalEvents := [TraverseRead _ "b" u32ReachedFixtureB] |}
    {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |}
    _ _ _); reflexivity.
Qed.

(* Repairing an out-of-range left literal can expose the enclosing
   operation's own overflow after both operands succeed. *)
Example u32_repair_exposes_enclosing_overflow :
  exists! failure, U32RefusalPath u32ReachedFixtureEnv u32ReachedFixtureSite
    (TraverseBinary TraverseAdd (TraverseNumber 1) (TraverseName "b"))
    failure (TraverseOperationRange u32ReachedFixtureSite TraverseAdd 1 (2^32 - 1) (2^32)) /\
    U32AfterRepair [LeftOperand] failure.
Proof.
  eapply u32_repair_first_refusal_progress with
    (e := TraverseBinary TraverseAdd (TraverseNumber (-1)) (TraverseName "b"))
    (originalError := TraverseLiteralRange
      (traversalChild u32ReachedFixtureSite LeftOperand) (-1))
    (replacement := TraverseNumber 1); try reflexivity.
  apply u32_path_left, u32_path_here, u32_here_literal. reflexivity.
Qed.
