From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32RefusalReplacement.
Import ListNotations.

(* The first divergence goes left toward the refusal and right toward
   the edit. The edit can be arbitrarily deep in the skipped subtree. *)
Inductive U32SkippedEdit : list TraversalDirection -> list TraversalDirection -> Prop :=
| u32_skipped_edit_right failure edit :
    U32SkippedEdit (LeftOperand :: failure) (RightOperand :: edit)
| u32_skipped_edit_child d failure edit :
    U32SkippedEdit failure edit ->
    U32SkippedEdit (d :: failure) (d :: edit).

Theorem u32_skipped_edit_preserves_refusal env p e failure error edit replacement updated :
  U32SkippedEdit failure edit ->
  u32ReplaceAtPath e edit replacement = Some updated ->
  U32RefusalPath env p e failure error ->
  U32RefusalPath env p updated failure error /\
  u32ReachedEvents env p updated failure = u32ReachedEvents env p e failure.
Proof.
  intro Hskipped. revert p e updated.
  induction Hskipped as [failure edit|d failure edit Hskipped IH];
    intros p e updated Hreplace Hrefusal.
  - inversion Hrefusal; subst. simpl in Hreplace.
    destruct (u32ReplaceAtPath r edit replacement) as [child|];
      simpl in Hreplace; [|discriminate].
    injection Hreplace as <-. split; [now constructor|reflexivity].
  - destruct d; inversion Hrefusal; subst; simpl in Hreplace;
      try discriminate.
    + destruct (u32ReplaceAtPath child edit replacement) as [updatedChild|]
        eqn:Hchild; simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      destruct (IH _ _ _ Hchild ltac:(eassumption)) as [Hpath Hevents].
      split; [now constructor|exact Hevents].
    + destruct (u32ReplaceAtPath l edit replacement) as [updatedChild|]
        eqn:Hchild; simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      destruct (IH _ _ _ Hchild ltac:(eassumption)) as [Hpath Hevents].
      split; [now constructor|exact Hevents].
    + destruct (u32ReplaceAtPath r edit replacement) as [updatedChild|]
        eqn:Hchild; simpl in Hreplace; [|discriminate].
      injection Hreplace as <-.
      destruct (IH _ _ _ Hchild ltac:(eassumption)) as [Hpath Hevents].
      split; [econstructor; eassumption|simpl; now rewrite Hevents].
Qed.

Open Scope Z_scope.

Example u32_skipped_nested_zero_preserves_overflow_and_reads :
  let before := TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd
      (TraverseName "a"%string)
      (TraverseBinary TraverseAdd (TraverseName "b"%string) (TraverseNumber 1)))
    (TraverseGroup (TraverseNumber 1)) in
  match u32ReplaceAtPath before [RightOperand; ThroughGroup] (TraverseNumber 0) with
  | None => False
  | Some updated =>
      traversalExpression u32ReachedFixtureEnv u32ReachedFixtureSite updated =
        TraverseFailure u32ReachedFixtureError /\
      u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite updated u32ReachedFixturePath =
        u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
          u32ReachedFixture u32ReachedFixturePath
  end.
Proof. split; reflexivity. Qed.
