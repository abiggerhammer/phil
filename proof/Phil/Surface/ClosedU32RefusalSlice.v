From Stdlib Require Import Lists.List Strings.String.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OccurrenceIdentity ClosedU32ReachedEvents
  ClosedU32ReachableRefusal ClosedU32RefusalFocus ClosedU32OperandSlice ClosedU32CompletedSubtree.
Import ListNotations.
Open Scope list_scope.

(* At any reached path, the syntactic offset counts exactly the events
   emitted before entry. In particular a right step counts its left
   sibling only after that sibling has passed every checked operation. *)
Theorem u32_entered_events_at_syntactic_offset env p e path before :
  u32EnteredEvents env p e path = Some before ->
  List.length before = u32SubtreeOffset e path.
Proof.
  revert p e before.
  induction path as [|d path IH]; intros p e before Hentry.
  - cbn [u32EnteredEvents] in Hentry. now injection Hentry as <-.
  - destruct d, e as [z|name|inner|op l r];
      cbn [u32EnteredEvents u32SubtreeOffset] in *; try discriminate;
      try solve [eapply IH; exact Hentry].
    destruct (traversalExpression env (traversalChild p LeftOperand) l)
      as [leftResult|] eqn:Hleft; [|discriminate].
    destruct (u32EnteredEvents env (traversalChild p RightOperand) r path)
      as [prefix|] eqn:Hprefix; [|discriminate].
    injection Hentry as <-.
    pose proof (f_equal (@List.length _)
      (u32_expression_observation_paths _ _ _ _ Hleft)) as Hcount.
    rewrite !length_map in Hcount.
    now rewrite length_app, Hcount, (IH _ _ _ Hprefix).
Qed.

(* The same offset and width used on success can read a completed
   subtree from a refusal trace. Reaching the focus is essential for
   an empty local trace, which by itself cannot certify evaluation. *)
Theorem u32_refusal_subtree_events_at_syntactic_offset env p e stop error events
    path sub local :
  U32RefusalPath env p e stop error ->
  u32ReachedEvents env p e stop = Some events ->
  u32AtPath e path = Some sub ->
  U32Reaches env p e path ->
  traversalExpression env (u32PathSite p path) sub = TraverseSuccess local ->
  u32SubtreeEvents e path sub events = traversalEvents local.
Proof.
  intros Hstop Hevents Hsub Hreach Hlocal.
  apply u32_entered_events_iff_reached in Hreach as [before Hbefore].
  pose proof (f_equal (@List.length _)
    (u32_expression_observation_paths _ _ _ _ Hlocal)) as Hcount.
  rewrite !length_map in Hcount.
  unfold u32SubtreeEvents.
  rewrite <- (u32_entered_events_at_syntactic_offset _ _ _ _ _ Hbefore), <- Hcount.
  eapply u32_refusal_completed_subtree_slice; eassumption.
Qed.

Open Scope string_scope.

(* The completed "b" read is one event into the refusal trace. Its
   coordinates identify it even though an earlier "a" read also ran. *)
Example u32_refusal_slice_uses_second_read_offset :
  let path := [LeftOperand; RightOperand; LeftOperand] in
  exists events,
    u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
      u32ReachedFixture u32ReachedFixturePath = Some events /\
    u32SubtreeOffset u32ReachedFixture path = 1 /\
    u32SubtreeEvents u32ReachedFixture path (TraverseName "b") events =
      [TraverseRead (u32PathSite u32ReachedFixtureSite path) "b" u32ReachedFixtureB].
Proof. eexists. repeat split; reflexivity. Qed.

Print Assumptions u32_entered_events_at_syntactic_offset.
Print Assumptions u32_refusal_subtree_events_at_syntactic_offset.
Print Assumptions u32_refusal_slice_uses_second_read_offset.
