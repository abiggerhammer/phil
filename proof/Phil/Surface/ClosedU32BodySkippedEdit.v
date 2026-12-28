From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32PrefixReplay ClosedU32RefusalPrefix
  ClosedU32BodyRefusal ClosedU32ReachedEvents ClosedU32RefusalReplacement
  ClosedU32SkippedEdit ClosedU32BodyObservationCut ClosedU32BodyObservationIdentity
  ClosedU32RefusalInventory ClosedU32RefusalBoundaryTransport.
Import ListNotations.
Open Scope list_scope.

(* The exact failed operation comes immediately after the identities of
   completed observations, including the binds before the boundary. *)
Theorem u32_observed_operation_refusal_rank decls terminal q op a b z events :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange q op a b z) ->
  U32RefusalObservationEvents decls terminal (TraverseOperationRange q op a b z) events ->
  nth_error (u32BodyInventory decls terminal) (List.length (u32CompletedIdentities events)) =
    Some (u32BodyRowIdentity (inl q)).
Proof.
  intros Hfailure Hobserved.
  destruct (u32_body_operation_observation_cut _ _ _ _ _ _ _ Hfailure)
    as (offset & reached & prefix & path & local & pending &
      Hprefix & Hpath & Hlocal & Hrows).
  pose proof Hfailure as Hclosed.
  rewrite traversal_closed_plan_agrees in Hclosed.
  destruct (u32_body_refusal_complete _ _ _ _ _ Hclosed) as [actual Hstop].
  pose proof (u32_body_refusal_site_ordinal _ _ _ _ _ _ _ Hstop eq_refl) as Hactual.
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath) as (_ & _ & _ & Hsite).
  simpl in Hsite. injection Hsite as ->.
  change (offset = actual)%nat in Hactual. subst actual.
  assert (HcutEvents : U32RefusalObservationEvents decls terminal
    (TraverseOperationRange (u32PathSite (traversalStatement offset) path) op a b z)
    (prefix ++ local)) by (econstructor; eassumption).
  rewrite <- (u32_refusal_observation_events_unique _ _ _ _ _ HcutEvents Hobserved).
  unfold u32BodyInventory, u32CompletedIdentities.
  rewrite Hrows, map_app, nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.

(* Lift an edit strictly after the reached failure to the whole body.
   It can change the pending inventory, including the would-be compensating
   operation's inputs, while leaving every completed event intact. *)
Theorem u32_closed_body_skipped_edit decls terminal q error :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  u32RefusalSite error = Some q ->
  exists reached path events,
    U32RefusalObservationEvents decls terminal error events /\
    forall edit replacement suffix newTerminal,
      U32SkippedEdit path edit ->
      u32ReplaceAtPath (u32BoundaryExpression (skipn (fst q) decls) terminal)
        edit replacement = Some (u32BoundaryExpression suffix newTerminal) ->
      (match suffix with
       | [] => True
       | decl :: _ => traversalLookup reached (traversalName decl) = None
       end) ->
      let newDecls := firstn (fst q) decls ++ suffix in
      traversalLower traversalEmpty 0 [] newDecls newTerminal = TraverseFailure error /\
      U32RefusalObservationEvents newDecls newTerminal error events.
Proof.
  intros Hfailure Hsite.
  pose proof Hfailure as Hclosed.
  rewrite traversal_closed_plan_agrees in Hclosed.
  destruct (u32_body_refusal_complete _ _ _ _ _ Hclosed) as [actual Hstop].
  destruct (u32_body_expression_observation_cut _ _ _ _ Hfailure Hsite)
    as (offset & reached & prefix & path & local & before & after &
      Hprefix & Hpath & Hq & Hlocal & _ & _).
  assert (Hordinal : fst q = offset).
  { rewrite Hq. unfold u32PathSite, traversalStatement. reflexivity. }
  pose proof (u32_body_refusal_site_ordinal _ _ _ _ _ _ _ Hstop Hsite) as Hactual.
  rewrite Hordinal, Nat.add_0_l in Hactual. subst actual.
  assert (Hlength : List.length (firstn offset decls) = offset).
  { rewrite length_firstn.
    pose proof (u32_body_refusal_offset_bound _ _ _ _ _ _ Hstop). lia. }
  exists reached, path, (prefix ++ local). split; [econstructor; eassumption|].
  rewrite Hordinal.
  intros edit replacement suffix newTerminal Hskip Hedit Hguard.
  destruct (u32_skipped_edit_preserves_refusal _ _ _ _ _ _ _ _
    Hskip Hedit Hpath) as [HnewPath HnewEvents].
  rewrite Hlocal in HnewEvents.
  apply (u32_expression_refusal_at_body_boundary _ _ _ _ _ path _ _ Hprefix Hguard);
    now rewrite Hlength.
Qed.

Corollary u32_closed_body_skipped_edit_operation_rank decls terminal q op a b z :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange q op a b z) ->
  exists reached path events,
    U32RefusalObservationEvents decls terminal (TraverseOperationRange q op a b z) events /\
    forall edit replacement suffix newTerminal,
      U32SkippedEdit path edit ->
      u32ReplaceAtPath (u32BoundaryExpression (skipn (fst q) decls) terminal)
        edit replacement = Some (u32BoundaryExpression suffix newTerminal) ->
      (match suffix with
       | [] => True
       | decl :: _ => traversalLookup reached (traversalName decl) = None
       end) ->
      let newDecls := firstn (fst q) decls ++ suffix in
      let rank := List.length (u32CompletedIdentities events) in
      traversalLower traversalEmpty 0 [] newDecls newTerminal =
        TraverseFailure (TraverseOperationRange q op a b z) /\
      U32RefusalObservationEvents newDecls newTerminal (TraverseOperationRange q op a b z) events /\
      nth_error (u32BodyInventory decls terminal) rank =
        nth_error (u32BodyInventory newDecls newTerminal) rank /\
      nth_error (u32BodyInventory newDecls newTerminal) rank =
        Some (u32BodyRowIdentity (inl q)).
Proof.
  intro Hfailure.
  destruct (u32_closed_body_skipped_edit _ _ _ _ Hfailure eq_refl)
    as (reached & path & events & Hobserved & Hpreserve).
  exists reached, path, events. split; [exact Hobserved|].
  intros edit replacement suffix newTerminal Hskip Hedit Hguard.
  destruct (Hpreserve _ _ _ _ Hskip Hedit Hguard) as [Hnew HnewEvents].
  split; [exact Hnew|]. split; [exact HnewEvents|].
  pose proof (u32_observed_operation_refusal_rank _ _ _ _ _ _ _ _
    Hnew HnewEvents) as HnewRank.
  split; [|exact HnewRank].
  rewrite HnewRank.
  eapply u32_observed_operation_refusal_rank; eassumption.
Qed.

Print Assumptions u32_observed_operation_refusal_rank.
Print Assumptions u32_closed_body_skipped_edit.
Print Assumptions u32_closed_body_skipped_edit_operation_rank.

Local Definition overflowBeforeMultiply right : TraversalExpr :=
  TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd (TraverseName "a"%string) (TraverseNumber 1)) right.

(* Changing the skipped operand from a read to zero makes the unbounded
   arithmetic fit. The actual failed addition stays before the edit and
   the read disappears only from the pending inventory. *)
Example u32_skipped_zero_keeps_failed_operation_at_same_rank :
  let before := overflowBeforeMultiply (TraverseGroup (TraverseName "a"%string)) in
  let after := overflowBeforeMultiply (TraverseGroup (TraverseNumber 0)) in
  let q := (1%nat, [LeftOperand]) in
  let error := TraverseOperationRange q TraverseAdd (2^32 - 1) 1 (2^32) in
  u32ReplaceAtPath before [RightOperand; ThroughGroup] (TraverseNumber 0) = Some after /\
  traversalLower traversalEmpty 0 [] [u32BodyPrefix] before = TraverseFailure error /\
  traversalLower traversalEmpty 0 [] [u32BodyPrefix] after = TraverseFailure error /\
  nth_error (u32BodyInventory [u32BodyPrefix] before) 2 = Some (u32BodyRowIdentity (inl q)) /\
  nth_error (u32BodyInventory [u32BodyPrefix] after) 2 = Some (u32BodyRowIdentity (inl q)) /\
  nth_error (u32BodyInventory [u32BodyPrefix] before) 3 =
    Some (u32BodyRowIdentity (inl (1%nat, [RightOperand; ThroughGroup]))) /\
  nth_error (u32BodyInventory [u32BodyPrefix] after) 3 =
    Some (u32BodyRowIdentity (inl (1%nat, []))).
Proof. repeat split; reflexivity. Qed.
