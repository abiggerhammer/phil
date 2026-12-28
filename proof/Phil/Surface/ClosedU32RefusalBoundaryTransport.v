From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32BodyRefusal ClosedU32PrefixReplay
  ClosedU32RefusalPrefix ClosedU32ReachedEvents ClosedU32BodyObservationCut
  ClosedU32RefusalInventory.
Import ListNotations.
Open Scope list_scope.

(* Moving a refusing expression between a return and a let RHS at the
   same ordinal preserves its reached events if the let passes its name
   guard. The destination token and the text after that RHS are immaterial
   to the completed events. *)
Theorem u32_expression_refusal_at_body_boundary prefix reached earlier
    suffix terminal path error local :
  U32CheckedPrefix [] 0 prefix reached earlier ->
  (match suffix with
   | [] => True
   | decl :: _ => traversalLookup reached (traversalName decl) = None
   end) ->
  U32RefusalPath (traversalLookup reached) (traversalStatement (List.length prefix))
    (u32BoundaryExpression suffix terminal) path error ->
  u32ReachedEvents (traversalLookup reached) (traversalStatement (List.length prefix))
    (u32BoundaryExpression suffix terminal) path = Some local ->
  traversalLower traversalEmpty 0 [] (prefix ++ suffix) terminal = TraverseFailure error /\
  U32RefusalObservationEvents (prefix ++ suffix) terminal error (earlier ++ local).
Proof.
  intros Hprefix Hguard Hpath Hlocal.
  assert (Hstop : U32BodyRefusal reached (List.length prefix) suffix terminal 0 error).
  { destruct suffix as [|decl rest]; simpl in *.
    - eapply u32_body_terminal; exact Hpath.
    - eapply u32_body_rhs; eassumption. }
  pose proof (u32_checked_prefix_lift_refusal _ _ _ _ _ Hprefix suffix terminal 0 error)
    as Hlift.
  rewrite Nat.add_0_l, Nat.add_0_r in Hlift.
  specialize (Hlift Hstop).
  split.
  - rewrite traversal_closed_plan_agrees. now apply (u32_body_refusal_sound _ _ _ _ _ _ Hlift).
  - assert (Hfirst : firstn (List.length prefix) (prefix ++ suffix) = prefix).
    { now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r. }
    assert (Hskip : skipn (List.length prefix) (prefix ++ suffix) = suffix).
    { now rewrite skipn_app, skipn_all, Nat.sub_diag. }
    eapply (u32_observe_expression_refusal _ _ error (List.length prefix)
      reached earlier path local).
    + exact Hlift.
    + now rewrite Hfirst.
    + now rewrite Hskip.
    + now rewrite Hskip.
Qed.

Local Lemma u32_refusal_observed_inventory_prefix decls terminal error events :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  U32RefusalObservationEvents decls terminal error events ->
  firstn (List.length (u32CompletedIdentities events)) (u32BodyInventory decls terminal) =
    u32CompletedIdentities events.
Proof.
  intros Hfailure Hobserved.
  destruct (u32_closed_refusal_inventory_rank _ _ _ Hfailure)
    as (actual & pending & Hactual & Hcut & _).
  now rewrite (u32_refusal_observation_events_unique _ _ _ _ _ Hactual Hobserved)
    in Hcut;
    rewrite Hcut, firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
Qed.

(* Start with the actual refusal. Expose a boundary at which the caller
   can replace the remaining declarations or switch to a terminal return,
   preserving the exact event list and its rendered inventory prefix. *)
Theorem u32_closed_expression_refusal_transport decls terminal q error :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  u32RefusalSite error = Some q ->
  exists reached events,
    U32RefusalObservationEvents decls terminal error events /\
    forall suffix newTerminal,
      u32BoundaryExpression suffix newTerminal =
        u32BoundaryExpression (skipn (fst q) decls) terminal ->
      (match suffix with
       | [] => True
       | decl :: _ => traversalLookup reached (traversalName decl) = None
       end) ->
      let newDecls := firstn (fst q) decls ++ suffix in
      traversalLower traversalEmpty 0 [] newDecls newTerminal = TraverseFailure error /\
      U32RefusalObservationEvents newDecls newTerminal error events /\
      let count := List.length (u32CompletedIdentities events) in
      firstn count (u32BodyInventory newDecls newTerminal) =
        firstn count (u32BodyInventory decls terminal).
Proof.
  intros Hfailure Hsite.
  destruct (u32_body_expression_observation_cut _ _ _ _ Hfailure Hsite)
    as (offset & reached & prefix & path & local & before & after &
      Hprefix & Hpath & Hq & Hlocal & _ & _).
  assert (Hordinal : fst q = offset).
  { rewrite Hq. unfold u32PathSite, traversalStatement. reflexivity. }
  rewrite Hordinal.
  pose proof Hfailure as Hclosed.
  rewrite traversal_closed_plan_agrees in Hclosed.
  destruct (u32_body_refusal_complete _ _ _ _ _ Hclosed) as [actual Hstop].
  pose proof (u32_body_refusal_site_ordinal _ _ _ _ _ _ _ Hstop Hsite) as Hactual.
  rewrite Hordinal, Nat.add_0_l in Hactual. subst actual.
  assert (Hlength : List.length (firstn offset decls) = offset).
  { rewrite length_firstn.
    pose proof (u32_body_refusal_offset_bound _ _ _ _ _ _ Hstop). lia. }
  assert (Hobserved : U32RefusalObservationEvents decls terminal error (prefix ++ local)).
  { econstructor; eassumption. }
  exists reached, (prefix ++ local). split; [exact Hobserved|].
  intros suffix newTerminal Hsame Hguard. simpl.
  assert (HnewPath : U32RefusalPath (traversalLookup reached)
    (traversalStatement (List.length (firstn offset decls)))
    (u32BoundaryExpression suffix newTerminal) path error).
  { now rewrite Hlength, Hsame. }
  assert (HnewLocal : u32ReachedEvents (traversalLookup reached)
    (traversalStatement (List.length (firstn offset decls)))
    (u32BoundaryExpression suffix newTerminal) path = Some local).
  { now rewrite Hlength, Hsame. }
  destruct (u32_expression_refusal_at_body_boundary _ _ _ _ _ _ _ _
    Hprefix Hguard HnewPath HnewLocal) as [Hnew HnewEvents].
  split; [exact Hnew|]. split; [exact HnewEvents|].
  rewrite (u32_refusal_observed_inventory_prefix _ _ _ _ Hnew HnewEvents).
  symmetry. exact (u32_refusal_observed_inventory_prefix _ _ _ _ Hfailure Hobserved).
Qed.

Print Assumptions u32_expression_refusal_at_body_boundary.
Print Assumptions u32_closed_expression_refusal_transport.

Local Definition overflowingReturn := traversalExpressionRhs u32BodyOverflow.
Local Definition refusedAdd := TraverseOperationRange (1%nat, [LeftOperand])
  TraverseAdd (2^32 - 1) 1 (2^32).

(* Move the nested overflow before subtraction into a terminal return.
   The same completed bind and exact read survive the move. *)
Example u32_refusing_let_as_return_preserves_observations :
  exists events,
    U32RefusalObservationEvents [u32BodyPrefix; u32BodyOverflow]
      (TraverseNumber 0) refusedAdd events /\
    U32RefusalObservationEvents [u32BodyPrefix] overflowingReturn refusedAdd events /\
    firstn (List.length (u32CompletedIdentities events))
      (u32BodyInventory [u32BodyPrefix] overflowingReturn) =
    firstn (List.length (u32CompletedIdentities events))
      (u32BodyInventory [u32BodyPrefix; u32BodyOverflow] (TraverseNumber 0)).
Proof.
  destruct (u32_closed_expression_refusal_transport
    [u32BodyPrefix; u32BodyOverflow] (TraverseNumber 0) (1%nat, [LeftOperand])
    refusedAdd eq_refl eq_refl) as (reached & events & Hobserved & Hmove).
  destruct (Hmove [] overflowingReturn eq_refl I) as (_ & Hnew & Hids).
  exists events. repeat split; assumption.
Qed.

(* If a prospective destination is occupied, the duplicate guard wins
   even though evaluating that very RHS independently would overflow. *)
Example u32_refusing_return_at_occupied_destination :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix] overflowingReturn =
    TraverseFailure refusedAdd /\
  traversalLower traversalEmpty 0 []
    [u32BodyPrefix; traversalDecl "a"%string 2 overflowingReturn] (TraverseNumber 0) =
    TraverseFailure (TraverseDuplicate "a"%string).
Proof. split; reflexivity. Qed.
