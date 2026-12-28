From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32RefusalPrefix ClosedU32PrefixReplay
  ClosedU32BodyRefusal ClosedU32OccurrenceIdentity
  ClosedU32ReachedEvents ClosedU32ObservationFrontier ClosedU32DuplicateBinder
  ClosedU32BodyObservationCut ClosedU32BodyObservationIdentity.
Import ListNotations.
Open Scope list_scope.

Definition u32BodyInventory decls terminal : list string :=
  map u32BodyRowIdentity
    (u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal).

Definition u32CompletedIdentities (events : list TraversalEvent) : list string :=
  map u32BodyRowIdentity (flat_map u32BodyEventRow events).

(* A rank is an index in the ordered observation inventory, which contains
   reads, calculations, and binds. Literals carry no observation row.
   The trace at an expression refusal includes the reached subexpression
   events. The duplicate guard contributes no RHS events. *)
Inductive U32RefusalObservationEvents decls terminal
    : TraversalRefusal -> list TraversalEvent -> Prop :=
| u32_observe_expression_refusal error offset reached prefix path local :
    U32BodyRefusal [] 0 decls terminal offset error ->
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix ->
    U32RefusalPath (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path error ->
    u32ReachedEvents (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path = Some local ->
    U32RefusalObservationEvents decls terminal error (prefix ++ local)
| u32_observe_duplicate_refusal name offset reached prefix duplicate rest prior :
    U32BodyRefusal [] 0 decls terminal offset (TraverseDuplicate name) ->
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix ->
    skipn offset decls = duplicate :: rest ->
    traversalName duplicate = name ->
    traversalLookup reached name = Some prior ->
    U32RefusalObservationEvents decls terminal (TraverseDuplicate name) prefix.

Local Lemma u32_inventory_duplicate_has_no_path env site expr path name :
  ~ U32RefusalPath env site expr path (TraverseDuplicate name).
Proof.
  intro Hpath.
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath) as (_ & _ & _ & Hsite).
  discriminate.
Qed.

(* The rank boundary belongs to the exact observation trace. Two witnesses
   for the same refusal cannot disagree on the events or their length. *)
Theorem u32_refusal_observation_events_unique decls terminal error events other :
  U32RefusalObservationEvents decls terminal error events ->
  U32RefusalObservationEvents decls terminal error other ->
  events = other.
Proof.
  intros Hfirst Hsecond.
  destruct Hfirst as
    [error offset reached prefix path local Hstop Hprefix Hpath Hlocal |
     name offset reached prefix duplicate rest prior Hstop Hprefix Hsuffix Hname Hprior];
    inversion Hsecond as
    [err index earlier events2 path2 local2 Hstop2 Hprefix2 Hpath2 Hlocal2 |
     name2 index earlier events2 duplicate2 rest2 prior2 Hstop2 Hprefix2 Hsuffix2 Hname2 Hprior2];
    subst.
  - destruct (u32_body_refusal_unique _ _ _ _ _ _ _ _ Hstop Hstop2) as [-> _].
    destruct (u32_checked_prefix_unique _ _ _ _ _ _ _ Hprefix Hprefix2) as [-> ->].
    assert (path = path2) as -> by (eapply u32_refusal_path_unique; eassumption).
    assert (local = local2) as -> by congruence. reflexivity.
  - exfalso. eapply u32_inventory_duplicate_has_no_path. exact Hpath.
  - exfalso. eapply u32_inventory_duplicate_has_no_path. exact Hpath2.
  - destruct (u32_body_refusal_unique _ _ _ _ _ _ _ _ Hstop Hstop2) as [-> _].
    exact (proj2 (u32_checked_prefix_unique _ _ _ _ _ _ _ Hprefix Hprefix2)).
Qed.

Local Lemma u32_rank_at_cut {A : Type} (completed pending : list A) rank id :
  NoDup (completed ++ pending) ->
  nth_error (completed ++ pending) rank = Some id ->
  (In id completed <-> (rank < List.length completed)%nat) /\
  (In id pending <-> (List.length completed <= rank)%nat).
Proof.
  intros Hunique Hrow.
  destruct (lt_dec rank (List.length completed)) as [Hearly|Hlate].
  - rewrite nth_error_app1 in Hrow by exact Hearly.
    apply nth_error_In in Hrow.
    split; [tauto|].
    split; [|lia].
    intro Hin. exfalso. exact (u32_cut_nodup_disjoint _ _ _ Hunique Hin Hrow).
  - assert (Hbound : (List.length completed <= rank)%nat) by lia.
    rewrite nth_error_app2 in Hrow by exact Hbound.
    apply nth_error_In in Hrow.
    split; [|tauto].
    split; [|lia].
    intro Hin. exfalso. exact (u32_cut_nodup_disjoint _ _ _ Hunique Hrow Hin).
Qed.

(* On any refusal, inventory membership at a particular rank identifies
   exactly which observations completed. This also deals with empty cuts
   and with a literal refusal that has no row of its own. *)
Theorem u32_closed_refusal_inventory_rank decls terminal error :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  exists events pending,
    U32RefusalObservationEvents decls terminal error events /\
    u32BodyInventory decls terminal = u32CompletedIdentities events ++ pending /\
    forall rank id,
      nth_error (u32BodyInventory decls terminal) rank = Some id ->
      (In id (u32CompletedIdentities events) <->
        (rank < List.length (u32CompletedIdentities events))%nat) /\
      (In id pending <->
        (List.length (u32CompletedIdentities events) <= rank)%nat).
Proof.
  intro Hfailure.
  assert (Hexists : exists events pending,
    U32RefusalObservationEvents decls terminal error events /\
    u32BodyInventory decls terminal = u32CompletedIdentities events ++ pending).
  { destruct (u32RefusalSite error) as [q|] eqn:Hsite.
    - destruct (u32_body_expression_observation_cut _ _ _ _ Hfailure Hsite)
        as (offset & reached & prefix & path & local & before & after &
            Hprefix & Hpath & Hq & Hlocal & _ & Hcut).
      pose proof Hfailure as Hclosed.
      rewrite traversal_closed_plan_agrees in Hclosed.
      destruct (u32_body_refusal_complete _ _ _ _ _ Hclosed) as [actual Hactual].
      pose proof (u32_body_refusal_site_ordinal _ _ _ _ _ _ _ Hactual Hsite) as Hordinal.
      rewrite Hq in Hordinal.
      change (offset = actual) in Hordinal. subst actual.
      eexists (prefix ++ local), _. split.
      + econstructor; eassumption.
      + unfold u32BodyInventory, u32CompletedIdentities.
        now rewrite Hcut, map_app.
    - destruct error; try discriminate.
      destruct (u32_body_duplicate_observation_cut _ _ _ Hfailure)
        as (offset & reached & prefix & duplicate & rest & prior &
            Hprefix & Hsuffix & Hname & Hprior & Hcut).
      assert (Hstop : U32BodyRefusal [] 0 decls terminal offset (TraverseDuplicate name)).
      { apply u32_body_refusal_factor_iff. split.
        - pose proof (length_skipn offset decls) as Hlength.
          rewrite Hsuffix in Hlength. simpl in Hlength. lia.
        - exists reached, prefix. split; [exact Hprefix|].
          rewrite Hsuffix, <- Hname in *. now apply (u32_body_duplicate _ _ _ _ _ prior). }
      eexists prefix, _. split.
      + econstructor; eassumption.
      + unfold u32BodyInventory, u32CompletedIdentities.
        now rewrite Hcut, map_app. }
  destruct Hexists as (events & pending & Hobserved & Hcut).
  exists events, pending. split; [exact Hobserved|]. split; [exact Hcut|].
  pose proof (u32_body_rendered_rows_nodup 0 decls terminal) as Hunique.
  rewrite Nat.add_0_l in Hunique.
  change (NoDup (u32BodyInventory decls terminal)) in Hunique.
  rewrite Hcut in Hunique |- *.
  intros rank id Hrow. exact (u32_rank_at_cut _ _ _ _ Hunique Hrow).
Qed.

(* At a duplicate, the occupied bind belongs to the completed inventory.
   The rejected bind is pending at its own ordinal even if both source
   tokens have the same offset and spelling. *)
Theorem u32_closed_duplicate_bind_inventory decls terminal name :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseDuplicate name) ->
  exists offset reached events duplicate rest prior pending,
    U32CheckedPrefix [] 0 (firstn offset decls) reached events /\
    skipn offset decls = duplicate :: rest /\
    traversalName duplicate = name /\
    traversalLookup reached name = Some prior /\
    u32BodyInventory decls terminal = u32CompletedIdentities events ++ pending /\
    In (u32BodyRowIdentity (inr (traversalBinder prior))) (u32CompletedIdentities events) /\
    In (u32BodyRowIdentity (inr (offset, traversalTokenStart duplicate))) pending /\
    ~ In (u32BodyRowIdentity (inr (offset, traversalTokenStart duplicate))) (u32CompletedIdentities events).
Proof.
  intro Hfailure.
  destruct (u32_body_duplicate_observation_cut _ _ _ Hfailure)
    as (offset & reached & events & duplicate & rest & prior &
        Hprefix & Hsuffix & Hname & Hprior & Hcut).
  set (rows := u32ExpressionRows offset (traversalExpressionRhs duplicate) ++
    u32AfterBoundaryRows offset (duplicate :: rest) terminal) in *.
  exists offset, reached, events, duplicate, rest, prior, (map u32BodyRowIdentity rows).
  split; [exact Hprefix|]. split; [exact Hsuffix|].
  split; [exact Hname|]. split; [exact Hprior|].
  split.
  { unfold u32BodyInventory, u32CompletedIdentities. now rewrite Hcut, map_app. }
  destruct (u32_checked_prefix_fresh_name_bind_event _ _ _ _ _ _ _
    Hprefix eq_refl Hprior) as (k & decl & result & Hnth & Hdecl & Hbinder & Hevent).
  split.
  { unfold u32CompletedIdentities.
    apply in_map, in_flat_map.
    exists (TraverseBind name prior (traversalAlias result)).
    split; [exact Hevent|now simpl; left]. }
  assert (Hin : In (u32BodyRowIdentity (inr (offset, traversalTokenStart duplicate)))
    (map u32BodyRowIdentity rows)).
  { apply in_map, in_or_app. right. now simpl; left. }
  split; [exact Hin|].
  exact (u32_body_pending_identity_excluded _ _ _ _ _ Hcut Hin).
Qed.

Print Assumptions u32_refusal_observation_events_unique.
Print Assumptions u32_closed_refusal_inventory_rank.
Print Assumptions u32_closed_duplicate_bind_inventory.

Local Definition aliasDecl := traversalDecl "b"%string 2 (TraverseName "a"%string).
Local Definition duplicateDecl := traversalDecl "b"%string 2
  (TraverseBinary TraverseMultiply (TraverseName "missing"%string) (TraverseNumber 0)).

Example u32_duplicate_same_token_distinct_inventory :
  let decls := [u32BodyPrefix; aliasDecl; duplicateDecl] in
  let terminal := TraverseNumber 0 in
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure (TraverseDuplicate "b"%string) /\
  nth_error (u32BodyInventory decls terminal) 2 = Some (u32BodyRowIdentity (inr (1%nat, 2%nat))) /\
  nth_error (u32BodyInventory decls terminal) 5 = Some (u32BodyRowIdentity (inr (2%nat, 2%nat))).
Proof. repeat split; reflexivity. Qed.

Example u32_literal_refusal_empty_inventory :
  traversalLower traversalEmpty 0 [] [] (TraverseNumber (2^32)) =
    TraverseFailure (TraverseLiteralRange (0%nat, []) (2^32)) /\
  u32BodyInventory [] (TraverseNumber (2^32)) = [].
Proof. split; reflexivity. Qed.

(* The read precedes the failed addition. The enclosing subtraction and
   the bind that would consume its result are still pending. *)
Example u32_restoring_subtraction_pending_rank :
  let terminal := TraverseNumber 0 in
  let decls := [u32BodyPrefix; u32BodyOverflow] in
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange (1%nat, [LeftOperand])
      TraverseAdd (2^32-1) 1 (2^32)) /\
  nth_error (u32BodyInventory decls terminal) 2 =
    Some (u32BodyRowIdentity (inl (1%nat, [LeftOperand]))) /\
  nth_error (u32BodyInventory decls terminal) 3 =
    Some (u32BodyRowIdentity (inl (1%nat, []))).
Proof. repeat split; reflexivity. Qed.
