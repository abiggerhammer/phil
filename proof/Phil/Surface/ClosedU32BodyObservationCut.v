From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32BodyRefusal ClosedU32PrefixReplay
  ClosedU32RefusalPrefix ClosedU32ReachedEvents ClosedU32OccurrenceIdentity
  ClosedU32ObservationFrontier.
Import ListNotations.
Open Scope list_scope.

(* The body inventory interleaves expression occurrences with declaration
   binds. A bind is keyed by its statement ordinal and original token
   offset. A return contributes the occurrences of its expression. *)
Definition U32BodyObservation := (TraversalSite + (nat * nat))%type.

Definition u32ExpressionRows index expr : list U32BodyObservation :=
  map (fun path => inl (u32ExtendSite (traversalStatement index) path))
    (u32ObservationPaths expr).

Fixpoint u32DeclarationRows index decls : list U32BodyObservation :=
  match decls with
  | [] => []
  | decl :: rest =>
      u32ExpressionRows index (traversalExpressionRhs decl) ++
      inr (index, traversalTokenStart decl) :: u32DeclarationRows (S index) rest
  end.

Definition u32BodyEventRow (event : TraversalEvent) : list U32BodyObservation :=
  match event with
  | TraverseBind _ binding _ => [inr (traversalBinder binding)]
  | _ =>
      match u32EventSite event with
      | Some site => [inl site]
      | None => []
      end
  end.

Lemma u32_body_expression_rows events site paths :
  map u32EventSite events = map (fun path => Some (u32ExtendSite site path)) paths ->
  flat_map u32BodyEventRow events = map (fun path => inl (u32ExtendSite site path)) paths.
Proof.
  revert paths. induction events as [|event events IH]; intros [|path paths] H;
    simpl in H; try discriminate; [reflexivity|].
  injection H as Hsite Htail.
  simpl. rewrite (IH _ Htail).
  destruct event; simpl in Hsite; try discriminate;
    injection Hsite as ->; reflexivity.
Qed.

Lemma u32_checked_prefix_rows bindings index prefix reached events :
  U32CheckedPrefix bindings index prefix reached events ->
  flat_map u32BodyEventRow events = u32DeclarationRows index prefix.
Proof.
  intro H. induction H; [reflexivity|].
  unfold traversalLetEvents, u32ExpressionRows. simpl u32DeclarationRows.
  rewrite !flat_map_app, (u32_body_expression_rows _ _ _
    (u32_expression_observation_paths _ _ _ _ H0)), IHU32CheckedPrefix.
  simpl. rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma u32_declaration_rows_app index prefix rest :
  u32DeclarationRows index (prefix ++ rest) =
    u32DeclarationRows index prefix ++ u32DeclarationRows (index + List.length prefix) rest.
Proof.
  revert index. induction prefix as [|decl prefix IH]; intro index; simpl.
  - now rewrite Nat.add_0_r.
  - rewrite IH, <- app_assoc. simpl. f_equal. f_equal.
    replace (index + S (List.length prefix))%nat with (S index + List.length prefix)%nat by lia.
    reflexivity.
Qed.

(* For a failed calculation, the cut's first pending row is the operation
   itself. An unvisited sibling or an enclosing calculation comes later. *)
Lemma u32_operation_cut_starts_at_failure expr path op l r before after :
  u32AtPath expr path = Some (TraverseBinary op l r) ->
  u32ObservationCut expr path = Some (before, after) ->
  exists pending, after = path :: pending.
Proof.
  revert expr before after.
  induction path as [|direction path IH]; intros expr before after Hfocus Hcut.
  - simpl in Hfocus. inversion Hfocus; subst. simpl in Hcut.
    inversion Hcut. eauto.
  - destruct direction; destruct expr; simpl in Hfocus, Hcut; try discriminate;
      match type of Hcut with
      | context [u32ObservationCut ?child path] =>
          destruct (u32ObservationCut child path) as [[early late]|] eqn:Hchild
      end; try discriminate;
      destruct (IH _ _ _ Hfocus Hchild) as [pending ->];
      inversion Hcut; subst; simpl; eauto.
Qed.

(* The whole body's first pending row is exactly the refused operation.
   The completed rows include all earlier binds and the ordered successful
   children at the boundary, even when a later operation would restore
   range. A failing let has no completed bind row. *)
Theorem u32_body_operation_observation_cut decls terminal q op a b z :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange q op a b z) ->
  exists offset reached prefix path local pending,
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix /\
    U32RefusalPath (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path
      (TraverseOperationRange q op a b z) /\
    u32ReachedEvents (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path = Some local /\
    u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
      flat_map u32BodyEventRow (prefix ++ local) ++ inl q :: pending.
Proof.
  intro H.
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ H)
    as (offset & reached & prefix & Hbound & Hprefix & Hstop & _).
  pose proof (u32_boundary_operation_refusal _ _ _ _ _ _ _ _ _ Hstop) as Hfailed.
  destruct (u32_refusal_path_complete _ _ _ _ Hfailed) as [path Hpath].
  destruct (u32_reached_events_total _ _ _ _ _ Hpath) as [local Hlocal].
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hpath Hlocal)
    as (before & after & Hcut & Hpartition & Hsites & _).
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath)
    as (focus & Hfocus & Hhere & Hsite).
  simpl in Hsite. injection Hsite as Hq.
  change (q = u32ExtendSite (traversalStatement offset) path) in Hq.
  assert (Hbinary : exists l r,
    u32AtPath (u32BoundaryExpression (skipn offset decls) terminal) path =
      Some (TraverseBinary op l r)).
  { inversion Hhere; subst. eauto. }
  destruct Hbinary as (l & r & Hbinary).
  destruct (u32_operation_cut_starts_at_failure _ _ _ _ _ _ _ Hbinary Hcut)
    as [late ->].
  assert (Hlength : List.length (firstn offset decls) = offset).
  { rewrite length_firstn. lia. }
  pose proof (u32_declaration_rows_app 0 (firstn offset decls) (skipn offset decls)) as Hrows.
  rewrite firstn_skipn, Hlength in Hrows. simpl Nat.add in Hrows.
  assert (Hinventory : exists pending,
      u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
        flat_map u32BodyEventRow (prefix ++ local) ++ inl q :: pending).
  { rewrite flat_map_app, (u32_checked_prefix_rows _ _ _ _ _ Hprefix),
      (u32_body_expression_rows _ _ _ Hsites), Hrows, <- !app_assoc.
    destruct (skipn offset decls) as [|decl rest] eqn:Hsuffix;
      simpl in Hpartition.
    - assert (Hend : offset = List.length decls).
      { pose proof (length_skipn offset decls) as Hlen.
        rewrite Hsuffix in Hlen. simpl in Hlen. lia. }
      unfold u32ExpressionRows. rewrite <- Hend, Hpartition, map_app.
      cbn [map]. rewrite <- Hq. eexists. now rewrite <- app_assoc.
    - cbn [u32DeclarationRows]. unfold u32ExpressionRows.
      rewrite Hpartition, map_app, <- !app_assoc. cbn [map].
      rewrite <- Hq. eexists. now rewrite <- app_assoc. }
  destruct Hinventory as [pending Hinventory].
  exists offset, reached, prefix, path, local, pending.
  split; [exact Hprefix|]. split; [exact Hpath|].
  split; [exact Hlocal|exact Hinventory].
Qed.

Print Assumptions u32_body_operation_observation_cut.

(* A previous bind remains observable, but the overflowing let, the
   restoring subtraction and the following declaration remain pending. *)
Example u32_body_cut_before_failed_binding :
  u32DeclarationRows 0 [u32BodyPrefix; u32BodyOverflow; u32BodySuffix] =
    [inr (0%nat, 2%nat); inl (1%nat, [LeftOperand; LeftOperand]);
     inl (1%nat, [LeftOperand]); inl (1%nat, []); inr (1%nat, 11%nat);
     inl (2%nat, []); inr (2%nat, 20%nat)] /\
  traversalLower traversalEmpty 0 [] [u32BodyPrefix; u32BodyOverflow; u32BodySuffix]
    (TraverseNumber 0) = TraverseFailure
      (TraverseOperationRange (1%nat, [LeftOperand]) TraverseAdd (2^32-1) 1 (2^32)).
Proof. split; reflexivity. Qed.

Example u32_body_cut_in_return :
  let terminal := TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd (TraverseName "a"%string) (TraverseNumber 1))
    (TraverseNumber 0) in
  u32DeclarationRows 0 [u32BodyPrefix] ++ u32ExpressionRows 1 terminal =
    [inr (0%nat, 2%nat); inl (1%nat, [LeftOperand; LeftOperand]);
     inl (1%nat, [LeftOperand]); inl (1%nat, [])] /\
  traversalLower traversalEmpty 0 [] [u32BodyPrefix] terminal = TraverseFailure
    (TraverseOperationRange (1%nat, [LeftOperand]) TraverseAdd (2^32-1) 1 (2^32)).
Proof. split; reflexivity. Qed.
