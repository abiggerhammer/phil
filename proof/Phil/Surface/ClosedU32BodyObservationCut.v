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

(* Rows after the boundary expression. A rejected let still has its
   syntactic bind row, followed by all later declarations and the return. *)
Definition u32AfterBoundaryRows index suffix terminal : list U32BodyObservation :=
  match suffix with
  | [] => []
  | decl :: rest =>
      inr (index, traversalTokenStart decl) ::
      u32DeclarationRows (S index) rest ++
      u32ExpressionRows (S index + List.length rest) terminal
  end.

Local Lemma u32_inventory_at_boundary decls terminal offset :
  (offset <= List.length decls)%nat ->
  u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
    u32DeclarationRows 0 (firstn offset decls) ++
    u32ExpressionRows offset (u32BoundaryExpression (skipn offset decls) terminal) ++
    u32AfterBoundaryRows offset (skipn offset decls) terminal.
Proof.
  intro Hbound.
  assert (Hlength : List.length (firstn offset decls) = offset).
  { rewrite length_firstn. lia. }
  pose proof (u32_declaration_rows_app 0 (firstn offset decls) (skipn offset decls)) as Hrows.
  rewrite firstn_skipn, Hlength, Nat.add_0_l in Hrows.
  pose proof (length_skipn offset decls) as Hsuffix.
  rewrite Hrows, <- app_assoc.
  destruct (skipn offset decls) as [|decl rest] eqn:Hrest; simpl in Hsuffix.
  - cbn [u32BoundaryExpression u32AfterBoundaryRows u32DeclarationRows].
    assert (offset = List.length decls) as -> by lia. now rewrite app_nil_r.
  - cbn [u32BoundaryExpression u32AfterBoundaryRows u32DeclarationRows].
    replace (S offset + List.length rest)%nat with (List.length decls) by lia.
    now rewrite <- app_assoc.
Qed.

(* For every expression refusal, preserve the exact completed prefix and
   the complete pending inventory. A literal has no observation row.
   The cut still retains every pending read, operation and bind. *)
Theorem u32_body_expression_observation_cut decls terminal error q :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  u32RefusalSite error = Some q ->
  exists offset reached prefix path local before after,
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix /\
    U32RefusalPath (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path error /\
    q = u32ExtendSite (traversalStatement offset) path /\
    u32ReachedEvents (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path = Some local /\
    u32ObservationCut (u32BoundaryExpression (skipn offset decls) terminal) path =
      Some (before, after) /\
    u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
      flat_map u32BodyEventRow (prefix ++ local) ++
      map (fun p => inl (u32ExtendSite (traversalStatement offset) p)) after ++
      u32AfterBoundaryRows offset (skipn offset decls) terminal.
Proof.
  intros Hrefused Hsite.
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ Hrefused)
    as (offset & reached & prefix & Hbound & Hprefix & Hstop & _).
  assert (Hpath : exists path,
    U32RefusalPath (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path error).
  { inversion Hstop; subst; simpl; eauto; discriminate. }
  destruct Hpath as [path Hpath].
  destruct (u32_reached_events_total _ _ _ _ _ Hpath) as [local Hlocal].
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hpath Hlocal)
    as (before & after & Hcut & Hpartition & Hsites & _).
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath) as (_ & _ & _ & Hq).
  rewrite Hsite in Hq. injection Hq as Hq.
  exists offset, reached, prefix, path, local, before, after.
  split; [exact Hprefix|]. split; [exact Hpath|]. split; [exact Hq|].
  split; [exact Hlocal|]. split; [exact Hcut|].
  rewrite (u32_inventory_at_boundary _ _ _ Hbound), flat_map_app,
    (u32_checked_prefix_rows _ _ _ _ _ Hprefix),
    (u32_body_expression_rows _ _ _ Hsites).
  unfold u32ExpressionRows. rewrite Hpartition, map_app.
  now rewrite <- !app_assoc.
Qed.

(* A duplicate refuses before its RHS. The pending rows therefore start
   with the entire RHS inventory, followed by the duplicate's own bind
   row at its original token and every later row. *)
Theorem u32_body_duplicate_observation_cut decls terminal name :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseDuplicate name) ->
  exists offset reached prefix duplicate rest prior,
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix /\
    skipn offset decls = duplicate :: rest /\
    traversalName duplicate = name /\
    traversalLookup reached name = Some prior /\
    u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
      flat_map u32BodyEventRow prefix ++
      u32ExpressionRows offset (traversalExpressionRhs duplicate) ++
      u32AfterBoundaryRows offset (duplicate :: rest) terminal.
Proof.
  intro Hrefused.
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ Hrefused)
    as (offset & reached & prefix & Hbound & Hprefix & Hstop & _).
  assert (Hduplicate : exists duplicate rest prior,
    skipn offset decls = duplicate :: rest /\
    traversalName duplicate = name /\ traversalLookup reached name = Some prior).
  { destruct (skipn offset decls) as [|decl tail]; inversion Hstop; subst;
      try solve [match goal with
      | Hpath : U32RefusalPath _ _ _ _ (TraverseDuplicate _) |- _ =>
          destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath)
            as (focus & _ & Hhere & _);
          inversion Hhere
      end].
    exists decl, tail, prior. auto. }
  destruct Hduplicate as (duplicate & rest & prior & Hsuffix & Hname & Hprior).
  exists offset, reached, prefix, duplicate, rest, prior.
  split; [exact Hprefix|]. split; [exact Hsuffix|].
  split; [exact Hname|]. split; [exact Hprior|].
  rewrite (u32_inventory_at_boundary _ _ _ Hbound),
    (u32_checked_prefix_rows _ _ _ _ _ Hprefix), Hsuffix.
  reflexivity.
Qed.

(* For an operation the pending inventory begins at that exact site. *)
Corollary u32_body_operation_observation_cut decls terminal q op a b z :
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
  destruct (u32_body_expression_observation_cut _ _ _ _ H eq_refl)
    as (offset & reached & prefix & path & local & before & after &
      Hprefix & Hpath & Hq & Hlocal & Hcut & Hrows).
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath)
    as (focus & Hfocus & Hhere & _).
  assert (Hbinary : exists l r,
    u32AtPath (u32BoundaryExpression (skipn offset decls) terminal) path =
      Some (TraverseBinary op l r)).
  { inversion Hhere; subst. eauto. }
  destruct Hbinary as (l & r & Hbinary).
  destruct (u32_operation_cut_starts_at_failure _ _ _ _ _ _ _ Hbinary Hcut)
    as [late ->].
  cbn [map] in Hrows. rewrite <- Hq in Hrows.
  exists offset, reached, prefix, path, local,
    (map (fun p => inl (u32ExtendSite (traversalStatement offset) p)) late ++
     u32AfterBoundaryRows offset (skipn offset decls) terminal).
  split; [exact Hprefix|]. split; [exact Hpath|].
  split; [exact Hlocal|exact Hrows].
Qed.

Print Assumptions u32_body_expression_observation_cut.
Print Assumptions u32_body_duplicate_observation_cut.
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

(* In the failed RHS, the checked read of a is observable. The
   oversized literal itself contributes no row, so its enclosing
   calculation is the first pending observation. *)
Local Definition oversizedRhs :=
  TraverseBinary TraverseSubtract (TraverseName "a"%string) (TraverseNumber (2^32)).

Example u32_body_cut_at_literal :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix; traversalDecl "b"%string 11 oversizedRhs]
    (TraverseNumber 0) = TraverseFailure
      (TraverseLiteralRange (1%nat, [RightOperand]) (2^32)) /\
  u32ObservationCut oversizedRhs [RightOperand] = Some ([[LeftOperand]], [[]]) /\
  u32AfterBoundaryRows 1 [traversalDecl "b"%string 11 oversizedRhs] (TraverseNumber 0) =
    [inr (1%nat, 11%nat)].
Proof. repeat split; reflexivity. Qed.

(* Unlike a literal, the refused read occupies the first pending row. *)
Local Definition unboundReturn :=
  TraverseBinary TraverseMultiply (TraverseName "missing"%string) (TraverseNumber 0).

Example u32_body_cut_at_unbound_read :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix] unboundReturn =
    TraverseFailure (TraverseUnbound (1%nat, [LeftOperand]) "missing"%string) /\
  u32ObservationCut unboundReturn [LeftOperand] = Some ([], [[LeftOperand]; []]).
Proof. split; reflexivity. Qed.

(* The duplicate prevents both the failing RHS read and its bind. The
   earlier bind and the duplicate have distinct source identities. *)
Local Definition duplicateDecl := traversalDecl "a"%string 37 unboundReturn.

Example u32_body_cut_before_duplicate_rhs :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix; duplicateDecl] (TraverseNumber 0) =
    TraverseFailure (TraverseDuplicate "a"%string) /\
  u32DeclarationRows 0 [u32BodyPrefix; duplicateDecl] =
    [inr (0%nat, 2%nat); inl (1%nat, [LeftOperand]); inl (1%nat, []); inr (1%nat, 37%nat)].
Proof. split; reflexivity. Qed.
