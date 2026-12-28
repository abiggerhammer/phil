From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32OccurrenceIdentity ClosedU32ObservationFrontier
  ClosedU32BodyObservationCut ClosedU32RefusalPath ClosedU32PrefixReplay
  ClosedU32RefusalPrefix ClosedU32ReachedEvents ClosedU32BodyRefusal.
Import ListNotations.
Open Scope list_scope.

(* A source row has a statement ordinal even when its byte offset is
   shared with another row. Expression and binder identities use the
   existing, disjoint spellings. *)
Local Definition statement (row : U32BodyObservation) : nat :=
  match row with
  | inl site => fst site
  | inr binder => fst binder
  end.

Definition u32BodyRowIdentity (row : U32BodyObservation) : string :=
  match row with
  | inl site => u32ExpressionIdentity site
  | inr binder => u32BinderIdentity binder
  end.

Lemma u32_body_row_identity_injective left right :
  u32BodyRowIdentity left = u32BodyRowIdentity right -> left = right.
Proof.
  destruct left as [site|binder], right as [otherSite|otherBinder]; simpl.
  - intro H. now apply u32_expression_identity_injective in H; subst.
  - intro H. symmetry in H. now apply u32_binder_expression_namespaces in H.
  - intro H. now apply u32_binder_expression_namespaces in H.
  - intro H. now apply u32_binder_identity_injective in H; subst.
Qed.

Local Lemma expression_row_statement index expr row :
  In row (u32ExpressionRows index expr) -> statement row = index.
Proof.
  unfold u32ExpressionRows. intros [path [<- _]]%in_map_iff. reflexivity.
Qed.

Local Lemma expression_rows_nodup index expr :
  NoDup (u32ExpressionRows index expr).
Proof.
  unfold u32ExpressionRows.
  apply u32_nodup_map_inj.
  - intros p q H. now injection H.
  - apply u32_observation_paths_nodup.
Qed.

(* This inventory is defined on syntax, so the uniqueness guarantee
   includes rows that a refusal prevents the traversal from reaching. *)
Theorem u32_body_rows_nodup index decls terminal :
  NoDup (u32DeclarationRows index decls ++
    u32ExpressionRows (index + List.length decls) terminal) /\
  Forall (fun row => (index <= statement row)%nat)
    (u32DeclarationRows index decls ++
      u32ExpressionRows (index + List.length decls) terminal).
Proof.
  revert index. induction decls as [|decl rest IH]; intro index.
  - simpl. rewrite Nat.add_0_r. split; [apply expression_rows_nodup|].
    apply Forall_forall. intros row Hrow.
    now rewrite (expression_row_statement _ _ _ Hrow).
  - simpl u32DeclarationRows. simpl List.length.
    replace (index + S (List.length rest))%nat with
      (S index + List.length rest)%nat by lia.
    rewrite <- app_assoc.
    specialize (IH (S index)) as [Hunique Hlater].
    rewrite Forall_forall in Hlater.
    split.
    + apply NoDup_app.
      * apply expression_rows_nodup.
      * constructor; [|exact Hunique].
        intro Hbind. specialize (Hlater _ Hbind). simpl in Hlater. lia.
      * intros row Hrow Hrest.
        pose proof (expression_row_statement _ _ _ Hrow) as Hindex.
        destruct Hrest as [Hbind|Htail].
        -- subst row. unfold u32ExpressionRows in Hrow.
           apply in_map_iff in Hrow as [path [Hkind _]]. discriminate.
        -- specialize (Hlater _ Htail). rewrite Hindex in Hlater. lia.
    + apply Forall_app. split.
      * apply Forall_forall. intros row Hrow.
        now rewrite (expression_row_statement _ _ _ Hrow).
      * constructor; [simpl; lia|].
        apply Forall_forall. intros row Hrow. specialize (Hlater _ Hrow). lia.
Qed.

Theorem u32_body_rendered_rows_nodup index decls terminal :
  NoDup (map u32BodyRowIdentity (u32DeclarationRows index decls ++
    u32ExpressionRows (index + List.length decls) terminal)).
Proof.
  apply u32_nodup_map_inj; [apply u32_body_row_identity_injective|].
  exact (proj1 (u32_body_rows_nodup index decls terminal)).
Qed.

(* Success realizes every syntactic row in order, including binds at
   their exact declaration site. Together with the refusal cut, this
   accounts for body rows on either outcome of the closed traversal. *)
Local Lemma u32_reconstructed_body_rows bindings index decls terminal events :
  traversalReconstruct bindings index decls terminal = TraverseSuccess events ->
  flat_map u32BodyEventRow events =
    u32DeclarationRows index decls ++ u32ExpressionRows (index + List.length decls) terminal.
Proof.
  revert bindings index events.
  induction decls as [|decl rest IH]; intros bindings index events Hsuccess; simpl in Hsuccess.
  - destruct (traversalExpression (traversalLookup bindings) (traversalStatement index) terminal)
      as [result|] eqn:Hexpression; [|discriminate].
    injection Hsuccess as <-.
    unfold traversalReturnEvents. rewrite flat_map_app, Nat.add_0_r.
    cbn [u32BodyEventRow flat_map u32EventSite u32DeclarationRows].
    rewrite app_nil_r. apply u32_body_expression_rows.
    exact (u32_expression_observation_paths _ _ _ _ Hexpression).
  - destruct (traversalLookup bindings (traversalName decl)); [discriminate|].
    destruct (traversalExpression (traversalLookup bindings) (traversalStatement index)
      (traversalExpressionRhs decl)) as [result|] eqn:Hexpression; [|discriminate].
    cbn [traversalThen] in Hsuccess.
    destruct (traversalReconstruct
      ((traversalName decl, traversalBindingOf index decl result) :: bindings)
      (S index) rest terminal) as [tail|] eqn:Htail; [|discriminate].
    injection Hsuccess as <-.
    unfold traversalLetEvents.
    rewrite !flat_map_app, (u32_body_expression_rows _ _ _
      (u32_expression_observation_paths _ _ _ _ Hexpression)), (IH _ _ _ Htail).
    cbn [u32DeclarationRows flat_map u32BodyEventRow traversalBindingOf traversalBinder List.length].
    replace (index + S (List.length rest))%nat with (S index + List.length rest)%nat by lia.
    rewrite <- !app_assoc. reflexivity.
Qed.

Theorem u32_closed_success_body_rows decls terminal events :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events ->
  flat_map u32BodyEventRow events =
    u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal.
Proof.
  rewrite traversal_closed_plan_agrees. intro Hsuccess.
  exact (u32_reconstructed_body_rows [] 0 decls terminal events Hsuccess).
Qed.

(* An inventory cut excludes a pending identity even if a completed
   operation or binder has the same value or spelling in source. *)
Theorem u32_body_pending_identity_excluded decls terminal completed pending identity :
  u32DeclarationRows 0 decls ++ u32ExpressionRows (List.length decls) terminal =
    flat_map u32BodyEventRow completed ++ pending ->
  In identity (map u32BodyRowIdentity pending) ->
  ~ In identity (map u32BodyRowIdentity (flat_map u32BodyEventRow completed)).
Proof.
  intros Hcut Hpending.
  pose proof (u32_body_rendered_rows_nodup 0 decls terminal) as Hunique.
  rewrite Nat.add_0_l, Hcut, map_app in Hunique.
  exact (u32_cut_nodup_disjoint _ _ _ Hunique Hpending).
Qed.

Corollary u32_closed_operation_pending_identity_excluded decls terminal q op a b z :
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
      flat_map u32BodyEventRow (prefix ++ local) ++ inl q :: pending /\
    (forall row, In row (inl q :: pending) ->
      ~ In (u32BodyRowIdentity row)
           (map u32BodyRowIdentity (flat_map u32BodyEventRow (prefix ++ local)))).
Proof.
  intro Hfailure.
  destruct (u32_body_operation_observation_cut _ _ _ _ _ _ _ Hfailure)
    as (offset & reached & prefix & path & local & pending &
      Hprefix & Hpath & Hlocal & Hcut).
  exists offset, reached, prefix, path, local, pending.
  split; [exact Hprefix|]. split; [exact Hpath|].
  split; [exact Hlocal|]. split; [exact Hcut|].
  intros row Hrow.
  eapply u32_body_pending_identity_excluded; [exact Hcut|].
  now apply in_map.
Qed.

Print Assumptions u32_body_rendered_rows_nodup.
Print Assumptions u32_closed_success_body_rows.
Print Assumptions u32_body_pending_identity_excluded.
Print Assumptions u32_closed_operation_pending_identity_excluded.

(* Deliberately reuse a declaration offset and expression path. Neither
   reuse aliases an earlier row, even though the second RHS will fail. *)
Local Definition reusedOffsetOverflow :=
  traversalDecl "b"%string 2
    (TraverseBinary TraverseSubtract
      (TraverseBinary TraverseAdd (TraverseName "a"%string) (TraverseNumber 1))
      (TraverseNumber 1)).

Example u32_refusing_body_shared_offset_identities :
  let decls := [u32BodyPrefix; reusedOffsetOverflow] in
  traversalLower traversalEmpty 0 [] decls (TraverseName "a"%string) =
    TraverseFailure (TraverseOperationRange (1%nat, [LeftOperand])
      TraverseAdd (2^32-1) 1 (2^32)) /\
  NoDup (map u32BodyRowIdentity (u32DeclarationRows 0 decls ++
    u32ExpressionRows 2 (TraverseName "a"%string))).
Proof.
  cbn beta. split; [reflexivity|].
  exact (u32_body_rendered_rows_nodup 0 [u32BodyPrefix; reusedOffsetOverflow]
    (TraverseName "a"%string)).
Qed.

Example u32_success_body_keeps_each_read_and_bind :
  let terminal := TraverseBinary TraverseSubtract (TraverseName "a"%string)
    (TraverseName "b"%string) in
  match traversalLower traversalEmpty 0 []
    [u32BodyPrefix; traversalDecl "b"%string 2 (TraverseName "a"%string)] terminal with
  | TraverseSuccess events => flat_map u32BodyEventRow events =
      [inr (0%nat, 2%nat); inl (1%nat, []); inr (1%nat, 2%nat);
       inl (2%nat, [LeftOperand]); inl (2%nat, [RightOperand]); inl (2%nat, [])]
  | TraverseFailure _ => False
  end.
Proof. reflexivity. Qed.
