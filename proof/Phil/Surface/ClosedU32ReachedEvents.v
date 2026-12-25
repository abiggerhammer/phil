From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OperandOrigin ClosedU32PrefixReplay ClosedU32RefusalPrefix.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* #2077 N1-A. A failed expression does not export a partial event list.
   Nevertheless its unique reached refusal path determines precisely the
   successful child events completed before the refusal, in evaluation
   order. This diagnostic projection is defined only for use with a
   witnessed refusal path; it is not a second arithmetic evaluator and
   does not introduce partial output in the actual traversal. *)

Fixpoint u32ReachedEvents (env : TraversalMap) (p : TraversalSite)
    (e : TraversalExpr) (path : list TraversalDirection) {struct path}
    : option (list TraversalEvent) :=
  match path, e with
  | [], TraverseBinary _ l r =>
      match traversalExpression env (traversalChild p LeftOperand) l,
            traversalExpression env (traversalChild p RightOperand) r with
      | TraverseSuccess lv, TraverseSuccess rv =>
          Some (traversalEvents lv ++ traversalEvents rv)
      | _, _ => None
      end
  | [], TraverseNumber _ | [], TraverseName _ => Some []
  | ThroughGroup :: rest, TraverseGroup child =>
      u32ReachedEvents env (traversalChild p ThroughGroup) child rest
  | LeftOperand :: rest, TraverseBinary _ l _ =>
      u32ReachedEvents env (traversalChild p LeftOperand) l rest
  | RightOperand :: rest, TraverseBinary _ l r =>
      match traversalExpression env (traversalChild p LeftOperand) l,
            u32ReachedEvents env (traversalChild p RightOperand) r rest with
      | TraverseSuccess lv, Some events => Some (traversalEvents lv ++ events)
      | _, _ => None
      end
  | _, _ => None
  end.

Theorem u32_reached_events_total env p e path error :
  U32RefusalPath env p e path error ->
  exists events, u32ReachedEvents env p e path = Some events.
Proof.
  intro H. induction H.
  - destruct H; simpl.
    + eauto.
    + eauto.
    + rewrite H, H0. eauto.
  - exact IHU32RefusalPath.
  - exact IHU32RefusalPath.
  - destruct IHU32RefusalPath as [events Hevents].
    simpl. rewrite H, Hevents. eauto.
Qed.

Theorem u32_reached_events_valid env p e path error events :
  TraversalWellTyped env ->
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  Forall TraversalEventValid events.
Proof.
  intros Htyped Hpath. revert events.
  induction Hpath; intros events Hevents.
  - destruct H; simpl in Hevents.
    + inversion Hevents. constructor.
    + inversion Hevents. constructor.
    + rewrite H, H0 in Hevents. inversion Hevents; subst.
      pose proof (traversal_expression_typed _ _ _ _ Htyped H) as [_ [Hl _]].
      pose proof (traversal_expression_typed _ _ _ _ Htyped H0) as [_ [Hr _]].
      now apply Forall_app.
  - now apply IHHpath.
  - now apply IHHpath.
  - simpl in Hevents. rewrite H in Hevents.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
      as [rest|] eqn:Hrest; [|discriminate].
    inversion Hevents; subst.
    pose proof (traversal_expression_typed _ _ _ _ Htyped H) as [_ [Hl _]].
    apply Forall_app. split; [exact Hl|]. now apply IHHpath.
Qed.

(* Every retained read or calculation has its original exact AST
   occurrence and operands, even in a failed enclosing expression. *)
Theorem u32_reached_events_exact_origin env p e path error events event :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  In event events ->
  U32ExpressionEventOrigin env p e event.
Proof.
  intro Hpath. revert events event.
  induction Hpath; intros events event Hevents Hin.
  - destruct H; simpl in Hevents.
    + inversion Hevents; subst. contradiction.
    + inversion Hevents; subst. contradiction.
    + rewrite H, H0 in Hevents. inversion Hevents; subst.
      apply in_app_or in Hin as [Hin|Hin].
      * apply u32_expression_origin_left.
        eapply u32_expression_event_origin; eauto.
      * apply u32_expression_origin_right.
        eapply u32_expression_event_origin; eauto.
  - apply u32_expression_origin_group. eapply IHHpath; eauto.
  - apply u32_expression_origin_left. eapply IHHpath; eauto.
  - simpl in Hevents. rewrite H in Hevents.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
      as [rest|] eqn:Hrest; [|discriminate].
    inversion Hevents; subst. apply in_app_or in Hin as [Hin|Hin].
    + apply u32_expression_origin_left.
      eapply u32_expression_event_origin; eauto.
    + apply u32_expression_origin_right. eapply IHHpath; eauto.
Qed.

(* No calculation at the rejecting occurrence can be included, even
   with forged operands or a representable replacement result. *)
Theorem u32_reached_events_no_refused_calc env p e path q op a b z events
    lp rp operator leftValue rightValue result :
  U32RefusalPath env p e path (TraverseOperationRange q op a b z) ->
  u32ReachedEvents env p e path = Some events ->
  ~ In (TraverseCalc q lp rp operator leftValue rightValue result) events.
Proof.
  intros Hpath Hevents Hin.
  pose proof (u32_reached_events_exact_origin _ _ _ _ _ _ _ Hpath Hevents Hin) as Ho.
  simpl in Ho.
  destruct Ho as (other & l & r & lv & rv & Hsite & Hsub & Hlp & Hrp &
                  Hl & Hr & Ha & Hb & Hresult & Hrange).
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath)
    as (sub & Hsub' & Hhere & Hrefsite).
  simpl in Hrefsite. injection Hrefsite as Hq.
  assert (other = path) by (apply (u32_path_site_injective p); congruence).
  subst other. rewrite Hsub in Hsub'. inversion Hsub'; subst sub.
  inversion Hhere; subst.
  assert (lv = left) by congruence.
  assert (rv = right) by congruence.
  subst lv rv. congruence.
Qed.

(* Witness selection is unique even if equal-valued reads or operations
   occur at distinct positions. The projected list does not include the
   rejecting operation, which never produced a TraverseCalc event. *)
Theorem u32_failure_unique_reached_events env p e error :
  traversalExpression env p e = TraverseFailure error <->
  exists path events,
    U32RefusalPath env p e path error /\
    u32ReachedEvents env p e path = Some events /\
    (forall other alt,
       U32RefusalPath env p e other error ->
       u32ReachedEvents env p e other = Some alt ->
       other = path /\ alt = events).
Proof.
  split.
  - intro H.
    destruct (u32_refusal_path_complete _ _ _ _ H) as [path Hpath].
    destruct (u32_reached_events_total _ _ _ _ _ Hpath) as [events Hevents].
    exists path, events. split; [exact Hpath|]. split; [exact Hevents|].
    intros other alt Hother Halt.
    assert (other = path) by (eapply u32_refusal_path_unique; eauto).
    subst other. split; [reflexivity|congruence].
  - intros (path & events & Hpath & _).
    now apply (u32_refusal_path_sound _ _ _ path).
Qed.

(* Replacing unvisited right operands changes neither the refusal nor
   even the ordered successful-child events preceding it. *)
Theorem u32_reached_events_skipped_rights env p e path error replacement :
  U32RefusalPath env p e path error ->
  exists altered,
    u32ReplaceSkippedRights e path replacement = Some altered /\
    U32RefusalPath env p altered path error /\
    u32ReachedEvents env p altered path = u32ReachedEvents env p e path.
Proof.
  intro H. induction H.
  - exists e. simpl. repeat split. now constructor.
  - destruct IHU32RefusalPath as (altered & Ha & Hp & Hevents).
    exists (TraverseGroup altered). simpl. rewrite Ha.
    repeat split; auto. now constructor.
  - destruct IHU32RefusalPath as (altered & Ha & Hp & Hevents).
    exists (TraverseBinary op altered replacement). simpl. rewrite Ha.
    repeat split; auto. now constructor.
  - destruct IHU32RefusalPath as (altered & Ha & Hp & Hevents).
    exists (TraverseBinary op l altered). simpl. rewrite Ha, Hevents.
    repeat split; auto. eapply u32_path_right; eauto.
Qed.

(* Combine the reached lexical prefix with the successful children of
   the actual failing RHS or terminal expression. The ordering is the
   checked declarations followed by the expression frontier. *)
Theorem u32_closed_operation_failure_reached_events decls terminal q op a b z :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange q op a b z) ->
  exists offset reached prefix path events,
    U32CheckedPrefix [] 0 (firstn offset decls) reached prefix /\
    U32RefusalPath (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path
      (TraverseOperationRange q op a b z) /\
    u32ReachedEvents (traversalLookup reached) (traversalStatement offset)
      (u32BoundaryExpression (skipn offset decls) terminal) path = Some events /\
    Forall TraversalEventValid (prefix ++ events).
Proof.
  intro H.
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ H)
    as (offset & reached & prefix & Hbound & Hp & Hstop & Htyped & Hprefix & _).
  pose proof (u32_boundary_operation_refusal _ _ _ _ _ _ _ _ _ Hstop) as Hfailed.
  destruct (u32_refusal_path_complete _ _ _ _ Hfailed) as [path Hpath].
  destruct (u32_reached_events_total _ _ _ _ _ Hpath) as [events Hevents].
  exists offset, reached, prefix, path, events.
  split; [exact Hp|]. split; [exact Hpath|]. split; [exact Hevents|].
  apply Forall_app. split; [exact Hprefix|].
  eapply u32_reached_events_valid; eauto.
Qed.

Open Scope string_scope.
Definition u32ReachedFixtureA : TraversalBinding :=
  {| traversalBinder := (0%nat, 3%nat); traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "a"; traversalValue := 0 |}.
Definition u32ReachedFixtureB : TraversalBinding :=
  {| traversalBinder := (1%nat, 15%nat); traversalRhs := traversalStatement 1;
     traversalRoot := NamedRoot "b"; traversalValue := 2^32-1 |}.
Definition u32ReachedFixtureEnv : TraversalMap :=
  traversalInsert (traversalInsert traversalEmpty "a" u32ReachedFixtureA)
    "b" u32ReachedFixtureB.
Definition u32ReachedFixture :=
  TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd (TraverseName "a")
      (TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 1)))
    (TraverseName "unvisited").
Definition u32ReachedFixtureSite := traversalStatement 2.
Definition u32ReachedFixturePath := [LeftOperand; RightOperand].
Definition u32ReachedFixtureError :=
  TraverseOperationRange (u32PathSite u32ReachedFixtureSite u32ReachedFixturePath)
    TraverseAdd (2^32-1) 1 (2^32).

Example u32_reached_fixture_exact_refusal :
  traversalExpression u32ReachedFixtureEnv u32ReachedFixtureSite u32ReachedFixture =
    TraverseFailure u32ReachedFixtureError.
Proof. reflexivity. Qed.

Example u32_reached_fixture_exact_order :
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath =
    Some [TraverseRead (u32PathSite u32ReachedFixtureSite [LeftOperand; LeftOperand])
             "a" u32ReachedFixtureA;
          TraverseRead (u32PathSite u32ReachedFixtureSite
             [LeftOperand; RightOperand; LeftOperand]) "b" u32ReachedFixtureB].
Proof. reflexivity. Qed.
