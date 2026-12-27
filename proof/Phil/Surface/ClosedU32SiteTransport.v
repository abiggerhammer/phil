From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents.
Import ListNotations.
Open Scope list_scope.

(* Moving an expression changes its occurrence sites. Read records still
   identify the original declarations, and calculation sites still identify
   the left and right operand occurrences in that order. *)
Definition u32TransportEvent (move : TraversalSite -> TraversalSite)
    (event : TraversalEvent) : TraversalEvent :=
  match event with
  | TraverseRead site name binding => TraverseRead (move site) name binding
  | TraverseCalc site leftSite rightSite op a b z =>
      TraverseCalc (move site) (move leftSite) (move rightSite) op a b z
  | other => other
  end.

Definition u32TransportRefusal (move : TraversalSite -> TraversalSite)
    (error : TraversalRefusal) : TraversalRefusal :=
  match error with
  | TraverseUnbound site name => TraverseUnbound (move site) name
  | TraverseLiteralRange site z => TraverseLiteralRange (move site) z
  | TraverseOperationRange site op a b z =>
      TraverseOperationRange (move site) op a b z
  | TraverseDuplicate _ => error
  end.

Definition u32TransportResult move (result : TraversalResult) : TraversalResult :=
  {| traversalNumber := traversalNumber result;
     traversalAlias := traversalAlias result;
     traversalEvents := map (u32TransportEvent move) (traversalEvents result) |}.

Definition u32TransportOutcome move (outcome : TraversalOutcome TraversalResult)
    : TraversalOutcome TraversalResult :=
  match outcome with
  | TraverseSuccess result => TraverseSuccess (u32TransportResult move result)
  | TraverseFailure error => TraverseFailure (u32TransportRefusal move error)
  end.

Theorem u32_expression_site_transport env e move p :
  (forall site direction,
    move (traversalChild site direction) = traversalChild (move site) direction) ->
  traversalExpression env (move p) e =
    u32TransportOutcome move (traversalExpression env p e).
Proof.
  intros Hchild. revert p.
  induction e as [z|name|inner IH|op l IHl r IHr]; intro p;
    cbn [traversalExpression].
  - now destruct (traversalInRange z).
  - now destruct (env name).
  - rewrite <- Hchild. apply IH.
  - rewrite <- !Hchild, IHl, IHr.
    destruct (traversalExpression env (traversalChild p LeftOperand) l) as [left|];
      [|reflexivity].
    destruct (traversalExpression env (traversalChild p RightOperand) r) as [right|];
      [|reflexivity].
    cbn [u32TransportOutcome traversalThen u32TransportResult
      traversalNumber traversalEvents].
    destruct (NumericSemantics.decidePlainInteger true true true
      (traversalInRange (traversalMath op
        (traversalNumber left) (traversalNumber right))));
      cbn [u32TransportOutcome u32TransportResult u32TransportRefusal traversalEvents];
      try reflexivity.
    unfold u32TransportResult. cbn [traversalEvents traversalNumber traversalAlias].
    now rewrite !map_app.
Qed.

(* Prefix a subtree at a fresh containing site. The relative path remains
   intact, even when the new site belongs to a different statement. *)
Definition u32PlaceAt (root : TraversalSite) (relative : TraversalSite) :=
  u32PathSite root (snd relative).

Lemma u32_place_at_child root site direction :
  u32PlaceAt root (traversalChild site direction) =
    traversalChild (u32PlaceAt root site) direction.
Proof.
  unfold u32PlaceAt, u32PathSite, traversalChild. simpl. now rewrite app_assoc.
Qed.

Lemma u32_place_at_statement root index :
  u32PlaceAt root (traversalStatement index) = root.
Proof. apply u32_path_site_nil. Qed.

Corollary u32_expression_place_at env e root index :
  traversalExpression env root e =
    u32TransportOutcome (u32PlaceAt root)
      (traversalExpression env (traversalStatement index) e).
Proof.
  rewrite <- (u32_place_at_statement root index) at 1.
  apply u32_expression_site_transport. apply u32_place_at_child.
Qed.

Theorem u32_reached_events_site_transport env e path move p :
  (forall site direction,
    move (traversalChild site direction) = traversalChild (move site) direction) ->
  u32ReachedEvents env (move p) e path =
    option_map (map (u32TransportEvent move)) (u32ReachedEvents env p e path).
Proof.
  intros Hchild. revert p e.
  induction path as [|direction rest IH]; intros p e.
  - destruct e as [z|name|inner|op l r]; cbn [u32ReachedEvents]; try reflexivity.
    rewrite <- !Hchild, !u32_expression_site_transport by exact Hchild.
    destruct (traversalExpression env (traversalChild p LeftOperand) l) as [left|];
      [|reflexivity].
    destruct (traversalExpression env (traversalChild p RightOperand) r) as [right|];
      [|reflexivity].
    cbn [u32TransportOutcome option_map].
    unfold u32TransportResult. cbn [traversalEvents]. now rewrite map_app.
  - destruct direction; destruct e as [z|name|inner|op l r];
      cbn [u32ReachedEvents]; try reflexivity.
    + rewrite <- Hchild. apply IH.
    + rewrite <- Hchild. apply IH.
    + rewrite <- !Hchild, u32_expression_site_transport, IH by exact Hchild.
      destruct (traversalExpression env (traversalChild p LeftOperand) l) as [left|];
        [|reflexivity].
      destruct (u32ReachedEvents env (traversalChild p RightOperand) r rest) as [events|];
        [|reflexivity].
      cbn [u32TransportOutcome option_map].
      unfold u32TransportResult. cbn [traversalEvents]. now rewrite map_app.
Qed.

(* For a witnessed first refusal, relocation preserves both its precise
   diagnostic and the ordered observations of the successful operands. *)
Theorem u32_first_refusal_place_at env e root index path error :
  U32RefusalPath env (traversalStatement index) e path error ->
  U32RefusalPath env root e path (u32TransportRefusal (u32PlaceAt root) error) /\
  u32ReachedEvents env root e path =
    option_map (map (u32TransportEvent (u32PlaceAt root)))
      (u32ReachedEvents env (traversalStatement index) e path).
Proof.
  intro Hpath. split.
  - (* Keep the relative path by transporting the witnessing derivation. *)
    assert (Hmove : forall p body failing why,
      U32RefusalPath env p body failing why ->
      forall move,
        (forall site d, move (traversalChild site d) = traversalChild (move site) d) ->
        U32RefusalPath env (move p) body failing (u32TransportRefusal move why)).
    { intros p body failing why H. induction H; intros move Hchild.
      - constructor. destruct H as [z Hz|name Hname|op l r lv rv Hl Hr Hrange].
        + now constructor.
        + now constructor.
        + cbn [u32TransportRefusal].
          eapply (u32_here_operation _ _ _ _ _
            (u32TransportResult move lv) (u32TransportResult move rv)).
          * rewrite <- Hchild, u32_expression_site_transport by exact Hchild. now rewrite Hl.
          * rewrite <- Hchild, u32_expression_site_transport by exact Hchild. now rewrite Hr.
          * exact Hrange.
      - constructor. rewrite <- Hchild. now apply IHU32RefusalPath.
      - constructor. rewrite <- Hchild. now apply IHU32RefusalPath.
      - eapply u32_path_right with (left := u32TransportResult move left).
        + rewrite <- Hchild, u32_expression_site_transport by exact Hchild. now rewrite H.
        + rewrite <- Hchild. now apply IHU32RefusalPath. }
    rewrite <- (u32_place_at_statement root index) at 1.
    eapply Hmove; [exact Hpath|apply u32_place_at_child].
  - rewrite <- (u32_place_at_statement root index) at 1.
    apply u32_reached_events_site_transport. apply u32_place_at_child.
Qed.

Open Scope Z_scope.
Open Scope string_scope.

Local Definition limitBinding : TraversalBinding :=
  {| traversalBinder := (2%nat, 17%nat);
     traversalRhs := traversalStatement 2;
     traversalRoot := NamedRoot "limit";
     traversalValue := 4294967295 |}.

Local Definition limitEnv := traversalInsert traversalEmpty "limit" limitBinding.
Local Definition nestedSite : TraversalSite := (8%nat, [RightOperand; ThroughGroup]).
Local Definition cancelledOverflow :=
  TraverseBinary TraverseSubtract
    (TraverseBinary TraverseAdd (TraverseName "limit") (TraverseNumber 1))
    (TraverseNumber 1).

Example u32_placed_grouped_read_keeps_binder :
  traversalExpression limitEnv nestedSite (TraverseGroup (TraverseName "limit")) =
  TraverseSuccess
    {| traversalNumber := 4294967295; traversalAlias := Some limitBinding;
       traversalEvents := [TraverseRead (8%nat, [RightOperand; ThroughGroup; ThroughGroup])
         "limit" limitBinding] |}.
Proof. reflexivity. Qed.

Example u32_placed_cancellation_keeps_first_overflow :
  traversalExpression limitEnv nestedSite cancelledOverflow =
    TraverseFailure
      (TraverseOperationRange (8%nat, [RightOperand; ThroughGroup; LeftOperand])
        TraverseAdd 4294967295 1 4294967296) /\
  u32ReachedEvents limitEnv nestedSite cancelledOverflow [LeftOperand] =
    Some [TraverseRead (8%nat, [RightOperand; ThroughGroup; LeftOperand; LeftOperand])
      "limit" limitBinding].
Proof. split; reflexivity. Qed.

Print Assumptions u32_expression_site_transport.
Print Assumptions u32_expression_place_at.
Print Assumptions u32_reached_events_site_transport.
Print Assumptions u32_first_refusal_place_at.
Print Assumptions u32_placed_grouped_read_keeps_binder.
Print Assumptions u32_placed_cancellation_keeps_first_overflow.
