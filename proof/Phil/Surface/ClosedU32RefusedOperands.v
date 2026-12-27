From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32RefusalFocus
  ClosedU32OccurrenceIdentity ClosedU32AliasTrace.
Import ListNotations.
Open Scope list_scope.

(* The completed trace of a rejecting binary ends with the two
   successful operand traces, in order. Their sizes come from the
   static observation inventory once the rejecting subtree is known. *)
Definition u32RefusedOperandEvents (l r : TraversalExpr) (events : list TraversalEvent)
    : list TraversalEvent * list TraversalEvent :=
  let nl := List.length (u32ObservationPaths l) in
  let nr := List.length (u32ObservationPaths r) in
  let operands := skipn (List.length events - (nl + nr)) events in
  (firstn nl operands, skipn nl operands).

Local Lemma u32_success_event_count env p e result :
  traversalExpression env p e = TraverseSuccess result ->
  List.length (traversalEvents result) = List.length (u32ObservationPaths e).
Proof.
  intro H.
  pose proof (f_equal (@List.length _) (u32_expression_observation_paths _ _ _ _ H)) as Hcount.
  now rewrite !length_map in Hcount.
Qed.

Local Lemma u32_refused_operand_slices l r (before left right : list TraversalEvent) :
  List.length left = List.length (u32ObservationPaths l) ->
  List.length right = List.length (u32ObservationPaths r) ->
  u32RefusedOperandEvents l r (before ++ left ++ right) = (left, right).
Proof.
  intros Hl Hr. unfold u32RefusedOperandEvents. rewrite <- Hl, <- Hr, !length_app.
  replace (List.length before + (List.length left + List.length right)
           - (List.length left + List.length right))%nat
    with (List.length before) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn.
  rewrite firstn_app, firstn_all, Nat.sub_diag. simpl.
  now rewrite app_nil_r, skipn_app, skipn_all, Nat.sub_diag.
Qed.

(* Each diagnostic number and its own ordered event slice reconstruct
   the complete successful operand result, including the immediate
   alias. Earlier siblings and equal-valued reads in the other operand
   cannot be mistaken for that alias. *)
Theorem u32_operation_refusal_recovers_operands env p e path q op a b z events :
  U32RefusalPath env p e path (TraverseOperationRange q op a b z) ->
  u32ReachedEvents env p e path = Some events ->
  exists l r,
    u32AtPath e path = Some (TraverseBinary op l r) /\
    q = u32PathSite p path /\
    let '(levents, revents) := u32RefusedOperandEvents l r events in
    traversalExpression env (traversalChild q LeftOperand) l =
      TraverseSuccess {| traversalNumber := a; traversalAlias := u32AliasFromEvents levents;
                         traversalEvents := levents |} /\
    traversalExpression env (traversalChild q RightOperand) r =
      TraverseSuccess {| traversalNumber := b; traversalAlias := u32AliasFromEvents revents;
                         traversalEvents := revents |}.
Proof.
  intros Hpath Hevents.
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath)
    as (sub & Hsub & Hhere & Hsite).
  cbn in Hsite. injection Hsite as ->.
  assert (Hsplit : U32RefusalPath env p e (path ++ [])
                    (TraverseOperationRange (u32PathSite p path) op a b z) /\
                   u32ReachedEvents env p e (path ++ []) = Some events).
  { now rewrite app_nil_r. }
  destruct (proj1 (u32_refusal_focus_exact _ _ _ _ _ _ _ _ Hsub) Hsplit)
    as (before & inside & _ & _ & Hinside & ->).
  inversion Hhere as [| |operator l r left right Hl Hr Hrange]; subst.
  cbn [u32ReachedEvents] in Hinside. rewrite Hl, Hr in Hinside.
  injection Hinside as <-.
  exists l, r. split; [exact Hsub|]. split; [reflexivity|].
  rewrite u32_refused_operand_slices by (eapply u32_success_event_count; eassumption).
  pose proof (u32_success_alias_from_events _ _ _ _ Hl) as HleftAlias.
  pose proof (u32_success_alias_from_events _ _ _ _ Hr) as HrightAlias.
  rewrite Hl, Hr.
  destruct left, right; cbn in *; subst; split; reflexivity.
Qed.

Open Scope string_scope.
Open Scope Z_scope.

Local Definition bound index name value : TraversalBinding :=
  {| traversalBinder := (index, 0%nat); traversalRhs := traversalStatement index;
     traversalRoot := NamedRoot name; traversalValue := value |}.
Local Definition maxA := bound 0%nat "a" (2^32 - 1).
Local Definition maxB := bound 1%nat "b" (2^32 - 1).
Local Definition zero := bound 2%nat "zero" 0.
Local Definition fixtureEnv := traversalInsert
  (traversalInsert (traversalInsert traversalEmpty "a" maxA) "b" maxB) "zero" zero.
Local Definition fixtureSite := traversalStatement 3.
Local Definition rejectedSite := u32PathSite fixtureSite [RightOperand; ThroughGroup].
Local Definition fixtureLeft := TraverseGroup (TraverseName "a").
Local Definition fixtureRight := TraverseName "b".
Local Definition fixture := TraverseBinary TraverseMultiply (TraverseName "zero")
  (TraverseGroup (TraverseBinary TraverseAdd fixtureLeft fixtureRight)).

Example u32_refused_equal_values_preserve_distinct_aliases :
  let path := [RightOperand; ThroughGroup] in
  let error := TraverseOperationRange rejectedSite TraverseAdd
    (2^32 - 1) (2^32 - 1) ((2^32 - 1) + (2^32 - 1)) in
  traversalExpression fixtureEnv fixtureSite fixture = TraverseFailure error /\
  exists events,
    u32ReachedEvents fixtureEnv fixtureSite fixture path = Some events /\
    let '(levents, revents) := u32RefusedOperandEvents fixtureLeft fixtureRight events in
    (u32AliasFromEvents levents, u32AliasFromEvents revents) = (Some maxA, Some maxB).
Proof. split; [reflexivity|]. eexists. split; reflexivity. Qed.

Print Assumptions u32_operation_refusal_recovers_operands.
Print Assumptions u32_refused_equal_values_preserve_distinct_aliases.
