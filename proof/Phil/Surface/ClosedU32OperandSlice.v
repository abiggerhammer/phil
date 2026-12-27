From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OccurrenceIdentity ClosedU32OperandTrace.
Import ListNotations.
Open Scope list_scope.

(* A right step passes all observations of the successful left operand.
   A left or group step passes none. The offset is used only at a path
   for which u32AtPath finds a subtree. *)
Fixpoint u32SubtreeOffset (e : TraversalExpr) (path : list TraversalDirection)
    {struct path} : nat :=
  match path, e with
  | ThroughGroup :: rest, TraverseGroup inner => u32SubtreeOffset inner rest
  | LeftOperand :: rest, TraverseBinary _ l _ => u32SubtreeOffset l rest
  | RightOperand :: rest, TraverseBinary _ l r =>
      List.length (u32ObservationPaths l) + u32SubtreeOffset r rest
  | _, _ => 0
  end.

Local Lemma u32_slice_event_count env p e result :
  traversalExpression env p e = TraverseSuccess result ->
  List.length (traversalEvents result) = List.length (u32ObservationPaths e).
Proof.
  intro H.
  pose proof (f_equal (@List.length _)
    (u32_expression_observation_paths _ _ _ _ H)) as Hcount.
  now rewrite !length_map in Hcount.
Qed.

(* The complete checked events of a subtree are contiguous, including
   when it contributes no event. The prefix length depends on expression
   structure, so equal numbers and equal-width slices cannot confuse it. *)
Theorem u32_success_subtree_event_interval env p e result path sub :
  traversalExpression env p e = TraverseSuccess result ->
  u32AtPath e path = Some sub ->
  exists local before after,
    traversalExpression env (u32PathSite p path) sub = TraverseSuccess local /\
    List.length before = u32SubtreeOffset e path /\
    traversalEvents result = before ++ traversalEvents local ++ after.
Proof.
  revert p e result sub.
  induction path as [|d path IH]; intros p e result sub Heval Hsub.
  - cbn [u32AtPath] in Hsub. injection Hsub as <-.
    exists result, [], []. rewrite u32_path_site_nil, app_nil_r. auto.
  - destruct d, e as [z|name|inner|op l r]; cbn [u32AtPath] in Hsub;
      try discriminate.
    + rewrite <- u32_path_site_cons.
      exact (IH (traversalChild p ThroughGroup) inner result sub Heval Hsub).
    + cbn [traversalExpression] in Heval.
      destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [left|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [right|] eqn:Hr; [|discriminate].
      cbn [traversalThen] in Heval.
      destruct (traversalInRange (traversalMath op
        (traversalNumber left) (traversalNumber right))); [|discriminate].
      injection Heval as <-.
      destruct (IH _ _ _ _ Hl Hsub) as (local & before & after & Hlocal & Hlen & Htrace).
      eexists local, before, (after ++ traversalEvents right ++ [_]).
      rewrite <- u32_path_site_cons. split; [exact Hlocal|].
      split; [exact Hlen|]. cbn. rewrite Htrace. now rewrite !app_assoc.
    + cbn [traversalExpression] in Heval.
      destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [left|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [right|] eqn:Hr; [|discriminate].
      cbn [traversalThen] in Heval.
      destruct (traversalInRange (traversalMath op
        (traversalNumber left) (traversalNumber right))); [|discriminate].
      injection Heval as <-.
      destruct (IH _ _ _ _ Hr Hsub) as (local & before & after & Hlocal & Hlen & Htrace).
      eexists local, (traversalEvents left ++ before), (after ++ [_]).
      rewrite <- u32_path_site_cons. split; [exact Hlocal|]. split.
      * cbn [u32SubtreeOffset]. now rewrite length_app, (u32_slice_event_count _ _ _ _ Hl), Hlen.
      * cbn. rewrite Htrace. now rewrite !app_assoc.
Qed.

Definition u32SubtreeEvents (e : TraversalExpr) (path : list TraversalDirection)
    (sub : TraversalExpr) (events : list TraversalEvent) : list TraversalEvent :=
  firstn (List.length (u32ObservationPaths sub)) (skipn (u32SubtreeOffset e path) events).

(* This reads the exact local events directly from the enclosing result.
   Each read retains its original occurrence, name and binding record. *)
Corollary u32_success_subtree_events_exact env p e result path sub :
  traversalExpression env p e = TraverseSuccess result ->
  u32AtPath e path = Some sub ->
  exists local,
    traversalExpression env (u32PathSite p path) sub = TraverseSuccess local /\
    u32SubtreeEvents e path sub (traversalEvents result) = traversalEvents local.
Proof.
  intros Heval Hsub.
  destruct (u32_success_subtree_event_interval _ _ _ _ _ _ Heval Hsub)
    as (local & before & after & Hlocal & Hlen & Htrace).
  exists local. split; [exact Hlocal|].
  unfold u32SubtreeEvents.
  rewrite Htrace, <- Hlen, <- (u32_slice_event_count _ _ _ _ Hlocal).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r.
Qed.

Corollary u32_subtree_slice_matches_occurrence_filter env p e result path sub :
  traversalExpression env p e = TraverseSuccess result ->
  u32AtPath e path = Some sub ->
  u32SubtreeEvents e path sub (traversalEvents result) =
    filter (u32EventBelow (u32PathSite p path)) (traversalEvents result).
Proof.
  intros Heval Hsub.
  destruct (u32_success_subtree_events_exact _ _ _ _ _ _ Heval Hsub)
    as (sliced & Hsliced & Hslice).
  destruct (u32_success_subtree_exact_trace _ _ _ _ _ _ Hsub Heval)
    as (filtered & Hfiltered & Hfilter).
  rewrite Hsliced in Hfiltered. injection Hfiltered as <-.
  now rewrite Hslice, Hfilter.
Qed.

Open Scope string_scope.
Open Scope Z_scope.

Local Definition fixtureA :=
  {| traversalBinder := (0%nat, 2%nat); traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "a"; traversalValue := 2^32 - 1 |}.
Local Definition fixtureB :=
  {| traversalBinder := (1%nat, 8%nat); traversalRhs := traversalStatement 1;
     traversalRoot := NamedRoot "b"; traversalValue := 2^32 - 1 |}.
Local Definition fixtureEnv := traversalInsert
  (traversalInsert traversalEmpty "a" fixtureA) "b" fixtureB.
Local Definition fixtureSite := traversalStatement 2.
Local Definition leftOperand := TraverseGroup (TraverseName "a").
Local Definition rightOperand :=
  TraverseGroup (TraverseBinary TraverseAdd (TraverseNumber 0) (TraverseName "b")).
Local Definition fixture := TraverseBinary TraverseSubtract leftOperand rightOperand.

Example u32_event_slices_distinguish_equal_operands_and_empty_literal :
  exists result,
    traversalExpression fixtureEnv fixtureSite fixture = TraverseSuccess result /\
    traversalNumber result = 0 /\
    let leftSite := u32PathSite fixtureSite [LeftOperand; ThroughGroup] in
    let addSite := u32PathSite fixtureSite [RightOperand; ThroughGroup] in
    let zeroSite := traversalChild addSite LeftOperand in
    let readSite := traversalChild addSite RightOperand in
    u32SubtreeEvents fixture [LeftOperand] leftOperand (traversalEvents result) =
      [TraverseRead leftSite "a" fixtureA] /\
    u32SubtreeEvents fixture [RightOperand] rightOperand (traversalEvents result) =
      [TraverseRead readSite "b" fixtureB;
       TraverseCalc addSite zeroSite readSite TraverseAdd 0 (2^32 - 1) (2^32 - 1)] /\
    u32SubtreeEvents fixture [RightOperand; ThroughGroup; LeftOperand]
      (TraverseNumber 0) (traversalEvents result) = [].
Proof. eexists. repeat split; reflexivity. Qed.

Print Assumptions u32_success_subtree_event_interval.
Print Assumptions u32_success_subtree_events_exact.
Print Assumptions u32_subtree_slice_matches_occurrence_filter.
Print Assumptions u32_event_slices_distinguish_equal_operands_and_empty_literal.
