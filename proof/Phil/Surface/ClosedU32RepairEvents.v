From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32RefusalFocus
  ClosedU32RefusalReplacement ClosedU32RepairOrder.
Import ListNotations.
Open Scope list_scope.

Local Lemma u32_successful_binary_children env p op l r result :
  traversalExpression env p (TraverseBinary op l r) = TraverseSuccess result ->
  exists left right tail,
    traversalExpression env (traversalChild p LeftOperand) l = TraverseSuccess left /\
    traversalExpression env (traversalChild p RightOperand) r = TraverseSuccess right /\
    traversalEvents result = (traversalEvents left ++ traversalEvents right) ++ tail.
Proof.
  intro Hresult.
  destruct (traversalExpression env (traversalChild p LeftOperand) l)
    as [left|] eqn:Hl.
  2: { simpl in Hresult. rewrite Hl in Hresult. discriminate. }
  destruct (traversalExpression env (traversalChild p RightOperand) r)
    as [right|] eqn:Hr.
  2: { simpl in Hresult. rewrite Hl in Hresult. simpl in Hresult.
       rewrite Hr in Hresult. discriminate. }
  destruct (traversal_successful_binary_order _ _ _ _ _ _ _ _ Hl Hr Hresult)
    as [_ [Hevents _]].
  eexists left, right, _. repeat split; try reflexivity.
  rewrite Hevents, app_assoc. reflexivity.
Qed.

(* On a committing expression, entering a focus and finishing that focus
   accounts for an exact prefix of the committed events. *)
Lemma u32_successful_focus_events_prefix env p e path focus before local result :
  u32AtPath e path = Some focus ->
  u32EnteredEvents env p e path = Some before ->
  traversalExpression env (u32PathSite p path) focus = TraverseSuccess local ->
  traversalExpression env p e = TraverseSuccess result ->
  exists later, traversalEvents result = (before ++ traversalEvents local) ++ later.
Proof.
  revert p e before result.
  induction path as [|d path IH]; intros p e before result Hat Hbefore Hlocal Hresult.
  - simpl in Hat, Hbefore. injection Hat as <-. injection Hbefore as <-.
    rewrite u32_path_site_nil in Hlocal. rewrite Hresult in Hlocal.
    injection Hlocal as <-. exists []. now rewrite app_nil_r.
  - rewrite <- u32_path_site_cons in Hlocal.
    destruct d, e; simpl in Hat, Hbefore; try discriminate.
    + eapply IH; eauto.
    + destruct (u32_successful_binary_children _ _ _ _ _ _ Hresult)
        as [left [right [tail [Hl [_ Hevents]]]]].
      destruct (IH _ _ _ _ Hat Hbefore Hlocal Hl) as [later Hlater].
      exists (later ++ traversalEvents right ++ tail).
      rewrite Hevents, Hlater. now repeat rewrite <- app_assoc.
    + destruct (u32_successful_binary_children _ _ _ _ _ _ Hresult)
        as [left [right [tail [Hl [Hr Hevents]]]]].
      rewrite Hl in Hbefore.
      destruct (u32EnteredEvents env (traversalChild p RightOperand) e2 path)
        as [inside|] eqn:Hinside; [|discriminate].
      injection Hbefore as <-.
      destruct (IH _ _ _ _ Hat Hinside Hlocal Hr) as [later Hlater].
      exists (later ++ tail).
      rewrite Hevents, Hlater. now repeat rewrite <- app_assoc.
Qed.

(* If a later check refuses, the same prefix is present in the diagnostic
   projection, with the original occurrence and binding identities. *)
Lemma u32_later_refusal_focus_events_prefix env p e path failure focus before local
    error events :
  U32AfterRepair path failure ->
  u32AtPath e path = Some focus ->
  u32EnteredEvents env p e path = Some before ->
  traversalExpression env (u32PathSite p path) focus = TraverseSuccess local ->
  U32RefusalPath env p e failure error ->
  u32ReachedEvents env p e failure = Some events ->
  exists later, events = (before ++ traversalEvents local) ++ later.
Proof.
  intros Horder. revert p e before events.
  induction Horder as [d path|path failure|d path failure Horder IH];
    intros p e before events Hat Hbefore Hlocal Hfailure Hevents;
    rewrite <- u32_path_site_cons in Hlocal.
  - inversion Hfailure as [p' e' error' Hhere| | |]; subst.
    inversion Hhere as [| |op l r left right Hl Hr Hrange]; subst;
      destruct d; simpl in Hat; try discriminate.
    + simpl in Hbefore, Hevents. rewrite Hl, Hr in Hevents. injection Hevents as <-.
      destruct (u32_successful_focus_events_prefix _ _ _ _ _ _ _
        _ Hat Hbefore Hlocal Hl) as [later Hlater].
      exists (later ++ traversalEvents right).
      rewrite Hlater. now repeat rewrite <- app_assoc.
    + simpl in Hbefore, Hevents. rewrite Hl in Hbefore. rewrite Hl, Hr in Hevents.
      destruct (u32EnteredEvents env (traversalChild p RightOperand) r path)
        as [inside|] eqn:Hinside; [|discriminate].
      injection Hbefore as <-. injection Hevents as <-.
      destruct (u32_successful_focus_events_prefix _ _ _ _ _ _ _
        _ Hat Hinside Hlocal Hr) as [later Hlater].
      exists later. rewrite Hlater. now repeat rewrite <- app_assoc.
  - inversion Hfailure; subst. simpl in Hat, Hbefore, Hevents.
    match goal with
    | Hl : traversalExpression env (traversalChild p LeftOperand) _ = TraverseSuccess ?left
      |- _ =>
      rewrite Hl in Hevents;
      destruct (u32_successful_focus_events_prefix _ _ _ _ _ _ _ _
        Hat Hbefore Hlocal Hl) as [later Hlater]
    end.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r failure)
      as [inside|]; [|discriminate].
    injection Hevents as <-. exists (later ++ inside).
    rewrite Hlater. now repeat rewrite <- app_assoc.
  - destruct d, e; simpl in Hat, Hbefore, Hevents; try discriminate;
      inversion Hfailure; subst.
    + eapply IH; eauto.
    + eapply IH; eauto.
    + match goal with
      | Hl : traversalExpression env (traversalChild p LeftOperand) _ = TraverseSuccess _
        |- _ => rewrite Hl in Hbefore, Hevents
      end.
      destruct (u32EnteredEvents env (traversalChild p RightOperand) e2 path)
        as [inside|] eqn:Hinside; [|discriminate].
      destruct (u32ReachedEvents env (traversalChild p RightOperand) e2 failure)
        as [completed|] eqn:Hcompleted; [|discriminate].
      injection Hbefore as <-. injection Hevents as <-.
      assert (exists later, completed = (inside ++ traversalEvents local) ++ later)
        as [later Hlater] by (eapply IH; eauto).
      exists later. rewrite Hlater. now repeat rewrite <- app_assoc.
Qed.

Theorem u32_repair_preserves_completed_event_prefix env p e path replacement updated
    originalError before local :
  U32RefusalPath env p e path originalError ->
  u32ReplaceAtPath e path replacement = Some updated ->
  u32EnteredEvents env p e path = Some before ->
  traversalExpression env (u32PathSite p path) replacement = TraverseSuccess local ->
  match traversalExpression env p updated with
  | TraverseSuccess result =>
      exists later, traversalEvents result = (before ++ traversalEvents local) ++ later
  | TraverseFailure error =>
      exists failure events later,
        U32RefusalPath env p updated failure error /\
        U32AfterRepair path failure /\
        u32ReachedEvents env p updated failure = Some events /\
        events = (before ++ traversalEvents local) ++ later
  end.
Proof.
  intros Horiginal Hreplace Hbefore Hlocal.
  destruct (u32_replacement_at_path env p e path replacement updated Hreplace)
    as [Hat Hentered]. rewrite <- Hentered in Hbefore.
  destruct (traversalExpression env p updated) as [result|error] eqn:Hresult.
  - eapply u32_successful_focus_events_prefix; eauto.
  - destruct (u32_repair_first_refusal_progress _ _ _ _ _ _ _ _ _
        Horiginal Hreplace Hlocal Hresult) as [failure [[Hfailure Horder] _]].
    destruct (u32_reached_events_total _ _ _ _ _ Hfailure) as [events Hevents].
    destruct (u32_later_refusal_focus_events_prefix _ _ _ _ _ _ _ _ _ _
        Horder Hat Hbefore Hlocal Hfailure Hevents) as [later Hlater].
    exists failure, events, later. auto.
Qed.

Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Local Definition fixtureReplacement :=
  TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 0).
Local Definition fixtureAfterRepair right :=
  TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd (TraverseName "a") fixtureReplacement) right.
Local Definition fixtureAt := u32PathSite u32ReachedFixtureSite.

Local Definition fixtureCompleted :=
  [TraverseRead (fixtureAt [LeftOperand; LeftOperand]) "a" u32ReachedFixtureA;
   TraverseRead (fixtureAt [LeftOperand; RightOperand; LeftOperand])
     "b" u32ReachedFixtureB;
   TraverseCalc (fixtureAt [LeftOperand; RightOperand])
     (fixtureAt [LeftOperand; RightOperand; LeftOperand])
     (fixtureAt [LeftOperand; RightOperand; RightOperand])
     TraverseAdd (2^32 - 1) 0 (2^32 - 1);
   TraverseCalc (fixtureAt [LeftOperand])
     (fixtureAt [LeftOperand; LeftOperand]) (fixtureAt [LeftOperand; RightOperand])
     TraverseAdd 0 (2^32 - 1) (2^32 - 1)].

Example u32_repair_events_before_later_unbound :
  u32ReplaceAtPath u32ReachedFixture u32ReachedFixturePath fixtureReplacement =
    Some (fixtureAfterRepair (TraverseName "unvisited")) /\
  traversalExpression u32ReachedFixtureEnv u32ReachedFixtureSite
    (fixtureAfterRepair (TraverseName "unvisited")) =
    TraverseFailure (TraverseUnbound (fixtureAt [RightOperand]) "unvisited") /\
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    (fixtureAfterRepair (TraverseName "unvisited")) [RightOperand] =
    Some fixtureCompleted.
Proof. repeat split; reflexivity. Qed.

Example u32_repair_events_before_successful_zero_product :
  let before := TraverseBinary TraverseMultiply
    (TraverseBinary TraverseAdd (TraverseName "a")
      (TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 1)))
    (TraverseNumber 0) in
  traversalExpression u32ReachedFixtureEnv u32ReachedFixtureSite before =
    TraverseFailure u32ReachedFixtureError /\
  u32ReplaceAtPath before u32ReachedFixturePath fixtureReplacement =
    Some (fixtureAfterRepair (TraverseNumber 0)) /\
  traversalExpression u32ReachedFixtureEnv u32ReachedFixtureSite
    (fixtureAfterRepair (TraverseNumber 0)) =
    TraverseSuccess
      {| traversalNumber := 0; traversalAlias := None;
         traversalEvents := fixtureCompleted ++
           [TraverseCalc u32ReachedFixtureSite
             (fixtureAt [LeftOperand]) (fixtureAt [RightOperand])
             TraverseMultiply (2^32 - 1) 0 0] |}.
Proof. repeat split; reflexivity. Qed.
