From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32RefusalFocus.
Import ListNotations.
Open Scope list_scope.

(* The events produced while entering a successfully evaluated subtree
   are exactly the prefix before its local trace. *)
Theorem u32_success_entered_subtree_interval env p e whole focus sub local before :
  traversalExpression env p e = TraverseSuccess whole ->
  u32AtPath e focus = Some sub ->
  traversalExpression env (u32PathSite p focus) sub = TraverseSuccess local ->
  u32EnteredEvents env p e focus = Some before ->
  exists after, traversalEvents whole = before ++ traversalEvents local ++ after.
Proof.
  revert p e whole sub local before.
  induction focus as [|d focus IH]; intros p e whole sub local before Hall Hsub Hlocal Hentry.
  - cbn [u32AtPath u32EnteredEvents] in Hsub, Hentry.
    injection Hsub as <-. injection Hentry as <-.
    rewrite u32_path_site_nil, Hall in Hlocal. injection Hlocal as <-.
    exists []. cbn. now rewrite app_nil_r.
  - destruct d, e as [z|name|inner|op l r]; cbn [u32AtPath] in Hsub;
      try discriminate; rewrite <- u32_path_site_cons in Hlocal;
      cbn [traversalExpression] in Hall; cbn [u32EnteredEvents] in Hentry.
    + eapply IH; eassumption.
    + destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [lv|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [rv|] eqn:Hr; [|discriminate].
      cbn [traversalThen] in Hall.
      destruct (traversalInRange (traversalMath op
        (traversalNumber lv) (traversalNumber rv))); [|discriminate].
      injection Hall as <-.
      destruct (IH _ _ _ _ _ _ Hl Hsub Hlocal Hentry) as [after Hsplit].
      eexists (after ++ traversalEvents rv ++ [_]).
      cbn. rewrite Hsplit. now rewrite !app_assoc.
    + destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [lv|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [rv|] eqn:Hr; [|discriminate].
      destruct (u32EnteredEvents env (traversalChild p RightOperand) r focus)
        as [prefix|] eqn:Hprefix; [|discriminate].
      cbn [traversalThen] in Hall.
      destruct (traversalInRange (traversalMath op
        (traversalNumber lv) (traversalNumber rv))); [|discriminate].
      injection Hall as <-. injection Hentry as <-.
      destruct (IH _ _ _ _ _ _ Hr Hsub Hlocal Hprefix) as [after Hsplit].
      eexists (after ++ [_]).
      cbn. rewrite Hsplit. now rewrite !app_assoc.
Qed.

(* A reached successful subtree has the same exact interval in a
   refusal's completed events. The entry premise also disambiguates
   empty traces: a literal in a skipped branch cannot supply a witness. *)
Theorem u32_refusal_completed_subtree_interval env p e stop error events
    focus sub local before :
  U32RefusalPath env p e stop error ->
  u32ReachedEvents env p e stop = Some events ->
  u32AtPath e focus = Some sub ->
  traversalExpression env (u32PathSite p focus) sub = TraverseSuccess local ->
  u32EnteredEvents env p e focus = Some before ->
  exists after, events = before ++ traversalEvents local ++ after.
Proof.
  intro Hstop. revert events focus sub local before.
  induction Hstop as [p e error Hhere|p inner path error Hpath IH|
                      p op l r path error Hpath IH|
                      p op l r path error lv Hl Hpath IH];
    intros events [|d focus] sub local before Hevents Hsub Hlocal Hentry.
  all: try solve [
    cbn [u32AtPath] in Hsub; injection Hsub as <-;
    rewrite u32_path_site_nil in Hlocal;
    first [pose proof (u32_refusal_here_sound _ _ _ _ Hhere) |
      pose proof (u32_refusal_path_sound _ _ _ _ _
        (u32_path_group env p inner path error Hpath)) |
      pose proof (u32_refusal_path_sound _ _ _ _ _
        (u32_path_left env p op l r path error Hpath)) |
      pose proof (u32_refusal_path_sound _ _ _ _ _
        (u32_path_right env p op l r path error lv Hl Hpath))];
    congruence].
  - destruct Hhere as [z Hz|name Hname|op l r lv rv Hl Hr Hrange];
      destruct d; cbn [u32AtPath] in Hsub; try discriminate;
      rewrite <- u32_path_site_cons in Hlocal;
      cbn [u32ReachedEvents] in Hevents; rewrite Hl, Hr in Hevents;
      injection Hevents as <-; cbn [u32EnteredEvents] in Hentry.
    + destruct (u32_success_entered_subtree_interval _ _ _ _ _ _ _ _
        Hl Hsub Hlocal Hentry) as [after Hsplit].
      exists (after ++ traversalEvents rv).
      rewrite Hsplit. now rewrite !app_assoc.
    + rewrite Hl in Hentry.
      destruct (u32EnteredEvents env (traversalChild p RightOperand) r focus)
        as [prefix|] eqn:Hprefix; [|discriminate].
      injection Hentry as <-.
      destruct (u32_success_entered_subtree_interval _ _ _ _ _ _ _ _
        Hr Hsub Hlocal Hprefix) as [after Hsplit].
      exists after. rewrite Hsplit. now rewrite !app_assoc.
  - destruct d; cbn [u32AtPath] in Hsub; try discriminate.
    rewrite <- u32_path_site_cons in Hlocal.
    eapply IH; eassumption.
  - destruct d; cbn [u32AtPath] in Hsub; try discriminate;
      rewrite <- u32_path_site_cons in Hlocal.
    + eapply IH; eassumption.
    + cbn [u32EnteredEvents] in Hentry.
      rewrite (u32_refusal_path_sound _ _ _ _ _ Hpath) in Hentry.
      discriminate.
  - destruct d; cbn [u32AtPath] in Hsub; try discriminate;
      rewrite <- u32_path_site_cons in Hlocal;
      cbn [u32ReachedEvents] in Hevents; rewrite Hl in Hevents;
      destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
        as [rest|] eqn:Hrest; try discriminate;
      injection Hevents as <-; cbn [u32EnteredEvents] in Hentry.
    + destruct (u32_success_entered_subtree_interval _ _ _ _ _ _ _ _
        Hl Hsub Hlocal Hentry) as [after Hsplit].
      exists (after ++ rest). rewrite Hsplit. now rewrite !app_assoc.
    + rewrite Hl in Hentry.
      destruct (u32EnteredEvents env (traversalChild p RightOperand) r focus)
        as [prefix|] eqn:Hprefix; [|discriminate].
      injection Hentry as <-.
      destruct (IH _ _ _ _ _ eq_refl Hsub Hlocal Hprefix) as [after Hsplit].
      exists after. rewrite Hsplit. now rewrite !app_assoc.
Qed.

Corollary u32_refusal_completed_subtree_slice env p e stop error events
    focus sub local before :
  U32RefusalPath env p e stop error ->
  u32ReachedEvents env p e stop = Some events ->
  u32AtPath e focus = Some sub ->
  traversalExpression env (u32PathSite p focus) sub = TraverseSuccess local ->
  u32EnteredEvents env p e focus = Some before ->
  firstn (List.length (traversalEvents local)) (skipn (List.length before) events) =
    traversalEvents local.
Proof.
  intros Hstop Hevents Hsub Hlocal Hentry.
  destruct (u32_refusal_completed_subtree_interval _ _ _ _ _ _ _ _ _ _
    Hstop Hevents Hsub Hlocal Hentry) as [after ->].
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn.
  rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r.
Qed.

Open Scope string_scope.
Open Scope Z_scope.

Local Definition outerMax :=
  {| traversalBinder := (0%nat, 1%nat); traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "a"; traversalValue := 2^32 - 1 |}.
Local Definition innerMax :=
  {| traversalBinder := (1%nat, 1%nat); traversalRhs := traversalStatement 1;
     traversalRoot := NamedRoot "b"; traversalValue := 2^32 - 1 |}.
Local Definition fixtureEnv := traversalInsert
  (traversalInsert traversalEmpty "a" outerMax) "b" innerMax.
Local Definition fixtureSite := traversalStatement 2.
Local Definition overflow :=
  TraverseBinary TraverseAdd (TraverseGroup (TraverseName "b")) (TraverseNumber 1).
Local Definition repairAttempt := TraverseBinary TraverseMultiply
  (TraverseBinary TraverseSubtract (TraverseName "a") (TraverseName "a")) overflow.

(* Integer cancellation gives a zero left operand. The checked product
   nevertheless reaches the overflowing sum, whose read is of b. *)
Example u32_refusal_slice_retains_inner_binding :
  let stop := [RightOperand] in
  let focus := [RightOperand; LeftOperand; ThroughGroup] in
  let site := u32PathSite fixtureSite focus in
  traversalExpression fixtureEnv fixtureSite repairAttempt =
    TraverseFailure (TraverseOperationRange (u32PathSite fixtureSite stop)
      TraverseAdd (2^32 - 1) 1 (2^32)) /\
  exists before events,
    u32EnteredEvents fixtureEnv fixtureSite repairAttempt focus = Some before /\
    u32ReachedEvents fixtureEnv fixtureSite repairAttempt stop = Some events /\
    firstn 1 (skipn (List.length before) events) = [TraverseRead site "b" innerMax].
Proof. split; [reflexivity|]. do 2 eexists. repeat split; reflexivity. Qed.

(* An empty slice alone cannot witness that a skipped literal ran. *)
Example u32_refusal_skipped_literal_has_no_entry :
  let term := TraverseBinary TraverseMultiply overflow (TraverseNumber 0) in
  u32AtPath term [RightOperand] = Some (TraverseNumber 0) /\
  u32EnteredEvents fixtureEnv fixtureSite term [RightOperand] = None.
Proof. split; reflexivity. Qed.

Print Assumptions u32_success_entered_subtree_interval.
Print Assumptions u32_refusal_completed_subtree_interval.
Print Assumptions u32_refusal_completed_subtree_slice.
Print Assumptions u32_refusal_slice_retains_inner_binding.
Print Assumptions u32_refusal_skipped_literal_has_no_entry.
