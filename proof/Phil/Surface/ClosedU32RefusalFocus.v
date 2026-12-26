From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32ReachableRefusal.
Import ListNotations.
Open Scope list_scope.

(* Project just the completed siblings encountered while entering a
   focus on a refusal path. In particular, stopping at a binary focus
   contributes neither of its children: those belong to the local trace. *)
Fixpoint u32EnteredEvents (env : TraversalMap) (p : TraversalSite)
    (e : TraversalExpr) (prefix : list TraversalDirection) {struct prefix}
    : option (list TraversalEvent) :=
  match prefix, e with
  | [], _ => Some []
  | ThroughGroup :: rest, TraverseGroup inner =>
      u32EnteredEvents env (traversalChild p ThroughGroup) inner rest
  | LeftOperand :: rest, TraverseBinary _ l _ =>
      u32EnteredEvents env (traversalChild p LeftOperand) l rest
  | RightOperand :: rest, TraverseBinary _ l r =>
      match traversalExpression env (traversalChild p LeftOperand) l,
            u32EnteredEvents env (traversalChild p RightOperand) r rest with
      | TraverseSuccess leftResult, Some events =>
          Some (traversalEvents leftResult ++ events)
      | _, _ => None
      end
  | _, _ => None
  end.

Theorem u32_entered_events_iff_reached env p e prefix :
  (exists events, u32EnteredEvents env p e prefix = Some events) <->
  U32Reaches env p e prefix.
Proof.
  revert p e.
  induction prefix as [|d prefix IH]; intros p e.
  - simpl. split; [trivial|intros _; eauto].
  - destruct d, e; simpl; try (split; [intros [? H]; discriminate|tauto]);
      try apply IH.
    destruct (traversalExpression env (traversalChild p LeftOperand) e1)
      as [leftResult|error] eqn:Hleft; simpl.
    + destruct (u32EnteredEvents env (traversalChild p RightOperand) e2 prefix)
        as [events|] eqn:Hentered.
      * split.
        -- intros _. split; [eauto|]. apply IH. eauto.
        -- intros _. eauto.
      * split; [intros [? H]; discriminate|].
        intros [_ Hreach]. apply IH in Hreach as [? H]. congruence.
    + split; [intros [? H]; discriminate|].
      intros [[? H] _]. discriminate.
Qed.

Lemma u32_refusal_path_focus_invert env p e prefix suffix focus error :
  u32AtPath e prefix = Some focus ->
  U32RefusalPath env p e (prefix ++ suffix) error ->
  U32RefusalPath env (u32PathSite p prefix) focus suffix error.
Proof.
  revert p e focus.
  induction prefix as [|d prefix IH]; intros p e focus Hfocus Hpath.
  - simpl in Hfocus, Hpath. injection Hfocus as <-.
    now rewrite u32_path_site_nil.
  - destruct d, e; simpl in Hfocus; try discriminate;
      rewrite <- u32_path_site_cons; inversion Hpath; subst; eapply IH; eauto.
Qed.

Lemma u32_entered_events_compose env p e prefix suffix focus before inside :
  u32AtPath e prefix = Some focus ->
  u32EnteredEvents env p e prefix = Some before ->
  u32ReachedEvents env (u32PathSite p prefix) focus suffix = Some inside ->
  u32ReachedEvents env p e (prefix ++ suffix) = Some (before ++ inside).
Proof.
  revert p e focus before.
  induction prefix as [|d prefix IH]; intros p e focus before Hfocus Hbefore Hinside.
  - simpl in Hfocus, Hbefore. injection Hfocus as <-. injection Hbefore as <-.
    now rewrite u32_path_site_nil in Hinside.
  - destruct d, e; simpl in Hfocus, Hbefore |- *; try discriminate;
      rewrite <- u32_path_site_cons in Hinside.
    + eapply IH; eauto.
    + eapply IH; eauto.
    + destruct (traversalExpression env (traversalChild p LeftOperand) e1)
        as [leftResult|error]; [|discriminate].
      destruct (u32EnteredEvents env (traversalChild p RightOperand) e2 prefix)
        as [events|] eqn:Hentered; [|discriminate].
      injection Hbefore as <-.
      rewrite (IH _ _ _ _ Hfocus Hentered Hinside), app_assoc. reflexivity.
Qed.

(* Split a witnessed refusal at any enclosing focus. The pieces carry
   their existing absolute sites and exact order, so a consumer can
   verify a local refusal without re-identifying equal-valued siblings. *)
Theorem u32_refusal_focus_exact env p e prefix suffix focus error events :
  u32AtPath e prefix = Some focus ->
  (U32RefusalPath env p e (prefix ++ suffix) error /\
   u32ReachedEvents env p e (prefix ++ suffix) = Some events <->
   exists before inside,
     u32EnteredEvents env p e prefix = Some before /\
     U32RefusalPath env (u32PathSite p prefix) focus suffix error /\
     u32ReachedEvents env (u32PathSite p prefix) focus suffix = Some inside /\
     events = before ++ inside).
Proof.
  intro Hfocus. split.
  - intros [Hpath Hevents].
    pose proof (u32_refusal_path_focus_invert _ _ _ _ _ _ _ Hfocus Hpath) as Hlocal.
    destruct (u32_reached_events_total _ _ _ _ _ Hlocal) as [inside Hinside].
    apply u32_refusal_path_reaches in Hpath.
    apply (proj1 (u32_reaches_split _ _ _ _ _ _ Hfocus)) in Hpath as [Hentry _].
    apply u32_entered_events_iff_reached in Hentry as [before Hbefore].
    exists before, inside. repeat split; try assumption.
    pose proof (u32_entered_events_compose _ _ _ _ _ _ _ _ Hfocus Hbefore Hinside).
    congruence.
  - intros (before & inside & Hbefore & Hlocal & Hinside & ->).
    split.
    + eapply u32_reached_refusal_lift; [exact Hfocus| |exact Hlocal].
      apply u32_entered_events_iff_reached. eauto.
    + eapply u32_entered_events_compose; eauto.
Qed.

Open Scope Z_scope.
Open Scope string_scope.

(* The outer product would be zero over integers. Entering its grouped
   right operand records the zero-binding read, and the focus records
   the maximum-binding read before refusing the addition. *)
Local Definition repairAttempt :=
  TraverseBinary TraverseMultiply (TraverseName "a")
    (TraverseGroup (TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 1))).
Local Definition repairFocus := [RightOperand; ThroughGroup].
Local Definition repairError :=
  TraverseOperationRange (u32PathSite u32ReachedFixtureSite repairFocus)
    TraverseAdd (2^32 - 1) 1 (2^32).

Example u32_refusal_focus_preserves_exact_reads :
  U32RefusalPath u32ReachedFixtureEnv u32ReachedFixtureSite
    repairAttempt (repairFocus ++ []) repairError /\
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    repairAttempt (repairFocus ++ []) =
    Some [TraverseRead (traversalChild u32ReachedFixtureSite LeftOperand)
            "a" u32ReachedFixtureA;
          TraverseRead (traversalChild (u32PathSite u32ReachedFixtureSite repairFocus)
                         LeftOperand) "b" u32ReachedFixtureB].
Proof.
  eapply u32_refusal_focus_exact with
    (focus := TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 1));
    [reflexivity|].
  eexists [_], [_]. split; [reflexivity|]. split.
  - apply u32_path_here.
    refine (u32_here_operation _ _ _ _ _
      {| traversalNumber := traversalValue u32ReachedFixtureB;
         traversalAlias := Some u32ReachedFixtureB;
         traversalEvents := [TraverseRead _ "b" u32ReachedFixtureB] |}
      {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |}
      _ _ _); reflexivity.
  - split; reflexivity.
Qed.
