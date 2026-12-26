From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OperandOrigin ClosedU32ReachedEvents.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* #2077 N1-A. Exact replay needs agreement on the actually reached
   bindings, not all names occurring syntactically in the plan. A
   checked read commits to the complete binding record (including
   immediate binder, RHS site and root), not just its numeric value.
   For a refusal an unbound name additionally commits to absence.
   This theorem concerns normalized traversal evidence, not a cache
   policy or a claim about a parser, concrete codec or native code. *)

Definition U32ReadDependencies (env : TraversalMap)
    (events : list TraversalEvent) : Prop :=
  forall site name binding, In (TraverseRead site name binding) events ->
    env name = Some binding.

Lemma u32_read_dependencies_app env left right :
  U32ReadDependencies env (left ++ right) <->
  U32ReadDependencies env left /\ U32ReadDependencies env right.
Proof.
  unfold U32ReadDependencies. split.
  - intro H. split; intros site name binding Hin;
      apply (H site name binding); apply in_or_app; auto.
  - intros [Hl Hr] site name binding Hin.
    apply in_app_or in Hin as [Hin|Hin]; [exact (Hl site name binding Hin)|exact (Hr site name binding Hin)].
Qed.

(* Sufficient: equality of precisely the witnessed read bindings
   reproduces the entire successful result, including read order,
   alias and exact operation sites. *)
Theorem u32_success_replay_reads env other p e result :
  traversalExpression env p e = TraverseSuccess result ->
  U32ReadDependencies other (traversalEvents result) ->
  traversalExpression other p e = TraverseSuccess result.
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr];
    intros p result H Hreads; simpl in H |- *.
  - exact H.
  - destruct (env name) as [binding|] eqn:Hbinding; [|discriminate].
    inversion H; subst result.
    assert (other name = Some binding) as Hother.
    { eapply Hreads. simpl. left. reflexivity. }
    now rewrite Hother.
  - eapply IH; eauto.
  - destruct (traversalExpression env (traversalChild p LeftOperand) l)
      as [lv|] eqn:Hl; [|discriminate].
    destruct (traversalExpression env (traversalChild p RightOperand) r)
      as [rv|] eqn:Hr; [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op
      (traversalNumber lv) (traversalNumber rv))) eqn:Hz; [|discriminate].
    inversion H; subst result. simpl in Hreads.
    apply u32_read_dependencies_app in Hreads as [Hleft Hrest].
    apply u32_read_dependencies_app in Hrest as [Hright _].
    rewrite (IHl _ _ Hl Hleft). simpl.
    rewrite (IHr _ _ Hr Hright). simpl. now rewrite Hz.
Qed.

(* Necessary as well: reproducing the exact trace forces every recorded
   binding to be the actual lookup in the new environment. *)
Theorem u32_success_replay_reads_iff env other p e result :
  traversalExpression env p e = TraverseSuccess result ->
  (traversalExpression other p e = TraverseSuccess result <->
   U32ReadDependencies other (traversalEvents result)).
Proof.
  intro H. split.
  - intros Hother site name binding Hin.
    pose proof (u32_expression_event_origin _ _ _ _ _ Hother Hin) as Ho.
    simpl in Ho. destruct Ho as (path & _ & _ & Hlookup). exact Hlookup.
  - now apply (u32_success_replay_reads env).
Qed.

Definition U32RefusalDependency (env : TraversalMap)
    (error : TraversalRefusal) : Prop :=
  match error with
  | TraverseUnbound _ name => env name = None
  | _ => True
  end.

Lemma u32_refusal_dependency_actual env p e path error :
  U32RefusalPath env p e path error ->
  U32RefusalDependency env error.
Proof.
  intro H. induction H; auto.
  destruct H; simpl; auto.
Qed.

(* For a witnessed refusal, replay the left-to-right frontier using
   only completed reads and, if applicable, the missing-name lookup.
   Importantly this preserves the exact failed arithmetic operands,
   not simply the fact that some operation overflows. *)
Theorem u32_refusal_replay_reads env other p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  U32ReadDependencies other events ->
  U32RefusalDependency other error ->
  U32RefusalPath other p e path error /\
  u32ReachedEvents other p e path = Some events.
Proof.
  intro Hpath. revert events.
  induction Hpath; intros events Hevents Hreads Hmissing.
  - destruct H as [z Hz|name Hname|op l r lv rv Hl Hr Hrange];
      simpl in Hevents |- *.
    + split; [constructor; now constructor|exact Hevents].
    + split; [constructor; now constructor|exact Hevents].
    + rewrite Hl, Hr in Hevents. inversion Hevents; subst events.
      apply u32_read_dependencies_app in Hreads as [Hleft Hright].
      pose proof (u32_success_replay_reads _ _ _ _ _ Hl Hleft) as Hl'.
      pose proof (u32_success_replay_reads _ _ _ _ _ Hr Hright) as Hr'.
      split.
      * constructor. eapply u32_here_operation; eauto.
      * now rewrite Hl', Hr'.
  - destruct (IHHpath _ Hevents Hreads Hmissing) as [Hp He].
    split; [now constructor|exact He].
  - destruct (IHHpath _ Hevents Hreads Hmissing) as [Hp He].
    split; [now constructor|exact He].
  - simpl in Hevents |- *. rewrite H in Hevents.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
      as [rest|] eqn:Hrest; [|discriminate].
    inversion Hevents; subst events.
    apply u32_read_dependencies_app in Hreads as [Hleft Hright].
    pose proof (u32_success_replay_reads _ _ _ _ _ H Hleft) as Hl'.
    destruct (IHHpath _ eq_refl Hright Hmissing) as [Hp He].
    split.
    + eapply u32_path_right; eauto.
    + now rewrite Hl', He.
Qed.

Theorem u32_refusal_replay_reads_iff env other p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  ((U32RefusalPath other p e path error /\
      u32ReachedEvents other p e path = Some events) <->
   (U32ReadDependencies other events /\ U32RefusalDependency other error)).
Proof.
  intros Hpath Hevents. split.
  - intros [Hp He]. split.
    + intros site name binding Hin.
      pose proof (u32_reached_events_exact_origin _ _ _ _ _ _ _ Hp He Hin) as Ho.
      simpl in Ho. destruct Ho as (atPath & _ & _ & Hlookup). exact Hlookup.
    + exact (u32_refusal_dependency_actual other p e path error Hp).
  - intros [Hreads Hmissing]. eapply u32_refusal_replay_reads; eauto.
Qed.

(* An exactly replayed refusal always remains a failure of the actual
   expression, even if an unvisited name becomes bound. *)
Corollary u32_refusal_replay_actual env other p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  U32ReadDependencies other events ->
  U32RefusalDependency other error ->
  traversalExpression other p e = TraverseFailure error.
Proof.
  intros Hp He Hr Hm.
  destruct (u32_refusal_replay_reads _ _ _ _ _ _ _ Hp He Hr Hm) as [H _].
  now apply (u32_refusal_path_sound _ _ _ path).
Qed.

(* Matching values cannot justify exchange of immediate binders even
   when all other parts of the result would remain representable. *)
Corollary u32_success_changed_read_binding_refused env other p e result
    site name binding replacement :
  traversalExpression env p e = TraverseSuccess result ->
  In (TraverseRead site name binding) (traversalEvents result) ->
  other name = Some replacement -> replacement <> binding ->
  traversalExpression other p e <> TraverseSuccess result.
Proof.
  intros H Hin Hreplacement Hneq Hother.
  apply (u32_success_replay_reads_iff env other p e result H) in Hother.
  specialize (Hother _ _ _ Hin). congruence.
Qed.

Corollary u32_refusal_changed_read_binding_distinguished env other p e
    path error events site name binding replacement :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  In (TraverseRead site name binding) events ->
  other name = Some replacement -> replacement <> binding ->
  ~ (U32RefusalPath other p e path error /\
       u32ReachedEvents other p e path = Some events).
Proof.
  intros Hp He Hin Hreplacement Hneq Hother.
  apply (u32_refusal_replay_reads_iff env other p e path error events Hp He) in Hother.
  destruct Hother as [Hreads _].
  specialize (Hreads _ _ _ Hin). congruence.
Qed.

Open Scope string_scope.
Definition u32ReadReplayChangedEnv :=
  traversalInsert u32ReachedFixtureEnv "unvisited" u32ReachedFixtureB.

Example u32_refusal_replay_new_unvisited_binding :
  traversalExpression u32ReadReplayChangedEnv u32ReachedFixtureSite
    u32ReachedFixture = TraverseFailure u32ReachedFixtureError /\
  u32ReachedEvents u32ReadReplayChangedEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath =
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath.
Proof. split; reflexivity. Qed.

Definition u32ReadReplayWrongA : TraversalBinding :=
  {| traversalBinder := (9%nat, 3%nat); traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "a"; traversalValue := 0 |}.
Definition u32ReadReplayWrongEnv :=
  traversalInsert u32ReachedFixtureEnv "a" u32ReadReplayWrongA.

(* Numeric refusal is unchanged, but the diagnostic read identifies
   the changed binder; a refusal code by itself is insufficient. *)
Example u32_refusal_replay_same_value_wrong_binder :
  traversalExpression u32ReadReplayWrongEnv u32ReachedFixtureSite
    u32ReachedFixture = TraverseFailure u32ReachedFixtureError /\
  u32ReachedEvents u32ReadReplayWrongEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath <>
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath.
Proof. split; [reflexivity|discriminate]. Qed.

Example u32_refusal_replay_requires_absent_name :
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseName "a") =
      TraverseFailure (TraverseUnbound (traversalStatement 0) "a") /\
  traversalExpression u32ReachedFixtureEnv (traversalStatement 0)
    (TraverseName "a") <>
      TraverseFailure (TraverseUnbound (traversalStatement 0) "a").
Proof. split; [reflexivity|discriminate]. Qed.
