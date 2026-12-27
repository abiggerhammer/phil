From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OperandOrigin ClosedU32ReachedEvents
  ClosedU32ReadDependencies.
Import ListNotations.
Open Scope list_scope.

(* Retain the read's occurrence, name and number when comparing arithmetic
   observations across environments with different exact binding identities.
   All other events retain their original fields. *)
Definition u32ValueEvent (event : TraversalEvent)
    : (TraversalSite * string * Z) + TraversalEvent :=
  match event with
  | TraverseRead site name binding => inl (site, name, traversalValue binding)
  | other => inr other
  end.

Definition U32ReadValues (env : TraversalMap) (events : list TraversalEvent) : Prop :=
  forall site name binding, In (TraverseRead site name binding) events ->
    exists actual, env name = Some actual /\ traversalValue actual = traversalValue binding.

Local Lemma u32_read_values_app env left right :
  U32ReadValues env (left ++ right) -> U32ReadValues env left /\ U32ReadValues env right.
Proof.
  intros H. split; intros site name binding Hin;
    apply (H site name binding); apply in_or_app; auto.
Qed.

Theorem u32_success_replay_read_values env other p e result :
  traversalExpression env p e = TraverseSuccess result ->
  U32ReadValues other (traversalEvents result) ->
  exists replay,
    traversalExpression other p e = TraverseSuccess replay /\
    traversalNumber replay = traversalNumber result /\
    map u32ValueEvent (traversalEvents replay) = map u32ValueEvent (traversalEvents result).
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr];
    intros p result H Hreads; cbn [traversalExpression] in H |- *.
  - now exists result.
  - destruct (env name) as [binding|] eqn:Hbinding; [|discriminate].
    injection H as <-.
    destruct (Hreads p name binding ltac:(now left)) as [actual [Hactual Hvalue]].
    rewrite Hactual. eexists. split; [reflexivity|].
    cbn. split; [exact Hvalue|now rewrite Hvalue].
  - eapply IH; eauto.
  - destruct (traversalExpression env (traversalChild p LeftOperand) l)
      as [lv|] eqn:Hl; [|discriminate].
    cbn [traversalThen] in H.
    destruct (traversalExpression env (traversalChild p RightOperand) r)
      as [rv|] eqn:Hr; [|discriminate].
    cbn [traversalThen] in H.
    destruct (traversalInRange (traversalMath op
      (traversalNumber lv) (traversalNumber rv))) eqn:Hz; [|discriminate].
    injection H as <-. cbn [traversalEvents] in Hreads.
    apply u32_read_values_app in Hreads as [Hleft Hrest].
    apply u32_read_values_app in Hrest as [Hright _].
    destruct (IHl _ _ Hl Hleft) as [left [Hl' [Hln Hle]]].
    destruct (IHr _ _ Hr Hright) as [right [Hr' [Hrn Hre]]].
    rewrite Hl'. cbn [traversalThen]. rewrite Hr'. cbn [traversalThen].
    rewrite Hln, Hrn, Hz. eexists. split; [reflexivity|].
    cbn [traversalNumber traversalEvents].
    rewrite !map_app, Hle, Hre. auto.
Qed.

(* Matching values at the completed reads suffices to replay the same
   first refusal and the same arithmetic observations. In particular,
   a skipped sibling cannot create a new dependency. *)
Theorem u32_refusal_replay_read_values env other p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  U32ReadValues other events ->
  U32RefusalDependency other error ->
  U32RefusalPath other p e path error /\
  exists replay, u32ReachedEvents other p e path = Some replay /\
    map u32ValueEvent replay = map u32ValueEvent events.
Proof.
  intro Hpath. revert events.
  induction Hpath; intros events Hevents Hreads Hmissing.
  - destruct H as [z Hz|name Hname|op l r lv rv Hl Hr Hrange];
      cbn [u32ReachedEvents] in Hevents |- *.
    + split; [constructor; now constructor|eauto].
    + split; [constructor; now constructor|eauto].
    + rewrite Hl, Hr in Hevents. injection Hevents as <-.
      apply u32_read_values_app in Hreads as [Hleft Hright].
      destruct (u32_success_replay_read_values _ _ _ _ _ Hl Hleft)
        as [left [Hl' [Hln Hle]]].
      destruct (u32_success_replay_read_values _ _ _ _ _ Hr Hright)
        as [right [Hr' [Hrn Hre]]].
      split.
      * constructor. rewrite <- Hln, <- Hrn.
        eapply (u32_here_operation other p op l r left right);
          [exact Hl'|exact Hr'|now rewrite Hln, Hrn].
      * rewrite Hl', Hr'. exists (traversalEvents left ++ traversalEvents right).
        split; [reflexivity|]. now rewrite !map_app, Hle, Hre.
  - destruct (IHHpath _ Hevents Hreads Hmissing) as [Hp He].
    split; [now constructor|exact He].
  - destruct (IHHpath _ Hevents Hreads Hmissing) as [Hp He].
    split; [now constructor|exact He].
  - cbn [u32ReachedEvents] in Hevents |- *. rewrite H in Hevents.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
      as [rest|] eqn:Hrest; [|discriminate].
    injection Hevents as <-.
    apply u32_read_values_app in Hreads as [Hleft Hright].
    destruct (u32_success_replay_read_values _ _ _ _ _ H Hleft)
      as [replayLeft [Hl' [_ Hle]]].
    destruct (IHHpath _ eq_refl Hright Hmissing) as [Hp [replayRight [Hr' Hre]]].
    split.
    + eapply u32_path_right; eauto.
    + rewrite Hl', Hr'. exists (traversalEvents replayLeft ++ replayRight).
      split; [reflexivity|]. now rewrite !map_app, Hle, Hre.
Qed.

Theorem u32_refusal_read_value_dependencies_exact env other p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  ((U32RefusalPath other p e path error /\
    exists replay, u32ReachedEvents other p e path = Some replay /\
      map u32ValueEvent replay = map u32ValueEvent events) <->
   (U32ReadValues other events /\ U32RefusalDependency other error)).
Proof.
  intros Hpath Hevents. split.
  - intros [Hp [replay [Hr Hmap]]]. split.
    + intros site name binding Hin.
      pose proof (in_map u32ValueEvent events _ Hin) as Hprojected.
      rewrite <- Hmap in Hprojected.
      apply in_map_iff in Hprojected as [event [Hprojection Hmember]].
      destruct event; cbn [u32ValueEvent] in Hprojection; try discriminate.
      injection Hprojection as <- <- Hvalue.
      pose proof (u32_reached_events_exact_origin _ _ _ _ _ _ _ Hp Hr Hmember) as Ho.
      cbn in Ho. destruct Ho as (readPath & Hsite & Hname & Hbinding).
      now exists binding0.
    + exact (u32_refusal_dependency_actual _ _ _ _ _ Hp).
  - intros [Hreads Hmissing]. eapply u32_refusal_replay_read_values; eauto.
Qed.

Open Scope string_scope.

Local Definition replacementB : TraversalBinding :=
  {| traversalBinder := (7%nat, 4%nat); traversalRhs := traversalStatement 7;
     traversalRoot := NamedRoot "replacement"; traversalValue := traversalValue u32ReachedFixtureB |}.

Local Definition refreshed :=
  traversalInsert (traversalInsert u32ReachedFixtureEnv "b" replacementB)
    "unvisited" u32ReachedFixtureA.

Local Definition previousEvents :=
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath.

Local Definition refreshedEvents :=
  u32ReachedEvents refreshed u32ReachedFixtureSite
    u32ReachedFixture u32ReachedFixturePath.

Example u32_refusal_read_value_replay_distinguishes_binding_identity :
  traversalExpression refreshed u32ReachedFixtureSite u32ReachedFixture =
    TraverseFailure u32ReachedFixtureError /\
  option_map (map u32ValueEvent) refreshedEvents =
    option_map (map u32ValueEvent) previousEvents /\
  refreshedEvents <> previousEvents.
Proof. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Print Assumptions u32_success_replay_read_values.
Print Assumptions u32_refusal_replay_read_values.
Print Assumptions u32_refusal_read_value_dependencies_exact.
Print Assumptions u32_refusal_read_value_replay_distinguishes_binding_identity.
