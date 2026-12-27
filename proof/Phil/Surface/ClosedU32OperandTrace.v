From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OccurrenceIdentity.
Import ListNotations.
Open Scope list_scope.

Local Definition directionEq (a b : TraversalDirection) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Local Fixpoint pathPrefix (prefix path : list TraversalDirection) : bool :=
  match prefix, path with
  | [], _ => true
  | a :: prefix', b :: path' =>
      if directionEq a b then pathPrefix prefix' path' else false
  | _, [] => false
  end.

Local Lemma path_prefix_spec prefix path :
  pathPrefix prefix path = true <-> exists suffix, path = prefix ++ suffix.
Proof.
  revert path. induction prefix as [|a prefix IH]; intros [|b path]; simpl.
  - split; auto. intros _; now exists [].
  - split; auto. intros _; now exists (b :: path).
  - split; [discriminate|intros [suffix H]; discriminate H].
  - destruct (directionEq a b) as [->|Hne].
    + rewrite IH. split; intros [suffix H]; exists suffix; congruence.
    + split; [discriminate|intros [suffix H]; congruence].
Qed.

Definition u32EventBelow (focus : TraversalSite) (event : TraversalEvent) : bool :=
  match u32EventSite event with
  | Some site =>
      Nat.eqb (fst focus) (fst site) && pathPrefix (snd focus) (snd site)
  | None => false
  end.

Local Lemma event_below_path p path q event :
  u32EventSite event = Some (u32PathSite p q) ->
  (u32EventBelow (u32PathSite p path) event = true <->
   exists suffix, q = path ++ suffix).
Proof.
  intros Hsite. unfold u32EventBelow. rewrite Hsite.
  cbn [u32PathSite fst snd]. rewrite Nat.eqb_refl. simpl.
  rewrite path_prefix_spec. split; intros [suffix H]; exists suffix.
  - rewrite <- app_assoc in H. exact (app_inv_head _ _ _ H).
  - subst q. now rewrite app_assoc.
Qed.

Local Lemma success_event_path env p e result event :
  traversalExpression env p e = TraverseSuccess result ->
  In event (traversalEvents result) ->
  exists q, u32EventSite event = Some (u32PathSite p q).
Proof.
  intros Hsuccess Hin.
  pose proof (in_map u32EventSite (traversalEvents result) event Hin) as Hsite.
  rewrite (u32_expression_observation_paths _ _ _ _ Hsuccess) in Hsite.
  apply in_map_iff in Hsite as [q [Heq _]].
  now exists q.
Qed.

Local Lemma filter_trace_root env p e result :
  traversalExpression env p e = TraverseSuccess result ->
  filter (u32EventBelow p) (traversalEvents result) = traversalEvents result.
Proof.
  intro Hsuccess.
  rewrite <- (filter_true (traversalEvents result)) at 2. apply filter_ext_in. intros event Hin.
  destruct (success_event_path _ _ _ _ _ Hsuccess Hin) as [q Hq].
  rewrite <- (u32_path_site_nil p) at 1.
  apply (event_below_path p [] q event Hq). now exists q.
Qed.

Local Lemma filter_other_operand env p e result wanted actual path :
  wanted <> actual ->
  traversalExpression env (traversalChild p actual) e = TraverseSuccess result ->
  filter (u32EventBelow (u32PathSite p (wanted :: path)))
    (traversalEvents result) = [].
Proof.
  intros Hne Hsuccess.
  rewrite <- (filter_false (traversalEvents result)).
  apply filter_ext_in. intros event Hin.
  destruct (success_event_path _ _ _ _ _ Hsuccess Hin) as [q Hq].
  rewrite u32_path_site_cons in Hq.
  destruct (u32EventBelow (u32PathSite p (wanted :: path)) event) eqn:Hbelow;
    [|reflexivity].
  apply (event_below_path _ _ _ _ Hq) in Hbelow as [suffix Heq].
  simpl in Heq. congruence.
Qed.

Local Lemma filter_parent_calc p d path lp rp op a b z :
  u32EventBelow (u32PathSite p (d :: path)) (TraverseCalc p lp rp op a b z) = false.
Proof.
  destruct (u32EventBelow (u32PathSite p (d :: path))
    (TraverseCalc p lp rp op a b z)) eqn:Hbelow; [|reflexivity].
  assert (Hsite : u32EventSite (TraverseCalc p lp rp op a b z) =
    Some (u32PathSite p [])) by now rewrite u32_path_site_nil.
  apply (event_below_path _ _ _ _ Hsite) in Hbelow as [suffix Heq].
  discriminate Heq.
Qed.

Local Lemma success_binary_trace env p op l r result :
  traversalExpression env p (TraverseBinary op l r) = TraverseSuccess result ->
  exists left right,
    traversalExpression env (traversalChild p LeftOperand) l = TraverseSuccess left /\
    traversalExpression env (traversalChild p RightOperand) r = TraverseSuccess right /\
    traversalEvents result =
      traversalEvents left ++ traversalEvents right ++
      [TraverseCalc p (traversalChild p LeftOperand) (traversalChild p RightOperand)
       op (traversalNumber left) (traversalNumber right) (traversalNumber result)].
Proof.
  intro Hsuccess.
  destruct (traversalExpression env (traversalChild p LeftOperand) l)
    as [left|] eqn:Hl.
  2: { cbn [traversalExpression] in Hsuccess. rewrite Hl in Hsuccess. discriminate. }
  destruct (traversalExpression env (traversalChild p RightOperand) r)
    as [right|] eqn:Hr.
  2: { cbn [traversalExpression] in Hsuccess. rewrite Hl in Hsuccess.
       cbn [traversalThen] in Hsuccess. rewrite Hr in Hsuccess. discriminate. }
  destruct (traversal_successful_binary_order _ _ _ _ _ _ _ _ Hl Hr Hsuccess)
    as [_ [Hevents _]].
  now exists left, right.
Qed.

(* The exact ordered trace at a child coordinate can be recovered from a
   successful enclosing expression. Selection uses the event's own site:
   a parent calculation that references the child is outside the subtree. *)
Theorem u32_success_subtree_exact_trace env p e path sub result :
  u32AtPath e path = Some sub ->
  traversalExpression env p e = TraverseSuccess result ->
  exists local,
    traversalExpression env (u32PathSite p path) sub = TraverseSuccess local /\
    filter (u32EventBelow (u32PathSite p path)) (traversalEvents result) =
      traversalEvents local.
Proof.
  revert p e result.
  induction path as [|d path IH]; intros p e result Hsub Hsuccess.
  - simpl in Hsub. injection Hsub as <-. rewrite u32_path_site_nil.
    exists result. split; [exact Hsuccess|now apply (filter_trace_root env p e)].
  - destruct d, e; cbn [u32AtPath] in Hsub; try discriminate.
    + rewrite <- u32_path_site_cons. eapply IH; eauto.
    + destruct (success_binary_trace _ _ _ _ _ _ Hsuccess)
        as [left [right [Hl [Hr Hevents]]]].
      destruct (IH _ _ _ Hsub Hl) as [local [Hlocal Hfilter]].
      exists local. rewrite u32_path_site_cons in Hlocal, Hfilter.
      split; [exact Hlocal|].
      rewrite Hevents, !filter_app, Hfilter,
        (filter_other_operand env p e2 right LeftOperand RightOperand path ltac:(discriminate) Hr).
      cbn [filter]. now rewrite filter_parent_calc, app_nil_r.
    + destruct (success_binary_trace _ _ _ _ _ _ Hsuccess)
        as [left [right [Hl [Hr Hevents]]]].
      destruct (IH _ _ _ Hsub Hr) as [local [Hlocal Hfilter]].
      exists local. rewrite u32_path_site_cons in Hlocal, Hfilter.
      split; [exact Hlocal|].
      rewrite Hevents, !filter_app, Hfilter,
        (filter_other_operand env p e1 left RightOperand LeftOperand path ltac:(discriminate) Hl).
      cbn [filter]. now rewrite filter_parent_calc, app_nil_r.
Qed.

Corollary u32_success_subtree_identity_separates_trace env other p e edited path
    sub replacement result replay local alternative :
  u32AtPath e path = Some sub ->
  u32AtPath edited path = Some replacement ->
  traversalExpression env p e = TraverseSuccess result ->
  traversalExpression other p edited = TraverseSuccess replay ->
  traversalExpression env (u32PathSite p path) sub = TraverseSuccess local ->
  traversalExpression other (u32PathSite p path) replacement = TraverseSuccess alternative ->
  traversalEvents local <> traversalEvents alternative ->
  traversalEvents result <> traversalEvents replay.
Proof.
  intros Hsub Hreplacement Hresult Hreplay Hlocal Halternative Hdifferent Heq.
  destruct (u32_success_subtree_exact_trace _ _ _ _ _ _ Hsub Hresult)
    as [first [Hfirst Hfilter]].
  destruct (u32_success_subtree_exact_trace _ _ _ _ _ _ Hreplacement Hreplay)
    as [second [Hsecond Hother]].
  rewrite Hlocal in Hfirst. injection Hfirst as <-.
  rewrite Halternative in Hsecond. injection Hsecond as <-.
  apply Hdifferent. now rewrite <- Hfilter, <- Hother, Heq.
Qed.

Local Definition sampleBinding index token : TraversalBinding :=
  {| traversalBinder := (index, token);
     traversalRhs := traversalStatement index;
     traversalRoot := NamedRoot (if Nat.eqb index 0 then "a" else "b")%string;
     traversalValue := 1 |}.

Local Definition sampleEnv : TraversalMap :=
  traversalInsert (traversalInsert traversalEmpty "a" (sampleBinding 0 4))
    "b" (sampleBinding 1 11).

Local Definition sampleExpr left right :=
  TraverseBinary TraverseSubtract
    (TraverseGroup (TraverseName left)) (TraverseName right).

Example u32_nested_equal_value_swap_keeps_distinct_operand_trace :
  let p := traversalStatement 2 in
  let path := [LeftOperand; ThroughGroup] in
  let original := traversalExpression sampleEnv p (sampleExpr "a" "b") in
  let swapped := traversalExpression sampleEnv p (sampleExpr "b" "a") in
  exists first second,
    original = TraverseSuccess first /\
    swapped = TraverseSuccess second /\
    traversalNumber first = traversalNumber second /\
    filter (u32EventBelow (u32PathSite p path)) (traversalEvents first) =
      [TraverseRead (u32PathSite p path) "a" (sampleBinding 0 4)] /\
    filter (u32EventBelow (u32PathSite p path)) (traversalEvents second) =
      [TraverseRead (u32PathSite p path) "b" (sampleBinding 1 11)].
Proof. do 2 eexists. repeat split; reflexivity. Qed.

Example u32_literal_operand_does_not_inherit_parent_calculation :
  let p := traversalStatement 0 in
  let outcome := traversalExpression traversalEmpty p
    (TraverseBinary TraverseMultiply (TraverseNumber 2) (TraverseNumber 3)) in
  exists result, outcome = TraverseSuccess result /\
    filter (u32EventBelow (u32PathSite p [RightOperand])) (traversalEvents result) = [].
Proof. eexists. split; reflexivity. Qed.
