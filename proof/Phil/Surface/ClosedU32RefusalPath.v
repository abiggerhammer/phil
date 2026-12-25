From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool.
From Phil.Core Require Import NumericSemantics Scalar.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32FirstRangeFailure.
Import ListNotations.
Open Scope Z_scope.

(* #2077 N1-A. For the normalized UIntPlan expression traversal, identify
   the actual failing subtree and prove that unvisited right siblings can
   be arbitrary, including unbound names. Unlike a fully resolved range
   inventory, this does not assume successful name resolution anywhere
   after the failure. Derived from the left/right sequencing of
   Compiler.lowerUIntExpression and reconstructClosedUInt.expectedExpr;
   not a claim about source parsing, extents or the concrete Text codec. *)

Fixpoint u32AtPath (e : TraversalExpr) (path : list TraversalDirection) {struct path}
    : option TraversalExpr :=
  match path with
  | [] => Some e
  | ThroughGroup :: rest =>
      match e with TraverseGroup child => u32AtPath child rest | _ => None end
  | LeftOperand :: rest =>
      match e with TraverseBinary _ l _ => u32AtPath l rest | _ => None end
  | RightOperand :: rest =>
      match e with TraverseBinary _ _ r => u32AtPath r rest | _ => None end
  end.

Definition u32PathSite (p : TraversalSite) (path : list TraversalDirection)
    : TraversalSite := (fst p, (snd p ++ path)%list).

Lemma u32_path_site_nil p : u32PathSite p [] = p.
Proof. destruct p; unfold u32PathSite; simpl; now rewrite app_nil_r. Qed.

Lemma u32_path_site_cons p d path :
  u32PathSite (traversalChild p d) path = u32PathSite p (d :: path).
Proof.
  destruct p; unfold u32PathSite, traversalChild; simpl.
  now rewrite <- app_assoc.
Qed.

(* Terminal evidence at the reached site. For an operation, both exact
   operand evaluations have succeeded before Core refuses its result.
   A name is a failure only for an absent binding, never merely an
   equal-valued binding or an out-of-range result at an unrelated site. *)
Inductive U32RefusalHere (env : TraversalMap) (p : TraversalSite) :
    TraversalExpr -> TraversalRefusal -> Prop :=
| u32_here_literal z :
    traversalInRange z = false ->
    U32RefusalHere env p (TraverseNumber z) (TraverseLiteralRange p z)
| u32_here_unbound name :
    env name = None ->
    U32RefusalHere env p (TraverseName name) (TraverseUnbound p name)
| u32_here_operation op l r left right :
    traversalExpression env (traversalChild p LeftOperand) l = TraverseSuccess left ->
    traversalExpression env (traversalChild p RightOperand) r = TraverseSuccess right ->
    traversalInRange (traversalMath op (traversalNumber left) (traversalNumber right)) = false ->
    U32RefusalHere env p (TraverseBinary op l r)
      (TraverseOperationRange p op (traversalNumber left) (traversalNumber right)
        (traversalMath op (traversalNumber left) (traversalNumber right))).

Lemma u32_refusal_here_sound env p e error :
  U32RefusalHere env p e error -> traversalExpression env p e = TraverseFailure error.
Proof.
  intros H; destruct H as [z Hz|name Hname|op l r left right Hl Hr Hrange]; simpl.
  - now rewrite Hz.
  - now rewrite Hname.
  - rewrite Hl; simpl. rewrite Hr; simpl. now rewrite Hrange.
Qed.

(* The witness walks only the path that was reached. Going right requires
   exact successful evaluation of the left sibling; going left does not
   need any information about its right sibling. *)
Inductive U32RefusalPath (env : TraversalMap) :
    TraversalSite -> TraversalExpr -> list TraversalDirection -> TraversalRefusal -> Prop :=
| u32_path_here p e error :
    U32RefusalHere env p e error ->
    U32RefusalPath env p e [] error
| u32_path_group p child path error :
    U32RefusalPath env (traversalChild p ThroughGroup) child path error ->
    U32RefusalPath env p (TraverseGroup child) (ThroughGroup :: path) error
| u32_path_left p op l r path error :
    U32RefusalPath env (traversalChild p LeftOperand) l path error ->
    U32RefusalPath env p (TraverseBinary op l r) (LeftOperand :: path) error
| u32_path_right p op l r path error left :
    traversalExpression env (traversalChild p LeftOperand) l = TraverseSuccess left ->
    U32RefusalPath env (traversalChild p RightOperand) r path error ->
    U32RefusalPath env p (TraverseBinary op l r) (RightOperand :: path) error.

Theorem u32_refusal_path_sound env p e path error :
  U32RefusalPath env p e path error ->
  traversalExpression env p e = TraverseFailure error.
Proof.
  intros H. induction H.
  - now apply u32_refusal_here_sound.
  - exact IHU32RefusalPath.
  - now apply traversal_left_refusal.
  - eapply traversal_right_refusal; eauto.
Qed.

Theorem u32_refusal_path_complete env p e error :
  traversalExpression env p e = TraverseFailure error ->
  exists path, U32RefusalPath env p e path error.
Proof.
  revert p error.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p error H; simpl in H.
  - destruct (traversalInRange z) eqn:Hz; [discriminate|].
    inversion H; subst. exists []. constructor. now constructor.
  - destruct (env name) eqn:Hname; [discriminate|].
    inversion H; subst. exists []. constructor. now constructor.
  - destruct (IH _ _ H) as [path Hpath].
    exists (ThroughGroup :: path). now constructor.
  - destruct (traversalExpression env (traversalChild p LeftOperand) l)
      as [left|err] eqn:Hl; simpl in H.
    + destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [right|err] eqn:Hr; simpl in H.
      * destruct (traversalInRange (traversalMath op (traversalNumber left)
          (traversalNumber right))) eqn:Hz; [discriminate|].
        inversion H; subst. exists []. constructor.
        eapply u32_here_operation; eauto.
      * inversion H; subst. destruct (IHr _ _ Hr) as [path Hpath].
        exists (RightOperand :: path). eapply u32_path_right; eauto.
    + inversion H; subst. destruct (IHl _ _ Hl) as [path Hpath].
      exists (LeftOperand :: path). now constructor.
Qed.

Definition u32RefusalSite (error : TraversalRefusal) : option TraversalSite :=
  match error with
  | TraverseDuplicate _ => None
  | TraverseUnbound p _ | TraverseLiteralRange p _ | TraverseOperationRange p _ _ _ _ => Some p
  end.

Theorem u32_refusal_path_exact_subtree env p e path error :
  U32RefusalPath env p e path error ->
  exists subtree, u32AtPath e path = Some subtree /\
    U32RefusalHere env (u32PathSite p path) subtree error /\
    u32RefusalSite error = Some (u32PathSite p path).
Proof.
  intros H. induction H.
  - exists e. simpl. rewrite u32_path_site_nil. split; [reflexivity|]. split; [exact H|].
    destruct H; reflexivity.
  - destruct IHU32RefusalPath as [subtree [Hsub [Hhere Hsite]]].
    exists subtree. simpl. rewrite <- u32_path_site_cons. auto.
  - destruct IHU32RefusalPath as [subtree [Hsub [Hhere Hsite]]].
    exists subtree. simpl. rewrite <- u32_path_site_cons. auto.
  - destruct IHU32RefusalPath as [subtree [Hsub [Hhere Hsite]]].
    exists subtree. simpl. rewrite <- u32_path_site_cons. auto.
Qed.

Theorem u32_refusal_path_unique env p e error path other :
  U32RefusalPath env p e path error ->
  U32RefusalPath env p e other error -> path = other.
Proof.
  intros Hp Ho.
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hp) as [a [_ [_ Ha]]].
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Ho) as [b [_ [_ Hb]]].
  rewrite Ha in Hb. injection Hb as Heq.
  destruct p; unfold u32PathSite in Heq; simpl in Heq.
  now apply app_inv_head in Heq.
Qed.

Theorem u32_expression_failure_unique_site env p e error :
  traversalExpression env p e = TraverseFailure error <->
  exists! path, U32RefusalPath env p e path error.
Proof.
  split.
  - intro H. destruct (u32_refusal_path_complete _ _ _ _ H) as [path Hpath].
    exists path. split; [exact Hpath|].
    intros other Hother. eapply u32_refusal_path_unique; eauto.
  - intros [path [Hpath _]]. now apply (u32_refusal_path_sound _ _ _ path).
Qed.

(* Failed arithmetic sites have two admitted operands under the same
   well-typed environment and a genuinely unrepresentable result. This
   composes the precise reached subtree with the existing Core scalar gate. *)
Theorem u32_refused_operation_operands env p e q op a b z :
  TraversalWellTyped env ->
  traversalExpression env p e = TraverseFailure (TraverseOperationRange q op a b z) ->
  exists path l r left right,
    q = u32PathSite p path /\
    u32AtPath e path = Some (TraverseBinary op l r) /\
    traversalExpression env (traversalChild q LeftOperand) l = TraverseSuccess left /\
    traversalExpression env (traversalChild q RightOperand) r = TraverseSuccess right /\
    a = traversalNumber left /\ b = traversalNumber right /\
    z = traversalMath op a b /\
    (0 <= a /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat a))) /\
    (0 <= b /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat b))) /\
    closedUIntRange z = false.
Proof.
  intros Htyped H.
  destruct (u32_refusal_path_complete _ _ _ _ H) as [path Hp].
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hp) as [sub [Hsub [Hhere Hsite]]].
  simpl in Hsite. assert (q = u32PathSite p path) as Hq by congruence.
  subst q. inversion Hhere as [v Hv|name Hn|operator l r left right Hl Hr Hrange]; subst.
  pose proof (traversal_expression_typed _ _ _ _ Htyped Hl) as [Hlv _].
  pose proof (traversal_expression_typed _ _ _ _ Htyped Hr) as [Hrv _].
  apply closed_uint_range_scalar in Hlv. apply closed_uint_range_scalar in Hrv.
  exists path, l, r, left, right.
  split; [reflexivity|]. split; [exact Hsub|].
  split; [exact Hl|]. split; [exact Hr|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hlv|]. split; [exact Hrv|exact Hrange].
Qed.

(* Substitute a completely arbitrary expression for each skipped right
   sibling, while retaining the reached subtree and all preceding left
   siblings. The result is defined only for a structurally valid path. *)
Fixpoint u32ReplaceSkippedRights (e : TraversalExpr)
    (path : list TraversalDirection) (replacement : TraversalExpr) {struct path}
    : option TraversalExpr :=
  match path with
  | [] => Some e
  | ThroughGroup :: rest =>
      match e with
      | TraverseGroup child =>
          option_map TraverseGroup (u32ReplaceSkippedRights child rest replacement)
      | _ => None end
  | LeftOperand :: rest =>
      match e with
      | TraverseBinary op l _ =>
          option_map (fun child => TraverseBinary op child replacement)
            (u32ReplaceSkippedRights l rest replacement)
      | _ => None end
  | RightOperand :: rest =>
      match e with
      | TraverseBinary op l r =>
          option_map (TraverseBinary op l) (u32ReplaceSkippedRights r rest replacement)
      | _ => None end
  end.

Theorem u32_refusal_ignores_skipped_rights env p e path error replacement :
  U32RefusalPath env p e path error ->
  exists altered,
    u32ReplaceSkippedRights e path replacement = Some altered /\
    U32RefusalPath env p altered path error /\
    u32AtPath altered path = u32AtPath e path.
Proof.
  intros H. induction H.
  - exists e. simpl. repeat split. now constructor.
  - destruct IHU32RefusalPath as [altered [Ha [Hp Hsub]]].
    exists (TraverseGroup altered). simpl. rewrite Ha.
    repeat split; auto. now constructor.
  - destruct IHU32RefusalPath as [altered [Ha [Hp Hsub]]].
    exists (TraverseBinary op altered replacement). simpl. rewrite Ha.
    repeat split; auto. now constructor.
  - destruct IHU32RefusalPath as [altered [Ha [Hp Hsub]]].
    exists (TraverseBinary op l altered). simpl. rewrite Ha.
    repeat split; auto. eapply u32_path_right; eauto.
Qed.

Corollary u32_both_traversals_preserve_reached_refusal env bindings p e path error replacement :
  TraversalEnvironmentsAgree env bindings ->
  U32RefusalPath env p e path error ->
  exists altered, u32ReplaceSkippedRights e path replacement = Some altered /\
    traversalExpression env p altered = TraverseFailure error /\
    traversalExpression (traversalLookup bindings) p altered = TraverseFailure error.
Proof.
  intros Hagree Hp.
  destruct (u32_refusal_ignores_skipped_rights _ _ _ _ _ replacement Hp)
    as [altered [Ha [Hpath _]]].
  exists altered. split; [exact Ha|].
  pose proof (u32_refusal_path_sound _ _ _ _ _ Hpath) as H.
  split; [exact H|now rewrite <- (traversal_expression_agrees _ _ _ _ Hagree)].
Qed.

Open Scope string_scope.
Definition u32OverflowChild :=
  TraverseBinary TraverseAdd (TraverseNumber 4294967295) (TraverseNumber 1).
Definition u32RefusalFixture :=
  TraverseBinary TraverseSubtract (TraverseGroup u32OverflowChild) (TraverseNumber 1).
Definition u32RefusalFixtureError :=
  TraverseOperationRange (traversalChild
    (traversalChild (traversalStatement 0) LeftOperand) ThroughGroup)
    TraverseAdd 4294967295 1 4294967296.

Example u32_refusal_despite_repair_and_unbound_suffix :
  U32RefusalPath traversalEmpty (traversalStatement 0) u32RefusalFixture
    [LeftOperand; ThroughGroup] u32RefusalFixtureError /\
  u32ReplaceSkippedRights u32RefusalFixture [LeftOperand; ThroughGroup]
    (TraverseName "unbound") =
    Some (TraverseBinary TraverseSubtract (TraverseGroup u32OverflowChild)
      (TraverseName "unbound")) /\
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseSubtract (TraverseGroup u32OverflowChild)
      (TraverseName "unbound")) = TraverseFailure u32RefusalFixtureError.
Proof.
  split.
  - apply u32_path_left, u32_path_group, u32_path_here.
    unfold u32OverflowChild, u32RefusalFixtureError.
    apply (u32_here_operation traversalEmpty _ TraverseAdd (TraverseNumber 4294967295) (TraverseNumber 1)
      {| traversalNumber := 4294967295; traversalAlias := None; traversalEvents := [] |}
      {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |});
      reflexivity.
  - split; reflexivity.
Qed.

Example u32_refusal_right_requires_successful_left :
  ~ U32RefusalPath traversalEmpty (traversalStatement 0)
      (TraverseBinary TraverseAdd (TraverseName "missing") u32OverflowChild)
      [RightOperand]
      (TraverseOperationRange (traversalChild (traversalStatement 0) RightOperand)
        TraverseAdd 4294967295 1 4294967296).
Proof. intro H. inversion H; subst; discriminate. Qed.
