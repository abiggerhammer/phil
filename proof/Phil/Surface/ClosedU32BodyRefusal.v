From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32RefusalPath.
Import ListNotations.
Open Scope Z_scope.

(* #2077 N1-A: the normalized producer and verifier traverse let statements
   before the return. The expression-level refusal path does not itself
   locate the first failing statement: in particular TraverseDuplicate has
   no expression site and guards the RHS entirely. Witness the reached
   statement without requiring any semantics for the skipped suffix. *)

Inductive U32BodyRefusal :
  TraversalList -> nat -> list TraversalLet -> TraversalExpr ->
  nat -> TraversalRefusal -> Prop :=
| u32_body_terminal bindings index terminal path error :
    U32RefusalPath (traversalLookup bindings) (traversalStatement index)
      terminal path error ->
    U32BodyRefusal bindings index [] terminal 0 error
| u32_body_duplicate bindings index decl rest terminal prior :
    traversalLookup bindings (traversalName decl) = Some prior ->
    U32BodyRefusal bindings index (decl :: rest) terminal 0
      (TraverseDuplicate (traversalName decl))
| u32_body_rhs bindings index decl rest terminal path error :
    traversalLookup bindings (traversalName decl) = None ->
    U32RefusalPath (traversalLookup bindings) (traversalStatement index)
      (traversalExpressionRhs decl) path error ->
    U32BodyRefusal bindings index (decl :: rest) terminal 0 error
| u32_body_next bindings index decl rest terminal result offset error :
    traversalLookup bindings (traversalName decl) = None ->
    traversalExpression (traversalLookup bindings) (traversalStatement index)
      (traversalExpressionRhs decl) = TraverseSuccess result ->
    U32BodyRefusal
      ((traversalName decl, traversalBindingOf index decl result) :: bindings)
      (S index) rest terminal offset error ->
    U32BodyRefusal bindings index (decl :: rest) terminal (S offset) error.

Theorem u32_body_refusal_sound bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error ->
  traversalReconstruct bindings index decls terminal = TraverseFailure error.
Proof.
  intro H. induction H; simpl.
  - now rewrite (u32_refusal_path_sound _ _ _ _ _ H).
  - now rewrite H.
  - now rewrite H, (u32_refusal_path_sound _ _ _ _ _ H0).
  - rewrite H, H0. simpl. now rewrite IHU32BodyRefusal.
Qed.

Theorem u32_body_refusal_complete bindings index decls terminal error :
  traversalReconstruct bindings index decls terminal = TraverseFailure error ->
  exists offset, U32BodyRefusal bindings index decls terminal offset error.
Proof.
  revert bindings index.
  induction decls as [|decl rest IH]; intros bindings index H; simpl in H.
  - destruct (traversalExpression (traversalLookup bindings)
      (traversalStatement index) terminal) as [result|err] eqn:Ht;
      simpl in H; [discriminate|].
    inversion H; subst. destruct (u32_refusal_path_complete _ _ _ _ Ht)
      as [path Hpath]. exists 0%nat. eapply u32_body_terminal; eauto.
  - destruct (traversalLookup bindings (traversalName decl)) as [prior|] eqn:Hb.
    + inversion H; subst. exists 0%nat. eapply u32_body_duplicate; eauto.
    + destruct (traversalExpression (traversalLookup bindings)
        (traversalStatement index) (traversalExpressionRhs decl))
        as [result|err] eqn:Hr; simpl in H.
      * destruct (traversalReconstruct
          ((traversalName decl, traversalBindingOf index decl result) :: bindings)
          (S index) rest terminal) as [events|err] eqn:Hs;
          simpl in H; [discriminate|].
        inversion H; subst. destruct (IH _ _ Hs) as [offset Hoff].
        exists (S offset). eapply u32_body_next; eauto.
      * inversion H; subst. destruct (u32_refusal_path_complete _ _ _ _ Hr)
          as [path Hpath]. exists 0%nat. eapply u32_body_rhs; eauto.
Qed.

Theorem u32_body_refusal_unique bindings index decls terminal offset error other err :
  U32BodyRefusal bindings index decls terminal offset error ->
  U32BodyRefusal bindings index decls terminal other err ->
  offset = other /\ error = err.
Proof.
  intros H Hother.
  assert (He : error = err).
  { pose proof (u32_body_refusal_sound _ _ _ _ _ _ H) as Ha.
    pose proof (u32_body_refusal_sound _ _ _ _ _ _ Hother) as Hb.
    rewrite Ha in Hb. now inversion Hb. }
  split; [|exact He]. clear He.
  revert other err Hother.
  induction H; intros other err Hother; inversion Hother; subst; try reflexivity;
    try congruence.
  - pose proof (u32_refusal_path_sound _ _ _ _ _ H0) as Hfail. congruence.
  - pose proof (u32_refusal_path_sound _ _ _ _ _ H10) as Hfail. congruence.
  - assert (result = result0) by congruence. subst result0.
    f_equal. eapply IHU32BodyRefusal; eauto.
Qed.

Corollary u32_closed_body_refusal_unique_position decls terminal error :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error <->
  exists! offset, U32BodyRefusal [] 0 decls terminal offset error.
Proof.
  rewrite traversal_closed_plan_agrees. split.
  - intro H. destruct (u32_body_refusal_complete _ _ _ _ _ H) as [offset Hoff].
    exists offset. split; [exact Hoff|].
    intros other Hother. destruct (u32_body_refusal_unique _ _ _ _ _ _ _ _ Hoff Hother)
      as [He _]. exact He.
  - intros [offset [Hoff _]]. now apply (u32_body_refusal_sound _ _ _ _ offset).
Qed.

Theorem u32_body_refusal_offset_bound bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error ->
  (offset <= List.length decls)%nat.
Proof. intro H. induction H; simpl; lia. Qed.

(* Unlike expression refusals, a duplicate's diagnostic has no path. Even
   in that case the first rejecting statement's ordinal is unique. For a
   range or unbound diagnostic it agrees with the actual reported path. *)
Theorem u32_body_refusal_site_ordinal bindings index decls terminal offset error site :
  U32BodyRefusal bindings index decls terminal offset error ->
  u32RefusalSite error = Some site ->
  fst site = (index + offset)%nat.
Proof.
  intros H. induction H; intro Hsite.
  - destruct (u32_refusal_path_exact_subtree _ _ _ _ _ H)
      as [subtree [Hsub [Hhere Hpath]]].
    rewrite Hsite in Hpath. inversion Hpath; subst. unfold u32PathSite, traversalStatement. simpl. lia.
  - discriminate.
  - destruct (u32_refusal_path_exact_subtree _ _ _ _ _ H0)
      as [subtree [Hsub [Hhere Hpath]]].
    rewrite Hsite in Hpath. inversion Hpath; subst. unfold u32PathSite, traversalStatement. simpl. lia.
  - specialize (IHU32BodyRefusal Hsite). lia.
Qed.

(* If a let (not the terminal return) stopped the traversal, neither an
   arbitrary remainder of declarations nor an arbitrary return can repair
   the refusal. In particular no well-formedness of the replacement suffix
   is needed. Retain the exact source identity of the reached prefix. *)
Theorem u32_body_refusal_skips_suffix bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error ->
  (offset < List.length decls)%nat ->
  forall suffix newTerminal,
    U32BodyRefusal bindings index
      (firstn (S offset) decls ++ suffix) newTerminal offset error.
Proof.
  intros H. induction H; intros Hbound suffix newTerminal; simpl in *.
  - lia.
  - eapply u32_body_duplicate; eauto.
  - eapply u32_body_rhs; eauto.
  - eapply u32_body_next; eauto. apply IHU32BodyRefusal. lia.
Qed.

Corollary u32_body_failure_skips_suffix_both map bindings index reversed decls terminal offset error :
  TraversalEnvironmentsAgree map bindings ->
  U32BodyRefusal bindings index decls terminal offset error ->
  (offset < List.length decls)%nat ->
  forall suffix newTerminal,
    traversalReconstruct bindings index (firstn (S offset) decls ++ suffix) newTerminal
      = TraverseFailure error /\
    traversalLower map index reversed (firstn (S offset) decls ++ suffix) newTerminal
      = TraverseFailure error.
Proof.
  intros Hagree H Hbound suffix newTerminal.
  pose proof (u32_body_refusal_skips_suffix _ _ _ _ _ _ H Hbound suffix newTerminal) as Hstop.
  pose proof (u32_body_refusal_sound _ _ _ _ _ _ Hstop) as Hfail.
  split; [exact Hfail|].
  rewrite (traversal_lower_reconstruct_agree _ _ _ _ _ _ Hagree), Hfail.
  reflexivity.
Qed.

(* A duplicate checks its exact earlier name binding before even visiting
   the new RHS. This law does not rely on equal numeric values. *)
Theorem u32_body_duplicate_ignores_rhs bindings index name token rhs alternate rest terminal prior :
  traversalLookup bindings name = Some prior ->
  traversalReconstruct bindings index (traversalDecl name token rhs :: rest) terminal =
    TraverseFailure (TraverseDuplicate name) /\
  traversalReconstruct bindings index (traversalDecl name token alternate :: rest) terminal =
    TraverseFailure (TraverseDuplicate name).
Proof. intro H. simpl. now rewrite H. Qed.

Definition u32BodyPrefix := traversalDecl "a"%string 2%nat (TraverseNumber (2^32 - 1)).
Definition u32BodyOverflow := traversalDecl "b"%string 11%nat
  (TraverseBinary TraverseSubtract
    (TraverseBinary TraverseAdd (TraverseName "a"%string) (TraverseNumber 1))
    (TraverseNumber 1)).
Definition u32BodySuffix := traversalDecl "skipped"%string 20%nat (TraverseName "absent"%string).

Example u32_body_refusal_named_prefix_overflow :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix; u32BodyOverflow; u32BodySuffix]
    (TraverseNumber 0) =
  TraverseFailure (TraverseOperationRange (1%nat, [LeftOperand])
    TraverseAdd (2^32 - 1) 1 (2^32)).
Proof. reflexivity. Qed.

Example u32_body_refusal_duplicate_before_overflow :
  traversalReconstruct [] 0
    [u32BodyPrefix; traversalDecl "a"%string 11%nat (TraverseNumber (2^32));
      u32BodySuffix] (TraverseNumber 0) = TraverseFailure (TraverseDuplicate "a"%string).
Proof. reflexivity. Qed.
