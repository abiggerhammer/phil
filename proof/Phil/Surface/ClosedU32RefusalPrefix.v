From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Core Require Import NumericSemantics Scalar.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32BodyRefusal ClosedU32PrefixReplay ClosedU32FirstRangeFailure.
Import ListNotations.

(* #2077 N1-A. A rejecting body has an exact maximal checked lexical
   prefix, even though its public outcome contains no trace. In particular
   the environment for a refused calculation is the one actually built
   from the preceding source declarations, not a table reconstructed
   from the values in the diagnostic. *)

Lemma u32_checked_prefix_lift_refusal bindings index prefix reached events :
  U32CheckedPrefix bindings index prefix reached events ->
  forall rest terminal offset error,
  U32BodyRefusal reached (index + List.length prefix) rest terminal offset error ->
  U32BodyRefusal bindings index (prefix ++ rest) terminal
    (List.length prefix + offset) error.
Proof.
  intro H. induction H; intros extra terminal offset error Hfail; simpl.
  - now rewrite Nat.add_0_r in Hfail.
  - eapply u32_body_next; eauto. apply IHU32CheckedPrefix.
    replace (S index + List.length rest)%nat with (index + S (List.length rest))%nat by lia.
    exact Hfail.
Qed.

Theorem u32_body_refusal_factor bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error ->
  exists reached events,
    U32CheckedPrefix bindings index (firstn offset decls) reached events /\
    U32BodyRefusal reached (index + offset) (skipn offset decls) terminal 0 error.
Proof.
  intro H. induction H; simpl.
  - exists bindings, []. rewrite Nat.add_0_r. split; [constructor|econstructor; eauto].
  - exists bindings, []. rewrite Nat.add_0_r. split; [constructor|eapply u32_body_duplicate; eauto].
  - exists bindings, []. rewrite Nat.add_0_r. split; [constructor|eapply u32_body_rhs; eauto].
  - destruct IHU32BodyRefusal as (reached & events & Hprefix & Hstop).
    exists reached, (traversalLetEvents index decl result ++ events)%list.
    split; [econstructor; eauto|].
    replace (index + S offset)%nat with (S index + offset)%nat by lia. exact Hstop.
Qed.

Theorem u32_body_refusal_factor_iff bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error <->
  (offset <= List.length decls)%nat /\
  exists reached events,
    U32CheckedPrefix bindings index (firstn offset decls) reached events /\
    U32BodyRefusal reached (index + offset) (skipn offset decls) terminal 0 error.
Proof.
  split.
  - intro H. split; [eapply u32_body_refusal_offset_bound; eauto|now apply u32_body_refusal_factor].
  - intros (Hbound & reached & events & Hprefix & Hstop).
    assert (Hlen : List.length (firstn offset decls) = offset).
    { rewrite length_firstn. lia. }
    pose proof (u32_checked_prefix_lift_refusal _ _ _ _ _ Hprefix
      (skipn offset decls) terminal 0%nat error) as Hlift.
    rewrite Hlen, firstn_skipn, Nat.add_0_r in Hlift. now apply Hlift.
Qed.

(* This proof compares the same checked declarations, not just lengths.
   No prefix containing the rejecting declaration can have a successful
   replay. The upper bound on k also excludes the trivial overshoot of
   firstn beyond a body whose return was refused. *)
Theorem u32_checked_prefix_cannot_cross_refusal bindings index decls terminal offset error :
  U32BodyRefusal bindings index decls terminal offset error ->
  forall k reached events,
    (k <= List.length decls)%nat ->
    U32CheckedPrefix bindings index (firstn k decls) reached events ->
    (k <= offset)%nat.
Proof.
  intro H. induction H; intros k reached events Hk Hp; simpl in Hk.
  - lia.
  - destruct k; [lia|]. simpl in Hp. inversion Hp; subst; congruence.
  - destruct k; [lia|]. simpl in Hp. inversion Hp; subst.
    pose proof (u32_refusal_path_sound _ _ _ _ _ H0) as Hfail. congruence.
  - destruct k as [|k]; [lia|]. simpl in Hp. inversion Hp; subst.
    assert (result0 = result) by congruence. subst result0.
    assert (Hle : (k <= List.length rest)%nat) by lia.
    match goal with
    | Htail : U32CheckedPrefix _ _ (firstn k rest) _ _ |- _ =>
      specialize (IHU32BodyRefusal _ _ _ Hle Htail)
    end. lia.
Qed.

Theorem u32_checked_prefix_preserves_typed bindings index prefix reached events :
  TraversalWellTyped (traversalLookup bindings) ->
  U32CheckedPrefix bindings index prefix reached events ->
  TraversalWellTyped (traversalLookup reached) /\
  Forall TraversalEventValid events.
Proof.
  intros Htyped H. induction H.
  - split; [exact Htyped|constructor].
  - pose proof (traversal_expression_typed _ _ _ _ Htyped H0) as [Hv [Hes Ha]].
    assert (Hnext : TraversalWellTyped (traversalLookup
        ((traversalName decl, traversalBindingOf index decl result) :: bindings))).
    { apply traversal_lookup_extend_typed; [exact Htyped|exact Hv]. }
    destruct (IHU32CheckedPrefix Hnext) as [Hreached Hsuffix].
    split; [exact Hreached|].
    apply Forall_app. split; [|exact Hsuffix].
    unfold traversalLetEvents. apply Forall_app. split; [exact Hes|].
    constructor; [|constructor]. simpl. split; [exact Hv|].
    intros prior Hprior. rewrite Hprior. split; [now apply Ha|reflexivity].
Qed.

Corollary u32_closed_refusal_maximal_checked_prefix decls terminal error :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure error ->
  exists offset reached events,
    (offset <= List.length decls)%nat /\
    U32CheckedPrefix [] 0 (firstn offset decls) reached events /\
    U32BodyRefusal reached offset (skipn offset decls) terminal 0 error /\
    TraversalWellTyped (traversalLookup reached) /\
    Forall TraversalEventValid events /\
    (forall k other earlier, (k <= List.length decls)%nat ->
      U32CheckedPrefix [] 0 (firstn k decls) other earlier -> (k <= offset)%nat) /\
    (forall other earlier,
      U32CheckedPrefix [] 0 (firstn offset decls) other earlier ->
      other = reached /\ earlier = events).
Proof.
  rewrite traversal_closed_plan_agrees. intro H.
  destruct (u32_body_refusal_complete _ _ _ _ _ H) as [offset Hfailure].
  destruct (u32_body_refusal_factor _ _ _ _ _ _ Hfailure) as (reached & events & Hp & Hstop).
  assert (Ht : TraversalWellTyped (traversalLookup [])) by (intros name b Hb; discriminate).
  destruct (u32_checked_prefix_preserves_typed _ _ _ _ _ Ht Hp) as [Henv Hevents].
  exists offset, reached, events. split; [eapply u32_body_refusal_offset_bound; eauto|].
  split; [exact Hp|]. split; [exact Hstop|]. split; [exact Henv|].
  split; [exact Hevents|]. split.
  - eapply u32_checked_prefix_cannot_cross_refusal; eauto.
  - intros other earlier Hother. eapply u32_checked_prefix_unique; eauto.
Qed.

(* Within the reached suffix, the current expression is either the next
   declaration's RHS or the actual return. A duplicate cannot be
   misrepresented as a refused arithmetic operation. *)
Definition u32BoundaryExpression (suffix : list TraversalLet) terminal :=
  match suffix with
  | [] => terminal
  | decl :: _ => traversalExpressionRhs decl
  end.

Lemma u32_boundary_operation_refusal reached index suffix terminal q op a b z :
  U32BodyRefusal reached index suffix terminal 0 (TraverseOperationRange q op a b z) ->
  traversalExpression (traversalLookup reached) (traversalStatement index)
    (u32BoundaryExpression suffix terminal) = TraverseFailure (TraverseOperationRange q op a b z).
Proof.
  intro H. inversion H; subst; simpl; eapply u32_refusal_path_sound; eauto.
Qed.

(* Connect the entire failing closed body to its original exact operand
   evaluations and the existing Core scalar gate. For an overflowing
   inner operation, an in-range outer mathematical expression cannot
   manufacture a checked prefix containing the failed statement. *)
Theorem u32_closed_refusal_operation_at_checked_boundary decls terminal q op a b z :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseOperationRange q op a b z) ->
  exists offset reached events path l r left right,
    (offset <= List.length decls)%nat /\
    U32CheckedPrefix [] 0 (firstn offset decls) reached events /\
    Forall TraversalEventValid events /\
    q = u32PathSite (traversalStatement offset) path /\
    u32AtPath (u32BoundaryExpression (skipn offset decls) terminal) path =
      Some (TraverseBinary op l r) /\
    traversalExpression (traversalLookup reached) (traversalChild q LeftOperand) l =
      TraverseSuccess left /\
    traversalExpression (traversalLookup reached) (traversalChild q RightOperand) r =
      TraverseSuccess right /\
    a = traversalNumber left /\ b = traversalNumber right /\
    z = traversalMath op a b /\
    (0 <= a /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat a))) /\
    (0 <= b /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat b))) /\
    closedUIntRange z = false.
Proof.
  intro H.
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ H)
    as (offset & reached & events & Hbound & Hp & Hstop & Htyped & Hevents & _).
  pose proof (u32_boundary_operation_refusal _ _ _ _ _ _ _ _ _ Hstop) as Href.
  destruct (u32_refused_operation_operands _ _ _ _ _ _ _ _ Htyped Href)
    as (path & l & r & left & right & Hfacts).
  exists offset, reached, events, path, l, r, left, right.
  split; [exact Hbound|]. split; [exact Hp|]. split; [exact Hevents|exact Hfacts].
Qed.

(* Concrete boundary: (max+1)-1 has a representable final mathematical
   value, but its let cannot belong to any checked prefix. *)
Example u32_refusal_prefix_no_repaired_binding :
  forall reached events,
  ~ U32CheckedPrefix [] 0 [u32BodyPrefix; u32BodyOverflow] reached events.
Proof.
  intros reached events H.
  assert (Hfail : traversalLower traversalEmpty 0 []
      [u32BodyPrefix; u32BodyOverflow; u32BodySuffix] (TraverseNumber 0) =
      TraverseFailure (TraverseOperationRange (1%nat, [LeftOperand])
        TraverseAdd (2^32 - 1)%Z 1%Z (2^32)%Z)).
  { exact u32_body_refusal_named_prefix_overflow. }
  destruct (u32_closed_refusal_maximal_checked_prefix _ _ _ Hfail)
    as (offset & reached' & events' & Hbound & Hp & Hstop & Htyped & Hev & Hmax & Hu).
  pose proof (u32_body_refusal_site_ordinal _ _ _ _ _ _ _ Hstop eq_refl) as Hsite.
  simpl in Hsite. specialize (Hmax 2%nat reached events ltac:(simpl; lia) H).
  lia.
Qed.

Lemma u32_checked_prefix_truncate bindings index prefix reached events :
  U32CheckedPrefix bindings index prefix reached events ->
  forall k, exists other earlier,
    U32CheckedPrefix bindings index (firstn k prefix) other earlier.
Proof.
  intro H. induction H; intro k.
  - rewrite firstn_nil. exists bindings, []. constructor.
  - destruct k as [|k].
    + exists bindings, []. constructor.
    + destruct (IHU32CheckedPrefix k) as (other & earlier & Hshort).
      exists other, (traversalLetEvents index decl result ++ earlier)%list.
      econstructor; eauto.
Qed.

(* Exactly the prefixes at or before the reported refusal are replayable.
   This also covers a refusal in the terminal return (offset = length). *)
Theorem u32_body_refusal_checked_prefix_iff bindings index decls terminal offset error k :
  U32BodyRefusal bindings index decls terminal offset error ->
  (k <= List.length decls)%nat ->
  ((exists reached events,
    U32CheckedPrefix bindings index (firstn k decls) reached events) <->
    (k <= offset)%nat).
Proof.
  intros H Hbound. split.
  - intros (reached & events & Hp).
    eapply u32_checked_prefix_cannot_cross_refusal; eauto.
  - intro Hle.
    destruct (u32_body_refusal_factor _ _ _ _ _ _ H) as (reached & events & Hp & _).
    destruct (u32_checked_prefix_truncate _ _ _ _ _ Hp k) as (other & earlier & Hshort).
    rewrite firstn_firstn in Hshort.
    replace (Nat.min k offset) with k in Hshort by lia.
    exists other, earlier. exact Hshort.
Qed.

(* A rejected return does not erase the fact that every let checked;
   a duplicate still cannot masquerade as an admitted next binding. *)
Example u32_refusal_prefix_terminal_has_all_lets :
  traversalLower traversalEmpty 0 [] [u32BodyPrefix]
    (TraverseBinary TraverseAdd (TraverseName "a"%string) (TraverseNumber 1)) =
  TraverseFailure (TraverseOperationRange (1%nat, [])
    TraverseAdd (2^32 - 1)%Z 1%Z (2^32)%Z) /\
  exists reached events,
    U32CheckedPrefix [] 0 [u32BodyPrefix] reached events.
Proof.
  split; [reflexivity|].
  eexists _, (_ ++ [])%list.
  eapply u32_prefix_step; [reflexivity|reflexivity|constructor].
Qed.
