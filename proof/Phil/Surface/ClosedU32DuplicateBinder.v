From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32BodyRefusal ClosedU32PrefixReplay ClosedU32RefusalPrefix.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Local Lemma checked_prefix_preserves_binding bindings index prefix reached events name binding :
  U32CheckedPrefix bindings index prefix reached events ->
  traversalLookup bindings name = Some binding ->
  traversalLookup reached name = Some binding.
Proof.
  intro Hprefix. induction Hprefix as
    [bindings index|bindings index decl result rest final suffix Hfresh Heval Htail IH];
    intro Hbound; [exact Hbound|].
  apply IH. simpl. destruct (String.eqb name (traversalName decl)) eqn:Hname.
  - apply String.eqb_eq in Hname. congruence.
  - exact Hbound.
Qed.

Local Lemma expression_refusal_cannot_be_duplicate env p e path name :
  ~ U32RefusalPath env p e path (TraverseDuplicate name).
Proof.
  intro H. remember (TraverseDuplicate name) as error eqn:Herror in H.
  induction H; auto. destruct H; discriminate.
Qed.

(* The duplicate guard reports a name before checking its RHS. Recover
   the exact earlier bind event from the checked prefix, including the
   immediate alias, when the initial lookup did not contain that name. *)
Lemma u32_checked_prefix_fresh_name_bind_event bindings index prefix reached events name binding :
  U32CheckedPrefix bindings index prefix reached events ->
  traversalLookup bindings name = None ->
  traversalLookup reached name = Some binding ->
  exists k decl result,
    nth_error prefix k = Some decl /\
    traversalName decl = name /\
    binding = traversalBindingOf (index + k) decl result /\
    In (TraverseBind name binding (traversalAlias result)) events.
Proof.
  intro Hprefix. induction Hprefix as
    [bindings index|bindings index decl result rest final suffix Hfresh Heval Htail IH];
    intros Hinitial Hfinal.
  - congruence.
  - simpl in *. destruct (String.eqb name (traversalName decl)) eqn:Hname.
    + assert (Hbound : traversalLookup
          ((traversalName decl, traversalBindingOf index decl result) :: bindings)
          name = Some (traversalBindingOf index decl result)).
      { simpl. now rewrite Hname. }
      pose proof (checked_prefix_preserves_binding _ _ _ _ _ _ _ Htail Hbound) as Hsame.
      assert (traversalBindingOf index decl result = binding) as Hbinding by congruence.
      apply String.eqb_eq in Hname.
      exists 0%nat, decl, result. rewrite Nat.add_0_r.
      split; [reflexivity|]. split; [symmetry; exact Hname|].
      split; [symmetry; exact Hbinding|].
      apply in_or_app. left. unfold traversalLetEvents.
      apply in_or_app. right. left. now f_equal.
    + destruct (IH Hinitial Hfinal) as (k & d & r & Hnth & Hd & Hb & Hin).
      exists (S k), d, r. split; [exact Hnth|]. split; [exact Hd|].
      split.
      * replace (index + S k)%nat with (S index + k)%nat by lia. exact Hb.
      * apply in_or_app. now right.
Qed.

Local Lemma skipn_head_occurs_at_offset (decls : list TraversalLet) offset decl rest :
  skipn offset decls = decl :: rest ->
  nth_error decls offset = Some decl.
Proof.
  revert decls. induction offset as [|offset IH]; intros [|head tail] Hskip;
    simpl in *; try discriminate.
  - now inversion Hskip.
  - now apply IH.
Qed.

Local Lemma firstn_occurrence_in_original (decls : list TraversalLet) limit k decl :
  nth_error (firstn limit decls) k = Some decl ->
  nth_error decls k = Some decl.
Proof.
  revert decls k. induction limit as [|limit IH]; intros [|head tail] [|k] Hnth;
    simpl in *; try discriminate; auto.
Qed.

(* The rejecting declaration and the earlier occupying declaration
   are both positions in the original body. The earlier bind event
   identifies an alias declaration even when the alias and its root
   have equal bits. *)
Theorem u32_closed_duplicate_has_bind_witness decls terminal name :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseFailure (TraverseDuplicate name) ->
  exists offset reached events duplicate k origin result binding,
    U32CheckedPrefix [] 0 (firstn offset decls) reached events /\
    nth_error decls offset = Some duplicate /\ traversalName duplicate = name /\
    (k < offset)%nat /\ nth_error decls k = Some origin /\ traversalName origin = name /\
    traversalLookup reached name = Some binding /\
    binding = traversalBindingOf k origin result /\
    In (TraverseBind name binding (traversalAlias result)) events.
Proof.
  rewrite traversal_closed_plan_agrees. intro H.
  destruct (u32_body_refusal_complete _ _ _ _ _ H) as [offset Hfailure].
  destruct (u32_body_refusal_factor _ _ _ _ _ _ Hfailure)
    as (reached & events & Hprefix & Hstop).
  assert (exists duplicate rest binding,
    skipn offset decls = duplicate :: rest /\
    traversalName duplicate = name /\ traversalLookup reached name = Some binding)
    as (duplicate & rest & binding & Hskip & Hname & Hbinding).
  { inversion Hstop; subst.
    - exfalso. eapply expression_refusal_cannot_be_duplicate; eassumption.
    - exists decl, rest, prior. auto.
    - exfalso. eapply expression_refusal_cannot_be_duplicate; eassumption. }
  destruct (u32_checked_prefix_fresh_name_bind_event _ _ _ _ _ _ _
    Hprefix eq_refl Hbinding) as (k & origin & result & Hnth & Horigin & Hb & Hin).
  assert (HkPrefix : (k < List.length (firstn offset decls))%nat).
  { apply nth_error_Some. rewrite Hnth. discriminate. }
  assert (Hduplicate : nth_error decls offset = Some duplicate).
  { eapply skipn_head_occurs_at_offset; eassumption. }
  assert (HoriginDecl : nth_error decls k = Some origin).
  { eapply firstn_occurrence_in_original; eassumption. }
  exists offset, reached, events, duplicate, k, origin, result, binding.
  rewrite length_firstn in HkPrefix. repeat split; auto; lia.
Qed.

Local Definition originDecl := traversalDecl "x" 11 (TraverseNumber 5).
Local Definition aliasDecl := traversalDecl "y" 23 (TraverseName "x").
Local Definition duplicateDecl := traversalDecl "y" 37 (TraverseName "unbound").
Local Definition duplicateBody := [originDecl; aliasDecl; duplicateDecl].

Example u32_duplicate_alias_guard_control :
  traversalLower traversalEmpty 0 [] duplicateBody (TraverseNumber 0) =
    TraverseFailure (TraverseDuplicate "y") /\
  exists reached events alias prior,
    U32CheckedPrefix [] 0 [originDecl; aliasDecl] reached events /\
    traversalLookup reached "y" = Some alias /\
    In (TraverseBind "y" alias (Some prior)) events /\
    traversalBinder alias = (1%nat, 23%nat) /\
    traversalBinder prior = (0%nat, 11%nat).
Proof.
  split; [reflexivity|].
  eexists _, _, _, _. split.
  - econstructor; [reflexivity|reflexivity|].
    econstructor; [reflexivity|reflexivity|constructor].
  - repeat split; try reflexivity.
    + simpl. right. right. now left.
    + reflexivity.
Qed.
