From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32RefusalPath.
Import ListNotations.
Open Scope list_scope.

(* A structural path can lead to an unchecked expression. To reach a
   right operand, the traversal must first check the left operand in
   the same environment and at its actual site. The focused expression
   itself is free to succeed or fail. *)
Fixpoint U32Reaches (env : TraversalMap) (p : TraversalSite)
    (e : TraversalExpr) (path : list TraversalDirection) {struct path} : Prop :=
  match path with
  | [] => True
  | d :: rest =>
      match d, e with
      | ThroughGroup, TraverseGroup inner =>
          U32Reaches env (traversalChild p ThroughGroup) inner rest
      | LeftOperand, TraverseBinary _ l _ =>
          U32Reaches env (traversalChild p LeftOperand) l rest
      | RightOperand, TraverseBinary _ l r =>
          (exists left, traversalExpression env (traversalChild p LeftOperand) l =
            TraverseSuccess left) /\
          U32Reaches env (traversalChild p RightOperand) r rest
      | _, _ => False
      end
  end.

Theorem u32_reaches_split env p e prefix suffix middle :
  u32AtPath e prefix = Some middle ->
  (U32Reaches env p e (prefix ++ suffix) <->
    U32Reaches env p e prefix /\
    U32Reaches env (u32PathSite p prefix) middle suffix).
Proof.
  revert p e middle.
  induction prefix as [|d prefix IH]; intros p e middle H.
  - cbn [u32AtPath] in H. injection H as <-.
    simpl. rewrite u32_path_site_nil. tauto.
  - destruct d, e; simpl in H |- *; try discriminate;
      rewrite <- u32_path_site_cons;
      rewrite (IH _ _ _ H); tauto.
Qed.

Lemma u32_refusal_path_reaches env p e path error :
  U32RefusalPath env p e path error -> U32Reaches env p e path.
Proof.
  intro H. induction H; simpl; eauto.
Qed.

(* This converse composes a reached prefix with any refusal in its
   focused expression, preserving the original diagnostic occurrence.
   In particular the surrounding operations never repair that failure. *)
Theorem u32_reached_refusal_lift env p e prefix middle suffix error :
  u32AtPath e prefix = Some middle ->
  U32Reaches env p e prefix ->
  U32RefusalPath env (u32PathSite p prefix) middle suffix error ->
  U32RefusalPath env p e (prefix ++ suffix) error.
Proof.
  revert p e middle.
  induction prefix as [|d prefix IH]; intros p e middle Hsub Hreach Hfail.
  - cbn [u32AtPath] in Hsub. injection Hsub as <-.
    now rewrite u32_path_site_nil in Hfail.
  - destruct d, e; simpl in Hsub, Hreach |- *; try discriminate;
      rewrite <- u32_path_site_cons in Hfail.
    + constructor. eapply IH; eauto.
    + constructor. eapply IH; eauto.
    + destruct Hreach as [[left Hl] Hr].
      eapply u32_path_right; [exact Hl|]. eapply IH; eauto.
Qed.

Theorem u32_refusal_at_reached_focus_iff env p e path error :
  U32RefusalPath env p e path error <->
  exists focused,
    u32AtPath e path = Some focused /\
    U32Reaches env p e path /\
    U32RefusalHere env (u32PathSite p path) focused error.
Proof.
  split.
  - intro H.
    destruct (u32_refusal_path_exact_subtree _ _ _ _ _ H) as (focused & Hsub & Hhere & _).
    exists focused. repeat split; eauto using u32_refusal_path_reaches.
  - intros (focused & Hsub & Hreach & Hhere).
    rewrite <- (app_nil_r path).
    eapply u32_reached_refusal_lift; eauto using u32_path_here.
Qed.

Corollary u32_reached_failure_preserves_diagnostic env p e path focused error :
  u32AtPath e path = Some focused ->
  U32Reaches env p e path ->
  traversalExpression env (u32PathSite p path) focused = TraverseFailure error ->
  traversalExpression env p e = TraverseFailure error.
Proof.
  intros Hsub Hreach Hfail.
  destruct (u32_refusal_path_complete _ _ _ _ Hfail) as [suffix Hsuffix].
  eapply u32_refusal_path_sound with (path := path ++ suffix).
  eapply u32_reached_refusal_lift; eauto.
Qed.

(* Reaching through a right operand and then a group does require the
   left check.  The same focus and local overflow exist in both trees. *)
Local Definition overflow :=
  TraverseBinary TraverseAdd (TraverseNumber (2^32 - 1)%Z) (TraverseNumber 1%Z).
Local Definition repaired left :=
  TraverseBinary TraverseMultiply left (TraverseGroup overflow).
Local Definition rightFocus := [RightOperand; ThroughGroup].
Local Definition start := traversalStatement 0.
Local Definition atFocus := u32PathSite start rightFocus.
Local Definition overflowError :=
  TraverseOperationRange atFocus TraverseAdd (2^32 - 1)%Z 1%Z (2^32)%Z.

Example u32_reached_right_overflow_survives_repair :
  traversalExpression traversalEmpty start (repaired (TraverseNumber 0%Z)) =
    TraverseFailure overflowError.
Proof.
  eapply u32_reached_failure_preserves_diagnostic with (path := rightFocus).
  - reflexivity.
  - simpl. split; [eexists; reflexivity|exact I].
  - reflexivity.
Qed.

Example u32_same_structural_focus_is_skipped_after_left_refusal :
  u32AtPath (repaired (TraverseName "missing"%string)) rightFocus = Some overflow /\
  ~ U32Reaches traversalEmpty start (repaired (TraverseName "missing"%string)) rightFocus /\
  traversalExpression traversalEmpty start (repaired (TraverseName "missing"%string)) =
    TraverseFailure (TraverseUnbound (traversalChild start LeftOperand) "missing"%string).
Proof.
  split; [reflexivity|]. split; [|reflexivity].
  intros [[left H] _]. discriminate.
Qed.
