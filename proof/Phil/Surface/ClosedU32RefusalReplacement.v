From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32RefusalFocus.
Import ListNotations.
Open Scope list_scope.

(* Replace the subtree at the same structural occurrence. The siblings
   remain in place, including the checked left siblings of right steps. *)
Fixpoint u32ReplaceAtPath (e : TraversalExpr) (path : list TraversalDirection)
    (replacement : TraversalExpr) {struct path} : option TraversalExpr :=
  match path, e with
  | [], _ => Some replacement
  | ThroughGroup :: rest, TraverseGroup inner =>
      option_map TraverseGroup (u32ReplaceAtPath inner rest replacement)
  | LeftOperand :: rest, TraverseBinary op l r =>
      option_map (fun next => TraverseBinary op next r)
        (u32ReplaceAtPath l rest replacement)
  | RightOperand :: rest, TraverseBinary op l r =>
      option_map (TraverseBinary op l) (u32ReplaceAtPath r rest replacement)
  | _, _ => None
  end.

Lemma u32_replacement_at_path env p e path replacement updated :
  u32ReplaceAtPath e path replacement = Some updated ->
  u32AtPath updated path = Some replacement /\
  u32EnteredEvents env p updated path = u32EnteredEvents env p e path.
Proof.
  revert p e updated.
  induction path as [|d path IH]; intros p e updated Hreplace.
  - simpl in Hreplace. injection Hreplace as <-. now simpl.
  - destruct d, e; simpl in Hreplace; try discriminate.
    + destruct (u32ReplaceAtPath e path replacement) as [inner|] eqn:Hinner;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-. simpl. eapply IH; exact Hinner.
    + destruct (u32ReplaceAtPath e1 path replacement) as [inner|] eqn:Hinner;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-. simpl. eapply IH; exact Hinner.
    + destruct (u32ReplaceAtPath e2 path replacement) as [inner|] eqn:Hinner;
        simpl in Hreplace; [|discriminate].
      injection Hreplace as <-. simpl.
      destruct (IH (traversalChild p RightOperand) _ _ Hinner) as [Hat Hbefore].
      now rewrite Hbefore.
Qed.

(* A replacement below the reached frontier cannot change any event
   observed before that occurrence. The first refusal in the inserted
   subtree keeps its absolute site and adds exactly its own events. *)
Theorem u32_replacement_refusal_trace env p e path replacement updated
    before suffix error inside :
  u32ReplaceAtPath e path replacement = Some updated ->
  u32EnteredEvents env p e path = Some before ->
  U32RefusalPath env (u32PathSite p path) replacement suffix error ->
  u32ReachedEvents env (u32PathSite p path) replacement suffix = Some inside ->
  U32RefusalPath env p updated (path ++ suffix) error /\
  u32ReachedEvents env p updated (path ++ suffix) = Some (before ++ inside).
Proof.
  intros Hreplace Hbefore Hlocal Hinside.
  destruct (u32_replacement_at_path env p e path replacement updated Hreplace)
    as [Hat Hsame].
  apply (proj2 (u32_refusal_focus_exact env p updated path suffix replacement
    error (before ++ inside) Hat)).
  exists before, inside. now rewrite Hsame.
Qed.

Open Scope Z_scope.
Open Scope string_scope.

Local Definition enclosing :=
  TraverseBinary TraverseMultiply (TraverseName "a") (TraverseGroup (TraverseNumber 1)).
Local Definition replacementPath := [RightOperand; ThroughGroup].
Local Definition overflow :=
  TraverseBinary TraverseAdd (TraverseName "b") (TraverseNumber 1).
Local Definition overflowSite := u32PathSite u32ReachedFixtureSite replacementPath.
Local Definition enclosingWithOverflow :=
  TraverseBinary TraverseMultiply (TraverseName "a") (TraverseGroup overflow).

Example u32_replace_reached_operand_refuses_before_multiply :
  U32RefusalPath u32ReachedFixtureEnv u32ReachedFixtureSite enclosingWithOverflow
    (replacementPath ++ [])
    (TraverseOperationRange overflowSite TraverseAdd (2^32 - 1) 1 (2^32)) /\
  u32ReachedEvents u32ReachedFixtureEnv u32ReachedFixtureSite enclosingWithOverflow
    (replacementPath ++ []) =
  Some [TraverseRead (traversalChild u32ReachedFixtureSite LeftOperand)
          "a" u32ReachedFixtureA;
        TraverseRead (traversalChild overflowSite LeftOperand) "b" u32ReachedFixtureB].
Proof.
  eapply u32_replacement_refusal_trace with (e := enclosing) (replacement := overflow)
    (before := [TraverseRead (traversalChild u32ReachedFixtureSite LeftOperand)
                 "a" u32ReachedFixtureA]); try reflexivity.
  apply u32_path_here.
  refine (u32_here_operation _ _ _ _ _
    {| traversalNumber := traversalValue u32ReachedFixtureB;
       traversalAlias := Some u32ReachedFixtureB;
       traversalEvents := [TraverseRead _ "b" u32ReachedFixtureB] |}
    {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |}
    _ _ _); reflexivity.
Qed.
