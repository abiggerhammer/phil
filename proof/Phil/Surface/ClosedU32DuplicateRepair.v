From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32PrefixReplay ClosedU32RefusalPath.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

(* The producer and verifier of the closed U32 fragment check the
   declaration name before evaluating its RHS. A binder-only rename to
   a fresh name removes that guard at one statement. The RHS still sees
   the same lexical environment, including the binding that occupied
   the old name. *)

Theorem u32_checked_prefix_outcome bindings index prefix reached events :
  U32CheckedPrefix bindings index prefix reached events ->
  forall rest terminal,
    traversalReconstruct bindings index (prefix ++ rest) terminal =
    traversalPrepend events
      (traversalReconstruct reached (index + List.length prefix) rest terminal).
Proof.
  intro Hprefix.
  induction Hprefix as
    [bindings index|bindings index decl result rest reached suffix Hfree Hrhs Htail IH];
    intros remaining terminal.
  - rewrite Nat.add_0_r. simpl.
    destruct (traversalReconstruct bindings index remaining terminal); reflexivity.
  - simpl. rewrite Hfree, Hrhs. simpl. rewrite IH.
    rewrite Nat.add_succ_r.
    destruct (traversalReconstruct reached (S (index + List.length rest)) remaining terminal) eqn:Hrest;
      simpl; rewrite Hrest; simpl; [now rewrite app_assoc|reflexivity].
Qed.

Local Definition renamedLet (decl : TraversalLet) (fresh : string) :=
  traversalDecl fresh (traversalTokenStart decl) (traversalExpressionRhs decl).

Theorem u32_closed_duplicate_rename_reaches_same_rhs prefix reached events
    decl occupied fresh rest terminal :
  U32CheckedPrefix [] 0 prefix reached events ->
  traversalLookup reached (traversalName decl) = Some occupied ->
  traversalLookup reached fresh = None ->
  traversalLower traversalEmpty 0 [] (prefix ++ decl :: rest) terminal =
    TraverseFailure (TraverseDuplicate (traversalName decl)) /\
  traversalLower traversalEmpty 0 [] (prefix ++ renamedLet decl fresh :: rest) terminal =
    traversalThen
      (traversalExpression (traversalLookup reached) (traversalStatement (List.length prefix))
        (traversalExpressionRhs decl))
      (fun result =>
        traversalPrepend (events ++ traversalLetEvents (List.length prefix) (renamedLet decl fresh) result)
          (traversalReconstruct
            ((fresh, traversalBindingOf (List.length prefix) (renamedLet decl fresh) result) :: reached)
            (S (List.length prefix)) rest terminal)).
Proof.
  intros Hp Hduplicate Hfresh.
  rewrite !traversal_closed_plan_agrees.
  rewrite !(u32_checked_prefix_outcome _ _ _ _ _ Hp).
  simpl. rewrite Hduplicate, Hfresh. split; [reflexivity|].
  destruct (traversalExpression (traversalLookup reached)
    (traversalStatement (List.length prefix)) (traversalExpressionRhs decl))
    as [result|error]; simpl; [|reflexivity].
  destruct (traversalReconstruct
    ((fresh, traversalBindingOf (List.length prefix) (renamedLet decl fresh) result) :: reached)
    (S (List.length prefix)) rest terminal); simpl; [now rewrite app_assoc|reflexivity].
Qed.

(* A repair of the name can expose a range refusal in the same RHS.
   Every later declaration and the return may be chosen arbitrarily. *)
Corollary u32_closed_duplicate_rename_exposes_rhs_refusal prefix reached events
    decl occupied fresh rest terminal path error :
  U32CheckedPrefix [] 0 prefix reached events ->
  traversalLookup reached (traversalName decl) = Some occupied ->
  traversalLookup reached fresh = None ->
  U32RefusalPath (traversalLookup reached) (traversalStatement (List.length prefix))
    (traversalExpressionRhs decl) path error ->
  traversalLower traversalEmpty 0 [] (prefix ++ renamedLet decl fresh :: rest) terminal =
    TraverseFailure error.
Proof.
  intros Hp Hduplicate Hfresh Hpath.
  destruct (u32_closed_duplicate_rename_reaches_same_rhs
    _ _ _ _ _ _ rest terminal Hp Hduplicate Hfresh) as [_ Hrenamed].
  rewrite Hrenamed, (u32_refusal_path_sound _ _ _ _ _ Hpath). reflexivity.
Qed.

(* On a checked RHS, the fresh binding occupies the same statement and
   token site. The previous binding stays reachable under the old name. *)
Corollary u32_duplicate_rename_keeps_prior_binding reached decl occupied fresh index result :
  traversalLookup reached (traversalName decl) = Some occupied ->
  traversalLookup reached fresh = None ->
  let bound := traversalBindingOf index (renamedLet decl fresh) result in
  traversalLookup ((fresh, bound) :: reached) (traversalName decl) = Some occupied /\
  traversalLookup ((fresh, bound) :: reached) fresh = Some bound /\
  traversalBinder bound = (index, traversalTokenStart decl) /\
  traversalLetEvents index (renamedLet decl fresh) result =
    traversalEvents result ++ [TraverseBind fresh bound (traversalAlias result)].
Proof.
  intros Hoccupied Hfresh. simpl.
  destruct (String.eqb (traversalName decl) fresh) eqn:Hname.
  - apply String.eqb_eq in Hname. congruence.
  - rewrite String.eqb_refl. auto.
Qed.

Local Definition high := traversalDecl "x" 11 (TraverseNumber (2^32 - 1)).
Local Definition alias := traversalDecl "y" 23 (TraverseGroup (TraverseName "x")).
Local Definition guardedRhs :=
  TraverseBinary TraverseSubtract
    (TraverseBinary TraverseAdd (TraverseName "y") (TraverseNumber 1)) (TraverseNumber 1).
Local Definition guarded := traversalDecl "y" 37 guardedRhs.

Example u32_duplicate_rename_overflow_before_compensating_subtraction :
  traversalLower traversalEmpty 0 [] [high; alias; guarded] (TraverseNumber 0) =
    TraverseFailure (TraverseDuplicate "y") /\
  traversalLower traversalEmpty 0 [] [high; alias; renamedLet guarded "z"] (TraverseNumber 0) =
    TraverseFailure
      (TraverseOperationRange (traversalChild (traversalStatement 2) LeftOperand)
        TraverseAdd (2^32 - 1) 1 (2^32)).
Proof. split; reflexivity. Qed.

Example u32_duplicate_rename_alias_retains_immediate_origin :
  traversalLower traversalEmpty 0 []
    [high; alias; renamedLet (traversalDecl "y" 37 (TraverseName "y")) "z"]
    (TraverseName "z") =
  let root := traversalBindingOf 0 high
    {| traversalNumber := (2^32 - 1)%Z; traversalEvents := []; traversalAlias := None |} in
  let prior := traversalBindingOf 1 alias
    {| traversalNumber := (2^32 - 1)%Z; traversalEvents := []; traversalAlias := Some root |} in
  let renamed := traversalBindingOf 2 (traversalDecl "z" 37 (TraverseName "y"))
    {| traversalNumber := (2^32 - 1)%Z; traversalEvents := []; traversalAlias := Some prior |} in
  TraverseSuccess
    [TraverseBind "x" root None;
     TraverseRead (traversalChild (traversalStatement 1) ThroughGroup) "x" root;
     TraverseBind "y" prior (Some root);
     TraverseRead (traversalStatement 2) "y" prior;
     TraverseBind "z" renamed (Some prior);
     TraverseRead (traversalStatement 3) "z" renamed;
     TraverseReturn (NamedRoot "x") (2^32 - 1)].
Proof. reflexivity. Qed.
