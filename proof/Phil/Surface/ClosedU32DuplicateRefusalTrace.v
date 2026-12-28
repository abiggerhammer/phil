From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32BodyRefusal ClosedU32PrefixReplay ClosedU32RefusalPrefix
  ClosedU32ReachedEvents ClosedU32BodyObservationCut ClosedU32BodyObservationIdentity
  ClosedU32RefusalInventory
  ClosedU32RefusalBoundaryTransport ClosedU32BodySkippedEdit.
Import ListNotations.
Open Scope list_scope.

(* A duplicate never evaluates its RHS. A fresh rename can expose an
   operation refusal in that RHS. The completed body observations then
   consist of the original checked prefix and precisely the newly reached
   RHS events. The failed operation occupies the next inventory rank. *)
Theorem u32_closed_duplicate_rename_refusal_trace decls terminal name :
  traversalLower traversalEmpty 0 [] decls terminal =
    TraverseFailure (TraverseDuplicate name) ->
  exists offset reached earlier duplicate rest occupied,
    skipn offset decls = duplicate :: rest /\
    traversalName duplicate = name /\
    traversalLookup reached name = Some occupied /\
    U32RefusalObservationEvents decls terminal (TraverseDuplicate name) earlier /\
    forall fresh path q op a b z local,
      traversalLookup reached fresh = None ->
      U32RefusalPath (traversalLookup reached) (traversalStatement offset)
        (traversalExpressionRhs duplicate) path (TraverseOperationRange q op a b z) ->
      u32ReachedEvents (traversalLookup reached) (traversalStatement offset)
        (traversalExpressionRhs duplicate) path = Some local ->
      let renamed := traversalDecl fresh (traversalTokenStart duplicate)
        (traversalExpressionRhs duplicate) in
      let updated := firstn offset decls ++ renamed :: rest in
      let error := TraverseOperationRange q op a b z in
      traversalLower traversalEmpty 0 [] updated terminal = TraverseFailure error /\
      U32RefusalObservationEvents updated terminal error (earlier ++ local) /\
      nth_error (u32BodyInventory updated terminal)
        (List.length (u32CompletedIdentities (earlier ++ local))) =
        Some (u32BodyRowIdentity (inl q)).
Proof.
  intro Hfailure.
  destruct (u32_body_duplicate_observation_cut _ _ _ Hfailure)
    as (offset & reached & earlier & duplicate & rest & occupied &
      Hprefix & Hsuffix & Hname & Hoccupied & _).
  assert (Hbound : (offset < List.length decls)%nat).
  { pose proof (length_skipn offset decls) as Hlength.
    rewrite Hsuffix in Hlength. simpl in Hlength. lia. }
  assert (Hbefore : U32RefusalObservationEvents decls terminal
    (TraverseDuplicate name) earlier).
  { eapply (u32_observe_duplicate_refusal _ _ name offset reached earlier
      duplicate rest occupied); try eassumption.
    apply u32_body_refusal_factor_iff. split; [lia|].
    exists reached, earlier. split; [exact Hprefix|].
    rewrite Hsuffix, <- Hname in *.
    now apply (u32_body_duplicate _ _ _ _ _ occupied). }
  assert (Hlength : List.length (firstn offset decls) = offset).
  { rewrite length_firstn. lia. }
  exists offset, reached, earlier, duplicate, rest, occupied.
  split; [exact Hsuffix|]. split; [exact Hname|].
  split; [exact Hoccupied|]. split; [exact Hbefore|].
  intros fresh path q op a b z local Hfresh Hpath Hlocal.
  set (renamed := traversalDecl fresh (traversalTokenStart duplicate)
    (traversalExpressionRhs duplicate)).
  assert (Hguard : traversalLookup reached (traversalName renamed) = None)
    by exact Hfresh.
  destruct (u32_expression_refusal_at_body_boundary (firstn offset decls)
    reached earlier (renamed :: rest) terminal path
    (TraverseOperationRange q op a b z) local Hprefix Hguard)
    as [Hnew Hobserved]; [now rewrite Hlength | now rewrite Hlength |].
  split; [exact Hnew|]. split; [exact Hobserved|].
  eapply u32_observed_operation_refusal_rank; eassumption.
Qed.

Print Assumptions u32_closed_duplicate_rename_refusal_trace.

Local Definition aliasDecl := traversalDecl "b"%string 2
  (TraverseGroup (TraverseName "a"%string)).
Local Definition guardedRhs := TraverseBinary TraverseSubtract
  (TraverseBinary TraverseAdd (TraverseName "b"%string) (TraverseNumber 1))
  (TraverseNumber 1).
Local Definition rootResult : TraversalResult :=
  {| traversalNumber := 2^32 - 1; traversalEvents := []; traversalAlias := None |}.
Local Definition rootBinding := traversalBindingOf 0 u32BodyPrefix rootResult.
Local Definition aliasResult : TraversalResult :=
  {| traversalNumber := 2^32 - 1;
     traversalEvents := [TraverseRead (1%nat, [ThroughGroup]) "a"%string rootBinding];
     traversalAlias := Some rootBinding |}.
Local Definition aliasBinding := traversalBindingOf 1 aliasDecl aliasResult.
Local Definition checkedEnv : TraversalList :=
  [("b"%string, aliasBinding); ("a"%string, rootBinding)].
Local Definition checkedEvents :=
  [TraverseBind "a"%string rootBinding None;
   TraverseRead (1%nat, [ThroughGroup]) "a"%string rootBinding;
   TraverseBind "b"%string aliasBinding (Some rootBinding)].

(* On the fresh path the extra read refers to the alias even though it
   and its root hold the same bits. The later subtraction cannot repair
   the failed addition, and the fresh declaration has no completed bind. *)
Example u32_duplicate_rename_exposes_exact_alias_read :
  let original := [u32BodyPrefix; aliasDecl; traversalDecl "b"%string 3 guardedRhs] in
  let revised := [u32BodyPrefix; aliasDecl; traversalDecl "c"%string 3 guardedRhs] in
  let terminal := TraverseNumber 0 in
  let q := (2%nat, [LeftOperand]) in
  let error := TraverseOperationRange q TraverseAdd (2^32 - 1) 1 (2^32) in
  let newlyRead := [TraverseRead (2%nat, [LeftOperand; LeftOperand]) "b"%string aliasBinding] in
  U32RefusalObservationEvents original terminal (TraverseDuplicate "b"%string) checkedEvents /\
  traversalLower traversalEmpty 0 [] revised terminal = TraverseFailure error /\
  U32RefusalObservationEvents revised terminal error (checkedEvents ++ newlyRead) /\
  nth_error (u32BodyInventory revised terminal) 4 = Some (u32BodyRowIdentity (inl q)).
Proof.
  cbn zeta.
  assert (Hprefix : U32CheckedPrefix [] 0 [u32BodyPrefix; aliasDecl]
    checkedEnv checkedEvents).
  { change (U32CheckedPrefix [] 0 [u32BodyPrefix; aliasDecl] checkedEnv
      (traversalLetEvents 0 u32BodyPrefix rootResult ++
       (traversalLetEvents 1 aliasDecl aliasResult ++ []))).
    apply u32_prefix_step; [reflexivity|reflexivity|].
    apply u32_prefix_step; [reflexivity|reflexivity|constructor]. }
  split.
  - eapply (u32_observe_duplicate_refusal _ _ _ 2 checkedEnv checkedEvents
      (traversalDecl "b"%string 3 guardedRhs) [] aliasBinding).
    + repeat (eapply u32_body_next; [reflexivity|reflexivity|]).
      eapply u32_body_duplicate with (prior := aliasBinding). reflexivity.
    + exact Hprefix.
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - split; [reflexivity|]. split; [|reflexivity].
    assert (Hpath : U32RefusalPath (traversalLookup checkedEnv)
      (traversalStatement 2) guardedRhs [LeftOperand]
      (TraverseOperationRange (2%nat, [LeftOperand]) TraverseAdd (2^32 - 1) 1 (2^32))).
    { apply u32_path_left, u32_path_here.
      change (U32RefusalHere (traversalLookup checkedEnv)
        (traversalChild (traversalStatement 2) LeftOperand)
        (TraverseBinary TraverseAdd (TraverseName "b"%string) (TraverseNumber 1))
        (TraverseOperationRange (traversalChild (traversalStatement 2) LeftOperand)
          TraverseAdd (2^32 - 1) 1 (traversalMath TraverseAdd (2^32 - 1) 1))).
      eapply (u32_here_operation _ _ _ _ _
        {| traversalNumber := 2^32 - 1;
           traversalEvents := [TraverseRead (2%nat, [LeftOperand; LeftOperand])
             "b"%string aliasBinding];
           traversalAlias := Some aliasBinding |}
        {| traversalNumber := 1; traversalEvents := []; traversalAlias := None |});
        reflexivity. }
    exact (proj2 (u32_expression_refusal_at_body_boundary
      [u32BodyPrefix; aliasDecl] checkedEnv checkedEvents
      [traversalDecl "c"%string 3 guardedRhs] (TraverseNumber 0)
      [LeftOperand] _ _ Hprefix eq_refl Hpath eq_refl)).
Qed.
