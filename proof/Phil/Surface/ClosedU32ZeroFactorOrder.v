From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32ReachedEvents ClosedU32SiteTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Local Abbreviation multiply := (TraverseBinary TraverseMultiply).
Local Abbreviation child := traversalChild.

(* Moving a checked factor across a failing expression changes which
   operand events precede the failure. Transport changes occurrence sites
   while leaving the contents of binding records intact. *)
Theorem u32_multiplication_factor_refusal_order env p bad good path error events factor :
  U32RefusalPath env (traversalStatement 0) bad path error ->
  u32ReachedEvents env (traversalStatement 0) bad path = Some events ->
  traversalExpression env (traversalStatement 0) good = TraverseSuccess factor ->
  let left := child p LeftOperand in
  let right := child p RightOperand in
  let moveLeft := u32PlaceAt left in
  let moveRight := u32PlaceAt right in
  U32RefusalPath env p (multiply bad good) (LeftOperand :: path)
    (u32TransportRefusal moveLeft error) /\
  u32ReachedEvents env p (multiply bad good) (LeftOperand :: path) =
    Some (map (u32TransportEvent moveLeft) events) /\
  U32RefusalPath env p (multiply good bad) (RightOperand :: path)
    (u32TransportRefusal moveRight error) /\
  u32ReachedEvents env p (multiply good bad) (RightOperand :: path) =
    Some (map (u32TransportEvent moveLeft) (traversalEvents factor) ++
          map (u32TransportEvent moveRight) events).
Proof.
  cbn zeta. intros Hbad Hevents Hfactor.
  destruct (u32_first_refusal_place_at env bad (child p LeftOperand) 0 path error Hbad)
    as [Hleft HleftEvents].
  destruct (u32_first_refusal_place_at env bad (child p RightOperand) 0 path error Hbad)
    as [Hright HrightEvents].
  rewrite Hevents in HleftEvents, HrightEvents.
  cbn [option_map] in HleftEvents, HrightEvents.
  assert (HfactorLeft : traversalExpression env (child p LeftOperand) good =
    TraverseSuccess (u32TransportResult (u32PlaceAt (child p LeftOperand)) factor)).
  { rewrite (u32_expression_place_at env good (child p LeftOperand) 0), Hfactor.
    reflexivity. }
  split; [now apply u32_path_left|].
  split; [exact HleftEvents|].
  split; [eapply u32_path_right; eassumption|].
  cbn [u32ReachedEvents]. rewrite HfactorLeft, HrightEvents. reflexivity.
Qed.

Local Definition fixtureBinding ordinal name value : TraversalBinding :=
  {| traversalBinder := (ordinal, 7)%nat;
     traversalRhs := traversalStatement ordinal;
     traversalRoot := NamedRoot name;
     traversalValue := value |}.

(* A grouped overflowing addition paired with a named zero. Only the
   left-positioned zero contributes a read before the failure. *)
Example u32_zero_factor_order_preserves_exact_binders :
  let p := traversalStatement 2 in
  let limit := fixtureBinding 0 "limit"%string 4294967295 in
  let zero := fixtureBinding 1 "zero"%string 0 in
  let env := traversalLookup [("limit"%string, limit); ("zero"%string, zero)] in
  let bad := TraverseGroup
    (TraverseBinary TraverseAdd (TraverseName "limit"%string) (TraverseNumber 1)) in
  let factor := TraverseName "zero"%string in
  let left := child p LeftOperand in
  let right := child p RightOperand in
  let leftAdd := child left ThroughGroup in
  let rightAdd := child right ThroughGroup in
  traversalExpression env p (multiply bad factor) =
    TraverseFailure (TraverseOperationRange leftAdd TraverseAdd 4294967295 1 4294967296) /\
  u32ReachedEvents env p (multiply bad factor) [LeftOperand; ThroughGroup] =
    Some [TraverseRead (child leftAdd LeftOperand) "limit"%string limit] /\
  traversalExpression env p (multiply factor bad) =
    TraverseFailure (TraverseOperationRange rightAdd TraverseAdd 4294967295 1 4294967296) /\
  u32ReachedEvents env p (multiply factor bad) [RightOperand; ThroughGroup] =
    Some [TraverseRead left "zero"%string zero;
          TraverseRead (child rightAdd LeftOperand) "limit"%string limit].
Proof. repeat split; reflexivity. Qed.

Print Assumptions u32_multiplication_factor_refusal_order.
Print Assumptions u32_zero_factor_order_preserves_exact_binders.
