From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32SiteTransport ClosedU32RefusalPath ClosedU32ReachedEvents.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Local Abbreviation child := traversalChild.
Local Abbreviation add := (TraverseBinary TraverseAdd).
Local Abbreviation sub := (TraverseBinary TraverseSubtract).
Local Abbreviation atSite site := (u32TransportResult (u32PlaceAt site)).

(* On the two refusing groupings of a+b-c, the first failure in
   (a+b)-c prevents the read of c. The first failure in a+(b-c)
   occurs only after the outer left operand and both inner operands
   have completed. Both paths retain the exact binding observations. *)
Theorem u32_mixed_refusal_prefixes env p ea eb ec ra rb rc :
  traversalExpression env (traversalStatement 0) ea = TraverseSuccess ra ->
  traversalExpression env (traversalStatement 0) eb = TraverseSuccess rb ->
  traversalExpression env (traversalStatement 0) ec = TraverseSuccess rc ->
  let a := traversalNumber ra in let b := traversalNumber rb in let c := traversalNumber rc in
  traversalInRange (a + b) = false ->
  traversalInRange (b - c) = false ->
  let lp := child p LeftOperand in
  let rp := child p RightOperand in
  U32RefusalPath env p (sub (add ea eb) ec) [LeftOperand]
    (TraverseOperationRange lp TraverseAdd a b (a + b)) /\
  u32ReachedEvents env p (sub (add ea eb) ec) [LeftOperand] =
    Some (traversalEvents (atSite (child lp LeftOperand) ra) ++
          traversalEvents (atSite (child lp RightOperand) rb)) /\
  U32RefusalPath env p (add ea (sub eb ec)) [RightOperand]
    (TraverseOperationRange rp TraverseSubtract b c (b - c)) /\
  u32ReachedEvents env p (add ea (sub eb ec)) [RightOperand] =
    Some (traversalEvents (atSite lp ra) ++
          traversalEvents (atSite (child rp LeftOperand) rb) ++
          traversalEvents (atSite (child rp RightOperand) rc)).
Proof.
  cbn zeta. intros Ha Hb Hc Hsum Hdiff.
  assert (at_operand : forall e result,
    traversalExpression env (traversalStatement 0) e = TraverseSuccess result ->
    forall site, traversalExpression env site e = TraverseSuccess (atSite site result)).
  { intros e result He site. now rewrite (u32_expression_place_at env e site 0), He. }
  pose proof (at_operand _ _ Ha) as HA.
  pose proof (at_operand _ _ Hb) as HB.
  pose proof (at_operand _ _ Hc) as HC.
  split.
  - apply u32_path_left, u32_path_here.
    exact (u32_here_operation env (child p LeftOperand) TraverseAdd ea eb
      _ _ (HA _) (HB _) Hsum).
  - split.
    + cbn [u32ReachedEvents]. now rewrite HA, HB.
    + split.
      * eapply u32_path_right; [apply HA|apply u32_path_here].
        exact (u32_here_operation env (child p RightOperand) TraverseSubtract eb ec
          _ _ (HB _) (HC _) Hdiff).
      * cbn [u32ReachedEvents]. now rewrite HA, HB, HC.
Qed.

Local Definition fixtureBinding ordinal name value : TraversalBinding :=
  {| traversalBinder := (ordinal, 7)%nat;
     traversalRhs := traversalStatement ordinal;
     traversalRoot := NamedRoot name; traversalValue := value |}.

(* The mathematical result is 4294967294 in both groupings. The left
   refusal skips c, even though its binding would restore the range. *)
Example u32_mixed_refusals_reach_different_reads :
  let p := traversalStatement 3 in
  let a := fixtureBinding 0 "a"%string 4294967295 in
  let b := fixtureBinding 1 "b"%string 1 in
  let c := fixtureBinding 2 "c"%string 2 in
  let env := traversalLookup [("a"%string, a); ("b"%string, b); ("c"%string, c)] in
  let ea := TraverseName "a"%string in
  let eb := TraverseName "b"%string in
  let ec := TraverseName "c"%string in
  let lp := child p LeftOperand in
  let rp := child p RightOperand in
  u32ReachedEvents env p (sub (add ea eb) ec) [LeftOperand] =
    Some [TraverseRead (child lp LeftOperand) "a"%string a;
          TraverseRead (child lp RightOperand) "b"%string b] /\
  u32ReachedEvents env p (add ea (sub eb ec)) [RightOperand] =
    Some [TraverseRead lp "a"%string a;
          TraverseRead (child rp LeftOperand) "b"%string b;
          TraverseRead (child rp RightOperand) "c"%string c].
Proof. split; reflexivity. Qed.

Print Assumptions u32_mixed_refusal_prefixes.
Print Assumptions u32_mixed_refusals_reach_different_reads.
