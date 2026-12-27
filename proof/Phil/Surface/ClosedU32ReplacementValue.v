From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32RefusalReplacement
  ClosedU32ReachedEvents.
Import ListNotations.

(* Project the arithmetic result while preserving all fields of a refusal.
   Successful reads still carry their full binding records in the traversal. *)
Definition u32ArithmeticOutcome (out : TraversalOutcome TraversalResult)
    : TraversalOutcome Z :=
  match out with
  | TraverseSuccess result => TraverseSuccess (traversalNumber result)
  | TraverseFailure error => TraverseFailure error
  end.

Local Lemma binary_arithmetic_congruence env p op l r l' r' :
  u32ArithmeticOutcome (traversalExpression env (traversalChild p LeftOperand) l) =
  u32ArithmeticOutcome (traversalExpression env (traversalChild p LeftOperand) l') ->
  u32ArithmeticOutcome (traversalExpression env (traversalChild p RightOperand) r) =
  u32ArithmeticOutcome (traversalExpression env (traversalChild p RightOperand) r') ->
  u32ArithmeticOutcome (traversalExpression env p (TraverseBinary op l r)) =
  u32ArithmeticOutcome (traversalExpression env p (TraverseBinary op l' r')).
Proof.
  cbn [traversalExpression].
  destruct (traversalExpression env (traversalChild p LeftOperand) l) as [lv|le],
    (traversalExpression env (traversalChild p LeftOperand) l') as [lv'|le'];
    cbn [u32ArithmeticOutcome traversalThen]; try congruence.
  intros Hleft Hright. injection Hleft as Hleft.
  destruct (traversalExpression env (traversalChild p RightOperand) r) as [rv|re],
    (traversalExpression env (traversalChild p RightOperand) r') as [rv'|re'];
    cbn [u32ArithmeticOutcome traversalThen] in *; try congruence.
  injection Hright as Hright. rewrite Hleft, Hright.
  destruct (traversalInRange (traversalMath op (traversalNumber lv') (traversalNumber rv')));
    reflexivity.
Qed.

(* The enclosing traversal keeps the exact first refusal, including ordered
   operation inputs and site, when the replacement has the same arithmetic
   outcome at the hole. This applies even when a left sibling prevents entry. *)
Theorem u32_replacement_preserves_arithmetic_outcome env p e path focus replacement updated :
  u32AtPath e path = Some focus ->
  u32ReplaceAtPath e path replacement = Some updated ->
  u32ArithmeticOutcome (traversalExpression env (u32PathSite p path) focus) =
  u32ArithmeticOutcome (traversalExpression env (u32PathSite p path) replacement) ->
  u32ArithmeticOutcome (traversalExpression env p e) =
  u32ArithmeticOutcome (traversalExpression env p updated).
Proof.
  revert p e updated.
  induction path as [|d path IH]; intros p e updated Hat Hreplace Harithmetic.
  - cbn in Hat, Hreplace. injection Hat as <-. injection Hreplace as <-.
    now rewrite u32_path_site_nil in Harithmetic.
  - destruct d, e; cbn in Hat, Hreplace; try discriminate;
      rewrite <- u32_path_site_cons in Harithmetic.
    + destruct (u32ReplaceAtPath e path replacement) as [child|] eqn:Hchild;
        [|discriminate].
      injection Hreplace as <-. cbn [traversalExpression]. eapply IH; eauto.
    + destruct (u32ReplaceAtPath e1 path replacement) as [child|] eqn:Hchild;
        [|discriminate].
      injection Hreplace as <-. apply binary_arithmetic_congruence; [|reflexivity].
      eapply IH; eauto.
    + destruct (u32ReplaceAtPath e2 path replacement) as [child|] eqn:Hchild;
        [|discriminate].
      injection Hreplace as <-. apply binary_arithmetic_congruence; [reflexivity|].
      eapply IH; eauto.
Qed.

Corollary u32_replacement_preserves_arithmetic_refusal_path env p e path focus
    replacement updated failurePath error :
  u32AtPath e path = Some focus ->
  u32ReplaceAtPath e path replacement = Some updated ->
  u32ArithmeticOutcome (traversalExpression env (u32PathSite p path) focus) =
  u32ArithmeticOutcome (traversalExpression env (u32PathSite p path) replacement) ->
  U32RefusalPath env p e failurePath error ->
  U32RefusalPath env p updated failurePath error.
Proof.
  intros Hat Hreplace Harithmetic Hpath.
  pose proof (u32_replacement_preserves_arithmetic_outcome _ _ _ _ _ _ _
    Hat Hreplace Harithmetic) as Hsame.
  rewrite (u32_refusal_path_sound _ _ _ _ _ Hpath) in Hsame.
  destruct (traversalExpression env p updated) as [result|refusal] eqn:Hupdated;
    cbn [u32ArithmeticOutcome] in Hsame; [discriminate|].
  injection Hsame as <-.
  destruct (u32_refusal_path_complete _ _ _ _ Hupdated) as [other Hother].
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hpath) as (? & _ & _ & Hsite).
  destruct (u32_refusal_path_exact_subtree _ _ _ _ _ Hother) as (? & _ & _ & HotherSite).
  rewrite Hsite in HotherSite. injection HotherSite as HsameSite.
  apply app_inv_head in HsameSite. now subst other.
Qed.

Open Scope Z_scope.
Open Scope string_scope.

Local Definition maxValue := 2^32 - 1.
Local Definition origin (index : nat) name : TraversalBinding :=
  {| traversalBinder := (index, 0%nat); traversalRhs := traversalStatement index;
     traversalRoot := NamedRoot name; traversalValue := maxValue |}.
Local Definition env := traversalInsert (traversalInsert traversalEmpty "x" (origin 0 "x"))
  "y" (origin 1 "y").
Local Definition site := traversalStatement 2.
Local Definition addSite := traversalChild site LeftOperand.
Local Definition readSite := traversalChild addSite LeftOperand.
Local Definition restoring name :=
  TraverseBinary TraverseSubtract (TraverseBinary TraverseAdd (TraverseName name)
    (TraverseNumber 1)) (TraverseNumber 1).
Local Definition overflow := TraverseOperationRange addSite TraverseAdd maxValue 1 (2^32).

(* The outer subtraction would restore the unsigned range. Both sources
   refuse at the same addition, with different completed read provenance. *)
Example u32_equal_operand_replacement_keeps_refusal_and_distinguishes_reads :
  U32RefusalPath env site (restoring "x") [LeftOperand] overflow /\
  U32RefusalPath env site (restoring "y") [LeftOperand] overflow /\
  u32ReachedEvents env site (restoring "x") [LeftOperand] =
    Some [TraverseRead readSite "x" (origin 0 "x")] /\
  u32ReachedEvents env site (restoring "y") [LeftOperand] =
    Some [TraverseRead readSite "y" (origin 1 "y")].
Proof.
  assert (Hx : U32RefusalPath env site (restoring "x") [LeftOperand] overflow).
  { apply u32_path_left, u32_path_here.
    exact (u32_here_operation env addSite TraverseAdd (TraverseName "x") (TraverseNumber 1)
      {| traversalNumber := maxValue; traversalAlias := Some (origin 0 "x");
         traversalEvents := [TraverseRead readSite "x" (origin 0 "x")] |}
      {| traversalNumber := 1; traversalAlias := None; traversalEvents := [] |}
      eq_refl eq_refl eq_refl). }
  split; [exact Hx|]. split; [|split; reflexivity].
  eapply u32_replacement_preserves_arithmetic_refusal_path with
    (e := restoring "x") (path := [LeftOperand; LeftOperand])
    (focus := TraverseName "x") (replacement := TraverseName "y");
    [reflexivity|reflexivity|reflexivity|exact Hx].
Qed.

Print Assumptions u32_replacement_preserves_arithmetic_outcome.
Print Assumptions u32_replacement_preserves_arithmetic_refusal_path.
Print Assumptions u32_equal_operand_replacement_keeps_refusal_and_distinguishes_reads.
