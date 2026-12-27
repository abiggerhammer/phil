From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement.
Import ListNotations.
Open Scope list_scope.

(* A name, possibly grouped, produces exactly one read and carries that
   immediate binding. Every successful binary operation emits a final
   calculation, including operations whose value equals an operand. *)
Definition u32AliasFromEvents (events : list TraversalEvent) : option TraversalBinding :=
  match events with
  | [TraverseRead _ _ binding] => Some binding
  | _ => None
  end.

Theorem u32_success_alias_from_events env p e result :
  traversalExpression env p e = TraverseSuccess result ->
  traversalAlias result = u32AliasFromEvents (traversalEvents result).
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p result H.
  - cbn [traversalExpression] in H.
    destruct (traversalInRange z); inversion H; reflexivity.
  - cbn [traversalExpression] in H.
    destruct (env name); inversion H; reflexivity.
  - now apply (IH (traversalChild p ThroughGroup)).
  - cbn [traversalExpression] in H.
    destruct (traversalExpression env (traversalChild p LeftOperand) l) as [left|];
      [|discriminate].
    cbn [traversalThen] in H.
    destruct (traversalExpression env (traversalChild p RightOperand) r) as [right|];
      [|discriminate].
    cbn [traversalThen] in H.
    destruct (traversalInRange
      (traversalMath op (traversalNumber left) (traversalNumber right)));
      [|discriminate].
    injection H as <-. cbn [traversalAlias traversalEvents].
    rewrite app_assoc.
    destruct (traversalEvents left ++ traversalEvents right) as [|event rest];
      [reflexivity|].
    destruct rest; destruct event; reflexivity.
Qed.

(* Equal-value occurrences can only be identified if the ordered events
   match as well. Together the number and events determine the complete
   result, including the binding used by declaration and return emission. *)
Theorem u32_success_result_from_number_and_events env other p q e edited result replay :
  traversalExpression env p e = TraverseSuccess result ->
  traversalExpression other q edited = TraverseSuccess replay ->
  (traversalNumber result = traversalNumber replay /\
   traversalEvents result = traversalEvents replay <-> result = replay).
Proof.
  intros Hresult Hreplay. split; [|now intros ->].
  intros [Hnumber Hevents].
  pose proof (u32_success_alias_from_events _ _ _ _ Hresult) as Halias.
  pose proof (u32_success_alias_from_events _ _ _ _ Hreplay) as HreplayAlias.
  assert (traversalAlias result = traversalAlias replay) by congruence.
  destruct result, replay; cbn in *; congruence.
Qed.

Open Scope string_scope.
Open Scope Z_scope.

Local Definition origin (index : nat) name : TraversalBinding :=
  {| traversalBinder := (index, 0%nat); traversalRhs := traversalStatement index;
     traversalRoot := NamedRoot name; traversalValue := 42 |}.
Local Definition env := traversalInsert
  (traversalInsert traversalEmpty "a" (origin 0 "a")) "b" (origin 1 "b").
Local Definition site := traversalStatement 2.
Local Definition a := TraverseGroup (TraverseName "a").
Local Definition b := TraverseGroup (TraverseName "b").
Local Definition computed := TraverseBinary TraverseAdd a (TraverseNumber 0).

Example u32_alias_trace_distinguishes_equal_payloads :
  exists directA directB sum,
    traversalExpression env site a = TraverseSuccess directA /\
    traversalExpression env site b = TraverseSuccess directB /\
    traversalExpression env site computed = TraverseSuccess sum /\
    traversalNumber directA = traversalNumber directB /\
    traversalNumber directA = traversalNumber sum /\
    u32AliasFromEvents (traversalEvents directA) = Some (origin 0 "a") /\
    u32AliasFromEvents (traversalEvents directB) = Some (origin 1 "b") /\
    u32AliasFromEvents (traversalEvents sum) = None.
Proof.
  eexists _, _, _. repeat split; reflexivity.
Qed.

Print Assumptions u32_success_alias_from_events.
Print Assumptions u32_success_result_from_number_and_events.
Print Assumptions u32_alias_trace_distinguishes_equal_payloads.
