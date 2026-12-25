From Stdlib Require Import ZArith Bool.Bool Lists.List Lia.
From Phil.Core Require Import Scalar NumericSemantics.
Import ListNotations.
Open Scope Z_scope.

(* #2077 / N1-A.  A calculation tree AFTER the closed source envelope and
   identifier resolution, as in Compiler.inspectExpr / lowerUIntExpression.
   A leaf is a contextual literal or the resolved value of an earlier binding.
   Sites are opaque occurrence identities supplied by that resolution.
   This is the ordered mathematical/range part of the proof, not a proof of
   parser coverage, site extraction, Haskell execution or native realization. *)

Inductive ClosedUIntOp := ClosedAdd | ClosedSub | ClosedMul.

Definition closedUIntMath (op : ClosedUIntOp) (l r : Z) : Z :=
  match op with
  | ClosedAdd => l + r
  | ClosedSub => l - r
  | ClosedMul => l * r
  end.

Definition closedUIntRange (z : Z) : bool :=
  (0 <=? z) && (z <? 2 ^ 32).

(* Connect the mathematical range to the existing Core scalar validity
   judgment, without evaluating a 32-bit value as a unary natural. *)
Lemma closed_uint_range_scalar z :
  closedUIntRange z = true <->
  0 <= z /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat z)).
Proof.
  unfold closedUIntRange, ScalarLiteralValid.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  split.
  - intros [Hz Hr]. split; [exact Hz|]. split; [lia|].
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by exact Hz.
    rewrite Nat2Z.inj_pow. exact Hr.
  - intros [Hz [_ Hr]]. split; [exact Hz|].
    apply Nat2Z.inj_lt in Hr.
    rewrite Z2Nat.id in Hr by exact Hz.
    rewrite Nat2Z.inj_pow in Hr. exact Hr.
Qed.

(* Closed, correctly sorted operands have no symbolic obligation.  In
   checkUIntMath the exact mathematical result is supplied to the plain
   Core gate, and a range failure is reported instead of repaired. *)
Lemma closed_uint_plain_gate z :
  decidePlainInteger true true true (closedUIntRange z) =
    PlainIntegerEstablished <-> closedUIntRange z = true.
Proof.
  destruct (closedUIntRange z); simpl; split; congruence.
Qed.

Inductive ClosedUIntExpr :=
| ClosedLeaf (site : nat) (value : Z)
| ClosedGroup (child : ClosedUIntExpr)
| ClosedBinary (site : nat) (op : ClosedUIntOp) (left right : ClosedUIntExpr).

(* Keep the full ordered operation identity in the failure, not just its
   result. This corresponds to the operation/site/left/right/result fields
   of RunnableClosedUIntError's ClosedUIntOperation. *)
Inductive ClosedUIntCheck :=
| LeafRangeCheck (site : nat) (value : Z)
| OperationRangeCheck (site : nat) (op : ClosedUIntOp) (left right : Z).

Definition checkedMath (c : ClosedUIntCheck) : Z :=
  match c with
  | LeafRangeCheck _ z => z
  | OperationRangeCheck _ op l r => closedUIntMath op l r
  end.

Definition checkRejected (c : ClosedUIntCheck) : bool :=
  match c with
  | LeafRangeCheck _ z => negb (closedUIntRange z)
  | OperationRangeCheck _ op l r =>
      match decidePlainInteger true true true
              (closedUIntRange (closedUIntMath op l r)) with
      | PlainIntegerEstablished => false
      | _ => true
      end
  end.

Lemma closed_uint_check_rejected c :
  checkRejected c = negb (closedUIntRange (checkedMath c)).
Proof.
  destruct c; simpl; [reflexivity|].
  destruct (closedUIntRange (closedUIntMath op left right)); reflexivity.
Qed.

Inductive ClosedUIntOutcome :=
| ClosedEstablished (value : Z)
| ClosedRefused (failure : ClosedUIntCheck).

Definition admitCalculation c :=
  if checkRejected c then ClosedRefused c
  else ClosedEstablished (checkedMath c).

(* Mirrors left-to-right Either sequencing; in particular a later operation
   cannot evaluate, even if its unchecked integer result would be in range. *)
Fixpoint evaluateClosedUInt (e : ClosedUIntExpr) : ClosedUIntOutcome :=
  match e with
  | ClosedLeaf s z => admitCalculation (LeafRangeCheck s z)
  | ClosedGroup child => evaluateClosedUInt child
  | ClosedBinary s op l r =>
      match evaluateClosedUInt l with
      | ClosedRefused c => ClosedRefused c
      | ClosedEstablished lv =>
          match evaluateClosedUInt r with
          | ClosedRefused c => ClosedRefused c
          | ClosedEstablished rv =>
              admitCalculation (OperationRangeCheck s op lv rv)
          end
      end
  end.

(* Independent specification: unbounded evaluation with an ordered inventory
   of EVERY range check. The inventory includes both ordered operands at
   an operation, even when the operation is never reached by the checker. *)
Fixpoint uncheckedClosedUInt (e : ClosedUIntExpr) : Z :=
  match e with
  | ClosedLeaf _ z => z
  | ClosedGroup child => uncheckedClosedUInt child
  | ClosedBinary _ op l r =>
      closedUIntMath op (uncheckedClosedUInt l) (uncheckedClosedUInt r)
  end.

Fixpoint closedUIntChecks (e : ClosedUIntExpr) : list ClosedUIntCheck :=
  match e with
  | ClosedLeaf s z => [LeafRangeCheck s z]
  | ClosedGroup child => closedUIntChecks child
  | ClosedBinary s op l r =>
      closedUIntChecks l ++ closedUIntChecks r ++
        [OperationRangeCheck s op (uncheckedClosedUInt l) (uncheckedClosedUInt r)]
  end.

Definition firstRangeFailure e := find checkRejected (closedUIntChecks e).

Lemma find_closed_uint_append l r :
  find checkRejected (l ++ r) =
    match find checkRejected l with
    | Some c => Some c
    | None => find checkRejected r
    end.
Proof.
  induction l as [|c l IH]; simpl; [reflexivity|].
  destruct (checkRejected c); [reflexivity|exact IH].
Qed.

(* A precise, reusable correspondence, stronger than refusal of particular
   repaired examples: the first offending occurrence and exact operation
   are preserved, in postorder, with left before right. *)
Theorem closed_uint_first_range_failure e :
  evaluateClosedUInt e =
    match firstRangeFailure e with
    | Some c => ClosedRefused c
    | None => ClosedEstablished (uncheckedClosedUInt e)
    end.
Proof.
  induction e as [s z|child IH|s op l IHl r IHr].
  - cbn [evaluateClosedUInt firstRangeFailure closedUIntChecks uncheckedClosedUInt find].
    unfold admitCalculation.
    destruct (checkRejected (LeafRangeCheck s z)); reflexivity.
  - exact IH.
  - unfold firstRangeFailure in *.
    cbn [evaluateClosedUInt closedUIntChecks uncheckedClosedUInt].
    rewrite IHl, IHr, !find_closed_uint_append.
    destruct (find checkRejected (closedUIntChecks l)); [reflexivity|].
    destruct (find checkRejected (closedUIntChecks r)); [reflexivity|].
    unfold admitCalculation. cbn [find].
    destruct (checkRejected
      (OperationRangeCheck s op (uncheckedClosedUInt l) (uncheckedClosedUInt r)));
      reflexivity.
Qed.

Theorem closed_uint_refusal_exact e c :
  evaluateClosedUInt e = ClosedRefused c <-> firstRangeFailure e = Some c.
Proof.
  rewrite closed_uint_first_range_failure.
  destruct (firstRangeFailure e); split; congruence.
Qed.

(* The first failure has a precise prefix of successful range checks.
   This provides a reusable way to validate the order of the diagnostic,
   rather than merely showing that some calculation failed. *)
Lemma closed_uint_find_first checks c :
  find checkRejected checks = Some c <->
  exists before after,
    checks = before ++ c :: after /\
    Forall (fun k => closedUIntRange (checkedMath k) = true) before /\
    closedUIntRange (checkedMath c) = false.
Proof.
  induction checks as [|k ks IH].
  - split; [discriminate|].
    intros [before [after [H _]]]. destruct before; discriminate.
  - cbn [find]. rewrite closed_uint_check_rejected.
    destruct (closedUIntRange (checkedMath k)) eqn:Hk; simpl.
    + split.
      * intros H. apply IH in H.
        destruct H as [before [after [H [Hbefore Hbad]]]].
        exists (k :: before), after. simpl. rewrite H.
        repeat split; [now constructor|exact Hbad].
      * intros [before [after [H [Hbefore Hbad]]]].
        destruct before as [|x xs].
        -- simpl in H. inversion H; subst. congruence.
        -- simpl in H. inversion H; subst.
           inversion Hbefore; subst. apply IH. exists xs, after. auto.
    + split.
      * intros H. inversion H; subst.
        exists [], ks. repeat split; [constructor|exact Hk].
      * intros [before [after [H [Hbefore Hbad]]]].
        destruct before as [|x xs].
        -- simpl in H. inversion H. reflexivity.
        -- simpl in H. inversion H; subst. inversion Hbefore; subst.
           congruence.
Qed.

Theorem closed_uint_failure_has_valid_prefix e c :
  evaluateClosedUInt e = ClosedRefused c <->
  exists before after,
    closedUIntChecks e = before ++ c :: after /\
    Forall (fun k => closedUIntRange (checkedMath k) = true) before /\
    closedUIntRange (checkedMath c) = false.
Proof.
  split.
  - intros H. apply closed_uint_refusal_exact in H.
    exact (proj1 (closed_uint_find_first (closedUIntChecks e) c) H).
  - intros H. apply closed_uint_refusal_exact.
    exact (proj2 (closed_uint_find_first (closedUIntChecks e) c) H).
Qed.

Theorem closed_uint_no_repair e bad :
  In bad (closedUIntChecks e) ->
  closedUIntRange (checkedMath bad) = false ->
  exists first, evaluateClosedUInt e = ClosedRefused first.
Proof.
  intros Hin Hbad.
  rewrite closed_uint_first_range_failure.
  unfold firstRangeFailure.
  destruct (find checkRejected (closedUIntChecks e)) eqn:Hfind; [eauto|].
  apply find_none with (x := bad) in Hfind; [|exact Hin].
  rewrite closed_uint_check_rejected, Hbad in Hfind. discriminate.
Qed.

Corollary closed_uint_no_repair_even_when_final_in_range e bad :
  In bad (closedUIntChecks e) ->
  closedUIntRange (checkedMath bad) = false ->
  closedUIntRange (uncheckedClosedUInt e) = true ->
  exists first, evaluateClosedUInt e = ClosedRefused first.
Proof. intros Hin Hbad _. now apply (closed_uint_no_repair e bad). Qed.

Theorem closed_uint_left_failure_precedes_right e r s op c :
  evaluateClosedUInt e = ClosedRefused c ->
  evaluateClosedUInt (ClosedBinary s op e r) = ClosedRefused c.
Proof. intros H. simpl. now rewrite H. Qed.

Theorem closed_uint_right_failure_preserves_site l e s op lv c :
  evaluateClosedUInt l = ClosedEstablished lv ->
  evaluateClosedUInt e = ClosedRefused c ->
  evaluateClosedUInt (ClosedBinary s op l e) = ClosedRefused c.
Proof. intros Hl He. simpl. now rewrite Hl, He. Qed.

(* A statement prefix is evaluated even if no subsequent expression uses
   its value. This models the range-only part of lowerClosedUInt's foldM over
   the already resolved, fresh let declarations, followed by its final return.
   Binding lookup/freshness are separate premises of this normalization. *)
Fixpoint evaluateClosedUIntBody (bindings : list ClosedUIntExpr)
    (terminal : ClosedUIntExpr) : ClosedUIntOutcome :=
  match bindings with
  | [] => evaluateClosedUInt terminal
  | rhs :: rest =>
      match evaluateClosedUInt rhs with
      | ClosedRefused c => ClosedRefused c
      | ClosedEstablished _ => evaluateClosedUIntBody rest terminal
      end
  end.

Definition closedUIntBodyChecks bindings terminal :=
  concat (map closedUIntChecks bindings) ++ closedUIntChecks terminal.

Theorem closed_uint_body_first_range_failure bindings terminal :
  evaluateClosedUIntBody bindings terminal =
    match find checkRejected (closedUIntBodyChecks bindings terminal) with
    | Some c => ClosedRefused c
    | None => ClosedEstablished (uncheckedClosedUInt terminal)
    end.
Proof.
  induction bindings as [|rhs rest IH].
  - apply closed_uint_first_range_failure.
  - cbn [evaluateClosedUIntBody].
    unfold closedUIntBodyChecks at 1. cbn [map concat].
    rewrite <- app_assoc, find_closed_uint_append, closed_uint_first_range_failure.
    unfold firstRangeFailure.
    destruct (find checkRejected (closedUIntChecks rhs)); [reflexivity|].
    exact IH.
Qed.

Theorem closed_uint_unused_binding_failure prefix rhs suffix terminal c :
  Forall (fun e => exists v, evaluateClosedUInt e = ClosedEstablished v) prefix ->
  evaluateClosedUInt rhs = ClosedRefused c ->
  evaluateClosedUIntBody (prefix ++ rhs :: suffix) terminal = ClosedRefused c.
Proof.
  intros Hprefix Hrhs. induction Hprefix as [|e es He Hes IH].
  - simpl. now rewrite Hrhs.
  - destruct He as [v Hv]. simpl. now rewrite Hv, IH.
Qed.

(* Positive and negative controls retain full ordered error identity.
   In particular the unchecked final results of the first three examples
   are 4294967295, 0 and 0, respectively. *)
Example closed_uint_overflow_then_subtract :
  evaluateClosedUInt
    (ClosedBinary 4 ClosedSub
      (ClosedGroup (ClosedBinary 2 ClosedAdd (ClosedLeaf 0 4294967295)
        (ClosedLeaf 1 1))) (ClosedLeaf 3 1)) =
    ClosedRefused (OperationRangeCheck 2 ClosedAdd 4294967295 1).
Proof. reflexivity. Qed.

Example closed_uint_underflow_then_add :
  evaluateClosedUInt
    (ClosedBinary 4 ClosedAdd
      (ClosedBinary 2 ClosedSub (ClosedLeaf 0 0) (ClosedLeaf 1 1))
      (ClosedLeaf 3 1)) =
    ClosedRefused (OperationRangeCheck 2 ClosedSub 0 1).
Proof. reflexivity. Qed.

Example closed_uint_zero_does_not_discard_right_failure :
  evaluateClosedUInt
    (ClosedBinary 4 ClosedMul (ClosedLeaf 0 0)
      (ClosedBinary 3 ClosedMul (ClosedLeaf 1 65536) (ClosedLeaf 2 65536))) =
    ClosedRefused (OperationRangeCheck 3 ClosedMul 65536 65536).
Proof. reflexivity. Qed.

Example closed_uint_two_invalid_children_left_first :
  evaluateClosedUInt
    (ClosedBinary 6 ClosedAdd
      (ClosedBinary 2 ClosedSub (ClosedLeaf 0 0) (ClosedLeaf 1 1))
      (ClosedBinary 5 ClosedAdd (ClosedLeaf 3 4294967295) (ClosedLeaf 4 1))) =
    ClosedRefused (OperationRangeCheck 2 ClosedSub 0 1).
Proof. reflexivity. Qed.

Example closed_uint_valid_ordered_subtraction :
  evaluateClosedUInt (ClosedBinary 2 ClosedSub (ClosedLeaf 0 7) (ClosedLeaf 1 3)) =
    ClosedEstablished 4.
Proof. reflexivity. Qed.

Example closed_uint_unused_failed_binding :
  evaluateClosedUIntBody
    [ClosedLeaf 0 42; ClosedBinary 3 ClosedAdd
      (ClosedLeaf 1 4294967295) (ClosedLeaf 2 1)]
    (ClosedLeaf 4 0) =
    ClosedRefused (OperationRangeCheck 3 ClosedAdd 4294967295 1).
Proof. reflexivity. Qed.
