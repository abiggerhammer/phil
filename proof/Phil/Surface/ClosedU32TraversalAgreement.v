From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool Lia.
From Phil.Core Require Import NumericSemantics Scalar.
Import ListNotations.
Open Scope Z_scope.

(* #2077 N1-A: correspondence of the environment and sequencing portions of
   Compiler.lowerClosedUInt and Compiler.reconstructClosedUInt, AFTER the
   original-token UIntPlan has been established. Names are exact strings;
   decoded literals are mathematical integers. Occurrence paths normalize
   uintExprId and its G/L/R suffixes. Root tags normalize sourceScalarValueId
   and uintReturnId (disjoint namespaces). The observations retain semantic
   operands, binding identity and order, not concrete extent/row encoding.
   The map is modeled by its lookup function; this does not certify Haskell
   Data.Map, Text/UTF-8, source acquisition, parser or native execution. *)

Inductive TraversalDirection := ThroughGroup | LeftOperand | RightOperand.
Definition TraversalSite := (nat * list TraversalDirection)%type.
Definition traversalChild (p : TraversalSite) direction : TraversalSite :=
  (fst p, List.app (snd p) [direction]).
Definition traversalStatement (index : nat) : TraversalSite := (index, []).

Inductive TraversalOperator := TraverseAdd | TraverseSubtract | TraverseMultiply.
Definition traversalMath op (left right : Z) :=
  match op with
  | TraverseAdd => left + right
  | TraverseSubtract => left - right
  | TraverseMultiply => left * right
  end.
Definition traversalInRange z := (0 <=? z) && (z <? 2 ^ 32).

Inductive TraversalExpr :=
| TraverseNumber (z : Z)
| TraverseName (name : string)
| TraverseGroup (inner : TraversalExpr)
| TraverseBinary (op : TraversalOperator) (left right : TraversalExpr).

Inductive TraversalRoot := NamedRoot (name : string) | SyntheticRoot.
Record TraversalBinding := {
  traversalBinder : (nat * nat)%type;
  traversalRhs : TraversalSite;
  traversalRoot : TraversalRoot;
  traversalValue : Z
}.
Inductive TraversalRefusal :=
| TraverseDuplicate (name : string)
| TraverseUnbound (site : TraversalSite) (name : string)
| TraverseLiteralRange (site : TraversalSite) (z : Z)
| TraverseOperationRange (site : TraversalSite) (op : TraversalOperator)
    (left right result : Z).

#[universes(template)] Inductive TraversalOutcome (A : Type) :=
| TraverseSuccess (value : A)
| TraverseFailure (error : TraversalRefusal).
Arguments TraverseSuccess {A} _.
Arguments TraverseFailure {A} _.

Definition traversalThen {A B} (x : TraversalOutcome A)
    (k : A -> TraversalOutcome B) : TraversalOutcome B :=
  match x with
  | TraverseSuccess a => k a
  | TraverseFailure error => TraverseFailure error
  end.

Inductive TraversalEvent :=
| TraverseRead (site : TraversalSite) (name : string) (binding : TraversalBinding)
| TraverseCalc (site leftSite rightSite : TraversalSite)
    (op : TraversalOperator) (left right result : Z)
| TraverseBind (name : string) (binding : TraversalBinding)
    (immediate : option TraversalBinding)
| TraverseReturn (root : TraversalRoot) (value : Z).
Record TraversalResult := {
  traversalNumber : Z;
  traversalAlias : option TraversalBinding;
  traversalEvents : list TraversalEvent
}.

Definition TraversalMap := string -> option TraversalBinding.
Definition TraversalList := list (string * TraversalBinding).
Definition traversalEmpty : TraversalMap := fun _ => None.
Definition traversalInsert (env : TraversalMap) name binding : TraversalMap :=
  fun key => if String.eqb key name then Some binding else env key.
Fixpoint traversalLookup (env : TraversalList) name : option TraversalBinding :=
  match env with
  | [] => None
  | (key, binding) :: rest =>
      if String.eqb name key then Some binding else traversalLookup rest name
  end.

Definition TraversalEnvironmentsAgree (map : TraversalMap) (bindings : TraversalList) :=
  forall name, map name = traversalLookup bindings name.

Lemma traversal_insert_agrees map bindings name binding :
  TraversalEnvironmentsAgree map bindings ->
  TraversalEnvironmentsAgree (traversalInsert map name binding)
    ((name, binding) :: bindings).
Proof.
  intros H key. unfold traversalInsert. simpl.
  destruct (String.eqb key name); [reflexivity|apply H].
Qed.

(* Both traversals evaluate left, then right, then the shared exact Core
   authority. A grouped name carries the same immediate binding; a binary
   expression never carries an alias even if its value equals an operand.
   Use the same normalized recursive expression body as its Haskell clauses
   have identical control flow; lookup is the varying representation. *)
Fixpoint traversalExpression (lookup : TraversalMap) (p : TraversalSite)
    (e : TraversalExpr) : TraversalOutcome TraversalResult :=
  match e with
  | TraverseNumber z =>
      if traversalInRange z then
        TraverseSuccess {| traversalNumber := z; traversalAlias := None;
                           traversalEvents := [] |}
      else TraverseFailure (TraverseLiteralRange p z)
  | TraverseName name =>
      match lookup name with
      | None => TraverseFailure (TraverseUnbound p name)
      | Some b =>
          TraverseSuccess {| traversalNumber := traversalValue b;
                             traversalAlias := Some b;
                             traversalEvents := [TraverseRead p name b] |}
      end
  | TraverseGroup inner => traversalExpression lookup (traversalChild p ThroughGroup) inner
  | TraverseBinary op l r =>
      let lp := traversalChild p LeftOperand in
      let rp := traversalChild p RightOperand in
      traversalThen (traversalExpression lookup lp l) (fun left =>
        traversalThen (traversalExpression lookup rp r) (fun right =>
          let a := traversalNumber left in
          let b := traversalNumber right in
          let z := traversalMath op a b in
          match decidePlainInteger true true true (traversalInRange z) with
          | PlainIntegerEstablished =>
              TraverseSuccess
                {| traversalNumber := z; traversalAlias := None;
                   traversalEvents := traversalEvents left ++ traversalEvents right ++
                                      [TraverseCalc p lp rp op a b z] |}
          | _ => TraverseFailure (TraverseOperationRange p op a b z)
          end))
  end.

Theorem traversal_expression_agrees map bindings p e :
  TraversalEnvironmentsAgree map bindings ->
  traversalExpression map p e =
  traversalExpression (traversalLookup bindings) p e.
Proof.
  intros H. revert p.
  induction e as [z|name|inner IH|op l IHl r IHr]; intro p; simpl.
  - reflexivity.
  - now rewrite H.
  - apply IH.
  - now rewrite IHl, IHr.
Qed.

Record TraversalLet := {
  traversalName : string;
  traversalTokenStart : nat;
  traversalExpressionRhs : TraversalExpr
}.

Definition traversalBindingOf index decl result : TraversalBinding :=
  {| traversalBinder := (index, traversalTokenStart decl);
     traversalRhs := traversalStatement index;
     traversalRoot :=
       match traversalAlias result with
       | Some b => traversalRoot b
       | None => NamedRoot (traversalName decl)
       end;
     traversalValue := traversalNumber result |}.

Definition traversalLetEvents index decl result :=
  traversalEvents result ++
  [TraverseBind (traversalName decl) (traversalBindingOf index decl result)
    (traversalAlias result)].

Definition traversalReturnEvents result :=
  traversalEvents result ++
  [TraverseReturn
    (match traversalAlias result with
     | Some b => traversalRoot b
     | None => SyntheticRoot
     end) (traversalNumber result)].

(* Producer's foldM accumulates the checked statements in reverse, whereas
   verifier reconstructs forward from the suffix. This models the respective
   normalized observation inventories, including exact failures. *)
Fixpoint traversalLower (map : TraversalMap) (index : nat)
    (reversed : list TraversalEvent) (decls : list TraversalLet)
    (terminal : TraversalExpr) : TraversalOutcome (list TraversalEvent) :=
  match decls with
  | [] =>
      traversalThen (traversalExpression map (traversalStatement index) terminal)
        (fun result => TraverseSuccess (rev reversed ++ traversalReturnEvents result))
  | decl :: rest =>
      match map (traversalName decl) with
      | Some _ => TraverseFailure (TraverseDuplicate (traversalName decl))
      | None =>
          traversalThen
            (traversalExpression map (traversalStatement index) (traversalExpressionRhs decl))
            (fun result =>
              traversalLower
                (traversalInsert map (traversalName decl) (traversalBindingOf index decl result))
                (S index) (rev (traversalLetEvents index decl result) ++ reversed)
                rest terminal)
      end
  end.

Fixpoint traversalReconstruct (bindings : TraversalList) (index : nat)
    (decls : list TraversalLet) (terminal : TraversalExpr)
    : TraversalOutcome (list TraversalEvent) :=
  match decls with
  | [] =>
      traversalThen (traversalExpression (traversalLookup bindings)
        (traversalStatement index) terminal)
        (fun result => TraverseSuccess (traversalReturnEvents result))
  | decl :: rest =>
      match traversalLookup bindings (traversalName decl) with
      | Some _ => TraverseFailure (TraverseDuplicate (traversalName decl))
      | None =>
          traversalThen
            (traversalExpression (traversalLookup bindings)
              (traversalStatement index) (traversalExpressionRhs decl))
            (fun result =>
              traversalThen
                (traversalReconstruct
                  ((traversalName decl, traversalBindingOf index decl result) :: bindings)
                  (S index) rest terminal)
                (fun tail => TraverseSuccess (traversalLetEvents index decl result ++ tail)))
      end
  end.

Definition traversalPrepend prefix (result : TraversalOutcome (list TraversalEvent)) :=
  traversalThen result (fun tail => TraverseSuccess (prefix ++ tail)).

Theorem traversal_lower_reconstruct_agree decls map bindings index reversed terminal :
  TraversalEnvironmentsAgree map bindings ->
  traversalLower map index reversed decls terminal =
  traversalPrepend (rev reversed)
    (traversalReconstruct bindings index decls terminal).
Proof.
  revert map bindings index reversed.
  induction decls as [|decl rest IH]; intros map bindings index reversed H; simpl.
  - rewrite (traversal_expression_agrees _ _ _ _ H).
    now destruct (traversalExpression (traversalLookup bindings)
                  (traversalStatement index) terminal).
  - rewrite H, (traversal_expression_agrees _ _ _ _ H).
    destruct (traversalLookup bindings (traversalName decl)); [reflexivity|].
    destruct (traversalExpression (traversalLookup bindings)
      (traversalStatement index) (traversalExpressionRhs decl)) as [result|error];
      [|reflexivity].
    simpl.
    rewrite (IH _ _ _ _ (traversal_insert_agrees _ _ _ _ H)).
    rewrite rev_app_distr, rev_involutive.
    destruct (traversalReconstruct
      ((traversalName decl, traversalBindingOf index decl result) :: bindings)
      (S index) rest terminal); simpl; [now rewrite app_assoc|reflexivity].
Qed.

Theorem traversal_closed_plan_agrees decls terminal :
  traversalLower traversalEmpty 0 [] decls terminal =
  traversalReconstruct [] 0 decls terminal.
Proof.
  rewrite (traversal_lower_reconstruct_agree decls traversalEmpty [] 0 [] terminal).
  - destruct (traversalReconstruct [] 0 decls terminal); reflexivity.
  - intros name. reflexivity.
Qed.

(* The exact first error survives the representation change, not merely a
   boolean success/failure flag. In particular a failed child cannot become
   admissible by selecting a different enclosing operator or unused RHS. *)
Theorem traversal_left_refusal lookup p op l r error :
  traversalExpression lookup (traversalChild p LeftOperand) l = TraverseFailure error ->
  traversalExpression lookup p (TraverseBinary op l r) = TraverseFailure error.
Proof. intro H. simpl. now rewrite H. Qed.

Theorem traversal_right_refusal lookup p op l r left error :
  traversalExpression lookup (traversalChild p LeftOperand) l = TraverseSuccess left ->
  traversalExpression lookup (traversalChild p RightOperand) r = TraverseFailure error ->
  traversalExpression lookup p (TraverseBinary op l r) = TraverseFailure error.
Proof. intros Hl Hr. simpl. now rewrite Hl, Hr. Qed.

Theorem traversal_failed_rhs_refuses_both map bindings index reversed decl rest terminal error :
  TraversalEnvironmentsAgree map bindings ->
  map (traversalName decl) = None ->
  traversalExpression map (traversalStatement index) (traversalExpressionRhs decl)
    = TraverseFailure error ->
  traversalLower map index reversed (decl :: rest) terminal = TraverseFailure error /\
  traversalReconstruct bindings index (decl :: rest) terminal = TraverseFailure error.
Proof.
  intros Hagree Hfresh Herror.
  split; simpl.
  - now rewrite Hfresh, Herror.
  - rewrite <- Hagree, <- (traversal_expression_agrees _ _ _ _ Hagree).
    now rewrite Hfresh, Herror.
Qed.

Theorem traversal_grouped_name_exact lookup p name b :
  lookup name = Some b ->
  traversalExpression lookup p (TraverseGroup (TraverseName name)) =
  TraverseSuccess {| traversalNumber := traversalValue b; traversalAlias := Some b;
    traversalEvents := [TraverseRead (traversalChild p ThroughGroup) name b] |}.
Proof. intro H. simpl. now rewrite H. Qed.

Theorem traversal_successful_binary_order lookup p op l r left right result :
  traversalExpression lookup (traversalChild p LeftOperand) l = TraverseSuccess left ->
  traversalExpression lookup (traversalChild p RightOperand) r = TraverseSuccess right ->
  traversalExpression lookup p (TraverseBinary op l r) = TraverseSuccess result ->
  traversalAlias result = None /\
  traversalEvents result =
    traversalEvents left ++ traversalEvents right ++
      [TraverseCalc p (traversalChild p LeftOperand) (traversalChild p RightOperand)
       op (traversalNumber left) (traversalNumber right) (traversalNumber result)] /\
  traversalNumber result = traversalMath op (traversalNumber left) (traversalNumber right).
Proof.
  intros Hl Hr Hresult. simpl in Hresult. rewrite Hl, Hr in Hresult. simpl in Hresult.
  destruct (traversalInRange (traversalMath op (traversalNumber left)
              (traversalNumber right))); inversion Hresult; subst; repeat split; reflexivity.
Qed.

(* The shared Core gate's known, well-typed arguments are justified
   inductively: contextual literals are checked and names are installed only
   after a successful RHS. Every observed calculation, not just the final
   result, retains representable operands and exact mathematical result. *)
Definition TraversalWellTyped (lookup : TraversalMap) :=
  forall name b, lookup name = Some b -> traversalInRange (traversalValue b) = true.

Definition TraversalEventValid (event : TraversalEvent) : Prop :=
  match event with
  | TraverseRead _ _ b => traversalInRange (traversalValue b) = true
  | TraverseCalc _ _ _ op a b z =>
      traversalInRange a = true /\ traversalInRange b = true /\
      traversalInRange z = true /\ z = traversalMath op a b
  | TraverseBind _ b immediate =>
      traversalInRange (traversalValue b) = true /\
      (forall prior, immediate = Some prior ->
        traversalValue prior = traversalValue b /\ traversalRoot prior = traversalRoot b)
  | TraverseReturn _ v => traversalInRange v = true
  end.

Theorem traversal_expression_typed lookup p e result :
  TraversalWellTyped lookup ->
  traversalExpression lookup p e = TraverseSuccess result ->
  traversalInRange (traversalNumber result) = true /\
  Forall TraversalEventValid (traversalEvents result) /\
  (forall b, traversalAlias result = Some b -> traversalValue b = traversalNumber result).
Proof.
  intros Henv. revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p result H; simpl in H.
  - destruct (traversalInRange z) eqn:Hz; [|discriminate].
    inversion H; subst. simpl. repeat split; [exact Hz|constructor|discriminate].
  - destruct (lookup name) as [b|] eqn:Hb; [|discriminate].
    inversion H; subst. simpl.
    pose proof (Henv name b Hb) as Hv.
    repeat split; [exact Hv|constructor; [exact Hv|constructor]|].
    intros prior Hprior. now inversion Hprior.
  - eapply IH. exact H.
  - destruct (traversalExpression lookup (traversalChild p LeftOperand) l) as [left|] eqn:Hl;
      [|discriminate].
    destruct (traversalExpression lookup (traversalChild p RightOperand) r) as [right|] eqn:Hr;
      [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op (traversalNumber left)
                (traversalNumber right))) eqn:Hz; [|discriminate].
    inversion H; subst. simpl.
    specialize (IHl _ _ Hl) as [Hlv [Hle _]].
    specialize (IHr _ _ Hr) as [Hrv [Hre _]].
    split; [exact Hz|]. split.
    + apply Forall_app. split; [exact Hle|].
      apply Forall_app. split; [exact Hre|].
      constructor; [repeat split; assumption || reflexivity|constructor].
    + discriminate.
Qed.

Lemma traversal_lookup_extend_typed bindings decl binding :
  TraversalWellTyped (traversalLookup bindings) ->
  traversalInRange (traversalValue binding) = true ->
  TraversalWellTyped (traversalLookup ((traversalName decl,binding)::bindings)).
Proof.
  intros Henv Hrange name b H. simpl in H.
  destruct (String.eqb name (traversalName decl)).
  - now inversion H; subst.
  - eapply Henv; eauto.
Qed.

Theorem traversal_reconstruct_events_typed decls bindings index terminal events :
  TraversalWellTyped (traversalLookup bindings) ->
  traversalReconstruct bindings index decls terminal = TraverseSuccess events ->
  Forall TraversalEventValid events.
Proof.
  revert bindings index events.
  induction decls as [|decl rest IH]; intros bindings index events Henv H; simpl in H.
  - destruct (traversalExpression (traversalLookup bindings) (traversalStatement index)
                terminal) as [result|error] eqn:He; [|discriminate].
    inversion H; subst.
    pose proof (traversal_expression_typed _ _ _ _ Henv He) as [Hv [Hes _]].
    apply Forall_app. split; [exact Hes|]. constructor; [exact Hv|constructor].
  - destruct (traversalLookup bindings (traversalName decl)); [discriminate|].
    destruct (traversalExpression (traversalLookup bindings) (traversalStatement index)
                (traversalExpressionRhs decl)) as [result|error] eqn:He; [|discriminate].
    simpl in H.
    destruct (traversalReconstruct ((traversalName decl,traversalBindingOf index decl result)::bindings)
      (S index) rest terminal) as [tail|error] eqn:Ht; [|discriminate].
    inversion H; subst.
    pose proof (traversal_expression_typed _ _ _ _ Henv He) as [Hv [Hes Ha]].
    apply Forall_app. split.
    + unfold traversalLetEvents. apply Forall_app. split; [exact Hes|].
      constructor; [|constructor]. simpl. split; [exact Hv|].
      intros prior Hprior. rewrite Hprior. split; [now apply Ha|reflexivity].
    + apply (IH ((traversalName decl,traversalBindingOf index decl result)::bindings) (S index) tail).
      * apply (traversal_lookup_extend_typed bindings decl (traversalBindingOf index decl result)); [exact Henv|exact Hv].
      * exact Ht.
Qed.

Theorem traversal_closed_plan_events_typed decls terminal events :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events ->
  Forall TraversalEventValid events.
Proof.
  rewrite traversal_closed_plan_agrees. apply traversal_reconstruct_events_typed.
  intros name b H. discriminate.
Qed.

(* Explicitly identify what representability means at the existing Core Scalar
   boundary, including the sign check before conversion to a natural. *)
Corollary traversal_observed_operand_core_valid site lp rp op a b z :
  TraversalEventValid (TraverseCalc site lp rp op a b z) ->
  (0 <= a /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat a))) /\
  (0 <= b /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat b))) /\
  (0 <= z /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat z))).
Proof.
  assert (Hrange : forall n, traversalInRange n = true ->
      0 <= n /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat n))).
  { intros n H. unfold traversalInRange in H.
    apply andb_true_iff in H as [Hlo Hhi].
    apply Z.leb_le in Hlo. apply Z.ltb_lt in Hhi.
    split; [exact Hlo|]. unfold ScalarLiteralValid.
    split; [lia|]. apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by exact Hlo. rewrite Nat2Z.inj_pow. exact Hhi. }
  intros [Ha [Hb [Hz _]]]. split; [now apply Hrange|].
  split; now apply Hrange.
Qed.

(* Controls from the adopted scope, including failure precedence and exact
   immediate binding under equal-value aliases. *)
Open Scope string_scope.
Definition traversalDecl name start expr :=
  {| traversalName := name; traversalTokenStart := start; traversalExpressionRhs := expr |}.

Example traversal_overflow_then_repair :
  traversalLower traversalEmpty 0 [] []
    (TraverseBinary TraverseSubtract
      (TraverseBinary TraverseAdd (TraverseNumber 4294967295) (TraverseNumber 1))
      (TraverseNumber 1)) =
  TraverseFailure (TraverseOperationRange (0%nat, [LeftOperand])
    TraverseAdd 4294967295 1 4294967296).
Proof. reflexivity. Qed.

Example traversal_unused_bad_binding :
  traversalReconstruct [] 0
    [traversalDecl "bad" 5 (TraverseBinary TraverseSubtract (TraverseNumber 0) (TraverseNumber 1))]
    (TraverseNumber 8) =
  TraverseFailure (TraverseOperationRange (0%nat, []) TraverseSubtract 0 1 (-1)).
Proof. reflexivity. Qed.

Example traversal_duplicate_precedes_bad_rhs :
  traversalReconstruct [] 0
    [traversalDecl "x" 5 (TraverseNumber 1);
     traversalDecl "x" 8 (TraverseNumber 4294967296)] (TraverseNumber 0) =
  TraverseFailure (TraverseDuplicate "x").
Proof. reflexivity. Qed.

Example traversal_equal_values_retain_distinct_binders :
  let a := traversalBindingOf 0 (traversalDecl "a" 5 (TraverseNumber 2))
         {| traversalNumber := 2; traversalAlias := None; traversalEvents := [] |} in
  let b := traversalBindingOf 1 (traversalDecl "b" 8 (TraverseNumber 2))
         {| traversalNumber := 2; traversalAlias := None; traversalEvents := [] |} in
  traversalReconstruct [] 0
    [traversalDecl "a" 5 (TraverseNumber 2); traversalDecl "b" 8 (TraverseNumber 2)]
    (TraverseBinary TraverseSubtract (TraverseName "b") (TraverseName "a")) =
  TraverseSuccess
    [TraverseBind "a" a None; TraverseBind "b" b None;
     TraverseRead (2%nat,[LeftOperand]) "b" b;
     TraverseRead (2%nat,[RightOperand]) "a" a;
     TraverseCalc (2%nat,[]) (2%nat,[LeftOperand]) (2%nat,[RightOperand])
       TraverseSubtract 2 2 0;
     TraverseReturn SyntheticRoot 0].
Proof. reflexivity. Qed.
