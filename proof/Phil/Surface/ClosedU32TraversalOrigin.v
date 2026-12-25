From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Core Require Import Scalar.
From Phil.LLVM Require Import Scalar.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32BindingOrigin ClosedU32FirstRangeFailure.
Import ListNotations.

(* #2077 N1-A. Connect the successful producer/reconstructor observation
   sequence to the existing lexical-origin and scalar-preservation proofs.
   The former retains exact string names, mathematical values and token
   ordinals; the latter abstracts source identities as naturals. The encoding
   of names is an explicit injective representation premise, not a claim
   about Text, UTF-8, the concrete trace wire, or native execution. *)

Definition traversalOriginMatches (encode : string -> nat)
    (b : TraversalBinding) (o : U32Binding) : Prop :=
  u32BinderSite o = traversalBinder b /\
  traversalRhs b = traversalStatement (u32Ordinal o) /\
  match traversalRoot b with
  | NamedRoot name => u32Root o = encode name /\
      Z.of_nat (u32Value o) = traversalValue b
  | SyntheticRoot => False
  end.

Definition traversalOriginEnv encode (bindings : TraversalList)
    (origins : list U32Binding) : Prop :=
  List.length bindings = List.length origins /\
  forall name,
    match traversalLookup bindings name, u32Lookup (encode name) origins with
    | Some b, Some o => traversalOriginMatches encode b o
    | None, None => True
    | _, _ => False
    end.

Lemma traversal_origin_lookup encode bindings origins name b :
  traversalOriginEnv encode bindings origins ->
  traversalLookup bindings name = Some b ->
  exists o, u32Lookup (encode name) origins = Some o /\
    traversalOriginMatches encode b o.
Proof.
  intros [_ H] Hb. specialize (H name). rewrite Hb in H.
  destruct (u32Lookup (encode name) origins) eqn:Ho; [eauto|contradiction].
Qed.

Lemma traversal_origin_missing encode bindings origins name :
  traversalOriginEnv encode bindings origins ->
  traversalLookup bindings name = None ->
  u32Lookup (encode name) origins = None.
Proof.
  intros [_ H] Hb. specialize (H name). rewrite Hb in H.
  destruct (u32Lookup (encode name) origins); [contradiction|reflexivity].
Qed.

Lemma traversal_origin_extend encode bindings origins name b o :
  (forall x y, encode x = encode y -> x = y) ->
  traversalOriginEnv encode bindings origins ->
  u32Name o = encode name ->
  traversalOriginMatches encode b o ->
  traversalOriginEnv encode ((name,b)::bindings) (o::origins).
Proof.
  intros Hinj [Hlen H] Hname Hmatch. split; [simpl; lia|].
  intro key. simpl. rewrite Hname.
  destruct (String.eqb key name) eqn:Heq.
  - apply String.eqb_eq in Heq. subst key. now rewrite Nat.eqb_refl.
  - assert (Hneq : Nat.eqb (encode key) (encode name) = false).
    { apply Nat.eqb_neq. intro Hsame. apply Hinj in Hsame. subst key.
      now rewrite String.eqb_refl in Heq. }
    rewrite Hneq. apply H.
Qed.

(* An expression's alias is not an untrusted assertion: only a lookup of a
   name (possibly under grouping) can produce Some, and that exact read
   occurs in its event history. *)
Lemma traversal_alias_from_read lookup p e result prior :
  traversalExpression lookup p e = TraverseSuccess result ->
  traversalAlias result = Some prior ->
  exists site name, lookup name = Some prior /\
    In (TraverseRead site name prior) (traversalEvents result) /\
    traversalNumber result = traversalValue prior.
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p result H Ha; simpl in H.
  - destruct (traversalInRange z); inversion H; subst; discriminate.
  - destruct (lookup name) as [b|] eqn:Hb; [|discriminate].
    inversion H; subst. simpl in Ha. inversion Ha; subst.
    exists p, name. simpl. auto.
  - eapply IH; eauto.
  - destruct (traversalExpression lookup (traversalChild p LeftOperand) l) as [left|];
      [|discriminate].
    destruct (traversalExpression lookup (traversalChild p RightOperand) r) as [right|];
      [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op (traversalNumber left)
                 (traversalNumber right))); inversion H; subst; discriminate.
Qed.

(* Chronological replay of only the normalized observations actually
   produced by traversalExpression / traversalReconstruct. The origin state
   evolves only on a fresh L binding. N reads must refer to the current
   prefix; an alias carries the exact immediate binder (not merely equal
   bits); a named R selects an emitted definition, not an alias literal.
   Calculations leave the lexical environment alone. *)
Inductive U32TraversalOrigins (encode : string -> nat) :
    list U32Binding -> list TraversalEvent -> Prop :=
| u32_origins_read env p name b o tail :
    u32Lookup (encode name) env = Some o ->
    traversalOriginMatches encode b o ->
    U32TraversalOrigins encode env tail ->
    U32TraversalOrigins encode env (TraverseRead p name b :: tail)
| u32_origins_calc env p lp rp op l r z tail :
    U32TraversalOrigins encode env tail ->
    U32TraversalOrigins encode env (TraverseCalc p lp rp op l r z :: tail)
| u32_origins_define env name b token value tail :
    U32Prefix env ->
    u32Lookup (encode name) env = None ->
    ScalarLiteralValid (ScalarUIntLiteral 32 value) ->
    traversalOriginMatches encode b (u32Definition env (encode name) token value) ->
    U32TraversalOrigins encode (u32Definition env (encode name) token value :: env) tail ->
    U32TraversalOrigins encode env (TraverseBind name b None :: tail)
| u32_origins_alias env name b prior ref o token tail :
    U32Prefix env ->
    u32Lookup (encode name) env = None ->
    u32Lookup (encode ref) env = Some o ->
    traversalOriginMatches encode prior o ->
    traversalOriginMatches encode b (u32Alias env (encode name) token o) ->
    U32TraversalOrigins encode (u32Alias env (encode name) token o :: env) tail ->
    U32TraversalOrigins encode env (TraverseBind name b (Some prior) :: tail)
| u32_origins_return_named env root value o :
    U32Prefix env ->
    In o env ->
    u32Root o = encode root ->
    Z.of_nat (u32Value o) = value ->
    u32EmittedLiteral env (encode root) = Some (ScalarUIntLiteral 32 (Z.to_nat value)) ->
    U32TraversalOrigins encode env [TraverseReturn (NamedRoot root) value]
| u32_origins_return_synthetic env value :
    traversalInRange value = true ->
    U32TraversalOrigins encode env [TraverseReturn SyntheticRoot value].

Lemma traversal_expression_origin_trace encode bindings origins p e result tail :
  traversalOriginEnv encode bindings origins ->
  traversalExpression (traversalLookup bindings) p e = TraverseSuccess result ->
  U32TraversalOrigins encode origins tail ->
  U32TraversalOrigins encode origins (traversalEvents result ++ tail).
Proof.
  intros Henv. revert p result tail.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p result tail H Htail; simpl in H.
  - destruct (traversalInRange z); inversion H; subst. exact Htail.
  - destruct (traversalLookup bindings name) as [b|] eqn:Hb; [|discriminate].
    inversion H; subst. simpl.
    destruct (traversal_origin_lookup _ _ _ _ _ Henv Hb) as [o [Ho Hmatch]].
    eapply u32_origins_read; eauto.
  - eapply IH; eauto.
  - destruct (traversalExpression (traversalLookup bindings) (traversalChild p LeftOperand) l)
      as [left|] eqn:Hl; [|discriminate].
    destruct (traversalExpression (traversalLookup bindings) (traversalChild p RightOperand) r)
      as [right|] eqn:Hr; [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op (traversalNumber left)
                 (traversalNumber right))); inversion H; subst. simpl.
    rewrite <- !app_assoc. eapply IHl; [exact Hl|].
    eapply IHr; [exact Hr|]. constructor. exact Htail.
Qed.

Lemma traversal_range_signed_scalar z :
  traversalInRange z = true ->
  Z.of_nat (Z.to_nat z) = z /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat z)).
Proof.
  change (closedUIntRange z = true -> Z.of_nat (Z.to_nat z) = z /\ ScalarLiteralValid (ScalarUIntLiteral 32 (Z.to_nat z))).
  rewrite closed_uint_range_scalar. intros [Hz Hv]. split; [now apply Z2Nat.id|exact Hv].
Qed.

Theorem traversal_reconstruct_origins encode decls bindings origins index terminal events :
  (forall x y, encode x = encode y -> x = y) ->
  U32Prefix origins ->
  traversalOriginEnv encode bindings origins ->
  TraversalWellTyped (traversalLookup bindings) ->
  index = List.length origins ->
  traversalReconstruct bindings index decls terminal = TraverseSuccess events ->
  U32TraversalOrigins encode origins events.
Proof.
  intros Hinj. revert bindings origins index events.
  induction decls as [|decl rest IH]; intros bindings origins index events Hp Henv Htyped Hindex H;
    simpl in H.
  - destruct (traversalExpression (traversalLookup bindings) (traversalStatement index) terminal)
      as [result|] eqn:He; [|discriminate].
    inversion H; subst events. unfold traversalReturnEvents.
    eapply traversal_expression_origin_trace; [exact Henv|exact He|].
    pose proof (traversal_expression_typed _ _ _ _ Htyped He) as [Hv _].
    destruct (traversalAlias result) as [prior|] eqn:Ha.
    + destruct (traversal_alias_from_read _ _ _ _ _ He Ha) as [site [name [Hlookup [_ Hvalue]]]].
      destruct (traversal_origin_lookup _ _ _ _ _ Henv Hlookup) as [o [Ho Hmatch]].
      destruct Hmatch as [_ [_ Hmatch]].
      destruct (traversalRoot prior) as [root|] eqn:Hroot; [|contradiction].
      destruct Hmatch as [HrootCode Hbits].
      apply u32_lookup_sound in Ho as [Hin _].
      eapply u32_origins_return_named with (o:=o); try eassumption.
      * now rewrite Hvalue, Hbits.
      * rewrite <- HrootCode, (u32_prefix_emitted_origin _ _ Hp Hin).
        unfold u32Literal. rewrite Hvalue, <- Hbits, Nat2Z.id. reflexivity.
    + now constructor.
  - destruct (traversalLookup bindings (traversalName decl)) eqn:Hfresh; [discriminate|].
    destruct (traversalExpression (traversalLookup bindings) (traversalStatement index)
                (traversalExpressionRhs decl)) as [result|] eqn:He; [|discriminate].
    simpl in H.
    destruct (traversalReconstruct ((traversalName decl,traversalBindingOf index decl result)::bindings)
      (S index) rest terminal) as [tail|] eqn:Ht; [|discriminate].
    inversion H; subst events. unfold traversalLetEvents. rewrite <- app_assoc.
    eapply traversal_expression_origin_trace; [exact Henv|exact He|].
    simpl.
    pose proof (traversal_origin_missing _ _ _ _ Henv Hfresh) as Hmissing.
    pose proof (traversal_expression_typed _ _ _ _ Htyped He) as [Hv _].
    pose proof (traversal_lookup_extend_typed bindings decl
      (traversalBindingOf index decl result) Htyped Hv) as Htyped'.
    destruct (traversalAlias result) as [prior|] eqn:Ha.
    + destruct (traversal_alias_from_read _ _ _ _ _ He Ha) as [site [name [Hlookup [_ Hvalue]]]].
      destruct (traversal_origin_lookup _ _ _ _ _ Henv Hlookup) as [o [Ho Hmatch]].
      assert (Hnew : traversalOriginMatches encode (traversalBindingOf index decl result)
        (u32Alias origins (encode (traversalName decl)) (traversalTokenStart decl) o)).
      { unfold traversalOriginMatches, u32Alias, traversalBindingOf, u32BinderSite.
        simpl. rewrite Ha, Hindex, Hvalue. destruct Hmatch as [_ [_ Hmatch]].
        repeat split; try reflexivity. destruct (traversalRoot prior); exact Hmatch. }
      eapply u32_origins_alias with (ref:=name) (o:=o) (token:=traversalTokenStart decl);
        try eassumption.
      eapply (IH _ _ (S index) tail); [econstructor; eauto| |exact Htyped'|simpl; lia|exact Ht].
      eapply traversal_origin_extend; eauto.
    + destruct (traversal_range_signed_scalar _ Hv) as [Hbits Hvalid].
      assert (Hnew : traversalOriginMatches encode (traversalBindingOf index decl result)
        (u32Definition origins (encode (traversalName decl)) (traversalTokenStart decl)
          (Z.to_nat (traversalNumber result)))).
      { unfold traversalOriginMatches, u32Definition, traversalBindingOf, u32BinderSite.
        simpl. rewrite Ha, Hindex. repeat split; auto. }
      eapply u32_origins_define with (token:=traversalTokenStart decl)
        (value:=Z.to_nat (traversalNumber result)); try eassumption.
      eapply (IH _ _ (S index) tail); [econstructor; eauto| |exact Htyped'|simpl; lia|exact Ht].
      eapply traversal_origin_extend; eauto.
Qed.

Corollary traversal_closed_reconstruction_origins encode decls terminal events :
  (forall x y, encode x = encode y -> x = y) ->
  traversalReconstruct [] 0 decls terminal = TraverseSuccess events ->
  U32TraversalOrigins encode [] events.
Proof.
  intros Hinj H. eapply traversal_reconstruct_origins; try eassumption.
  - constructor.
  - split; [reflexivity|intros; exact I].
  - intros name b Hb. discriminate.
  - reflexivity.
Qed.

Corollary traversal_closed_production_origins encode decls terminal events :
  (forall x y, encode x = encode y -> x = y) ->
  traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events ->
  U32TraversalOrigins encode [] events.
Proof.
  rewrite traversal_closed_plan_agrees. apply traversal_closed_reconstruction_origins.
Qed.

(* A named return observation in the origin trace pins the existing
   scalar-preservation obligation to the exact source root, including its
   full mathematical value. A different equal-valued root cannot satisfy it. *)
Lemma traversal_origin_named_return_exact encode env root value :
  U32TraversalOrigins encode env [TraverseReturn (NamedRoot root) value] ->
  U32Prefix env /\
  u32EmittedLiteral env (encode root) = Some (ScalarUIntLiteral 32 (Z.to_nat value)) /\
  exists o, In o env /\ u32Root o = encode root /\
    Z.of_nat (u32Value o) = value.
Proof. intro H. inversion H; subst. eauto 10. Qed.

Theorem traversal_origin_named_return_llvm encode env root value target o :
  U32TraversalOrigins encode env [TraverseReturn (NamedRoot root) value] ->
  In o env -> u32Root o = encode root ->
  llvmScalarSource target = u32ReturnProjection env o ->
  LLVMScalarPreservationSuccess target ->
  llvmTargetLiteralAt target (encode root) = Some (ScalarUIntLiteral 32 (Z.to_nat value)) /\
  llvmTargetReturnValue target 0%nat = Some (encode root) /\
  llvmTargetReturnType target 0%nat = Some (ScalarUIntType 32).
Proof.
  intros Htrace Hin Hr Hsource Hverified.
  destruct (traversal_origin_named_return_exact _ _ _ _ Htrace) as [Hp [Hlit _]].
  pose proof (u32_prefix_emitted_origin _ _ Hp Hin) as Ho.
  rewrite Hr, Hlit in Ho. inversion Ho as [Hvalue].
  pose proof (u32_return_origin_preserved env o target Hp Hin Hsource Hverified) as H.
  rewrite Hr in H. unfold u32Literal in H. now rewrite <- Hvalue in H.
Qed.

(* Recover the earlier immediate binder, not a possibly equal-valued root.
   The same prefix invariant also pins the ultimate definition uniquely. *)
Theorem traversal_origin_alias_exact_parent encode env name b prior tail :
  U32TraversalOrigins encode env (TraverseBind name b (Some prior) :: tail) ->
  exists o origin,
    In o env /\ u32BinderSite o = traversalBinder prior /\
    U32Origin env o origin /\
    (u32Ordinal o < List.length env)%nat /\
    (forall other, In other env ->
      u32BinderSite other = traversalBinder prior -> other = o) /\
    (forall other, U32Origin env o other -> other = origin).
Proof.
  intro H. inversion H; subst.
  match goal with
  | Hp : U32Prefix env, Hlookup : u32Lookup _ env = Some ?o,
    Hmatch : traversalOriginMatches encode prior ?o |- _ =>
      destruct (u32_lookup_sound _ _ _ Hlookup) as [Hin _];
      destruct (u32_prefix_root_origin env Hp o Hin) as [origin Horigin];
      destruct Hmatch as [Hsite _];
      exists o, origin;
      split; [exact Hin|]; split; [exact Hsite|];
      split; [exact Horigin|];
      split; [now apply u32_prefix_ordinal_bound|]; split
  end.
  - intros other Hother Hsame.
    eapply u32_prefix_ordinal_unique; try eassumption.
    unfold u32BinderSite in *. congruence.
  - intros other Hother. eapply u32_origin_unique; eassumption.
Qed.

Corollary traversal_origin_alias_wrong_site_refused encode env name b prior tail :
  (forall o, In o env -> u32BinderSite o <> traversalBinder prior) ->
  ~ U32TraversalOrigins encode env (TraverseBind name b (Some prior) :: tail).
Proof.
  intros Hwrong H.
  destruct (traversal_origin_alias_exact_parent _ _ _ _ _ _ H)
    as [o [origin [Hin [Hsite _]]]].
  exact (Hwrong o Hin Hsite).
Qed.

Open Scope string_scope.
(* Equal computed and literal values must not erase the two-hop alias lineage.
   Exercise the actual traversal rather than creating a detached expression
   evaluator. The prefix proof above applies to this exact inventory. *)
Example traversal_origin_computed_alias_control :
  let decls := [traversalDecl "x" 10
                  (TraverseBinary TraverseAdd (TraverseNumber 1) (TraverseNumber 2));
                traversalDecl "equal" 20 (TraverseNumber 3);
                traversalDecl "first" 30 (TraverseGroup (TraverseName "x"));
                traversalDecl "second" 40 (TraverseGroup (TraverseName "first"))] in
  let terminal := TraverseGroup (TraverseName "second") in
  exists events,
    traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events /\
    List.last events (TraverseReturn SyntheticRoot 0) = TraverseReturn (NamedRoot "x") 3 /\
    forall encode, (forall x y, encode x = encode y -> x = y) ->
      U32TraversalOrigins encode [] events.
Proof.
  simpl. eexists. split; [reflexivity|]. split; [reflexivity|].
  intros encode Hinj.
  eapply (traversal_closed_production_origins encode
    [traversalDecl "x" 10
       (TraverseBinary TraverseAdd (TraverseNumber 1) (TraverseNumber 2));
     traversalDecl "equal" 20 (TraverseNumber 3);
     traversalDecl "first" 30 (TraverseGroup (TraverseName "x"));
     traversalDecl "second" 40 (TraverseGroup (TraverseName "first"))]
    (TraverseGroup (TraverseName "second"))); [exact Hinj|reflexivity].
Qed.
