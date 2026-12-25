From Stdlib Require Import Lists.List Strings.String Strings.Ascii
  Arith.PeanoNat Init.Decimal Numbers.DecimalString ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32RenderedIdentity.
Import ListNotations.
Open Scope string_scope.

(* #2077 N1-A. Exact normalized byte-string spelling of Compiler.uintExprId,
   uintBinderId and the G/L/R suffixes of lowerUIntExpression/expectedExpr.
   Indices are mathematical nonnegative naturals (the admitted Int domain
   has this representation). This does not certify Text, lexer offsets,
   bounded machine Int arithmetic or the complete row/UTF-8 wire codec. *)

Fixpoint u32SplitColon (s : string) : option (string * string) :=
  match s with
  | EmptyString => None
  | String c rest =>
      if Ascii.eqb c ":"%char then Some (EmptyString, rest)
      else option_map (fun pair => (String c (fst pair), snd pair))
                      (u32SplitColon rest)
  end.

Lemma u32_split_colon_decimal d suffix :
  u32SplitColon (DecimalString.NilEmpty.string_of_uint d ++ String ":"%char suffix) =
  Some (DecimalString.NilEmpty.string_of_uint d, suffix).
Proof. induction d; simpl; now rewrite ?IHd. Qed.

Definition u32DirectionByte (d : TraversalDirection) : ascii :=
  match d with ThroughGroup => "G"%char | LeftOperand => "L"%char | RightOperand => "R"%char end.

Fixpoint u32RenderPath (p : list TraversalDirection) : string :=
  match p with
  | [] => EmptyString
  | d :: rest => String (u32DirectionByte d) (u32RenderPath rest)
  end.

Fixpoint u32ReadPath (s : string) : option (list TraversalDirection) :=
  match s with
  | EmptyString => Some []
  | String c rest =>
      let dir := if Ascii.eqb c "G"%char then Some ThroughGroup
                 else if Ascii.eqb c "L"%char then Some LeftOperand
                 else if Ascii.eqb c "R"%char then Some RightOperand else None in
      match dir, u32ReadPath rest with
      | Some d, Some p => Some (d :: p)
      | _, _ => None
      end
  end.

Lemma u32_read_path p : u32ReadPath (u32RenderPath p) = Some p.
Proof. induction p as [|d rest IH]; [reflexivity|]. destruct d; simpl; now rewrite IH. Qed.

Lemma u32_render_path_app p q :
  u32RenderPath (p ++ q)%list = u32RenderPath p ++ u32RenderPath q.
Proof. induction p; simpl; [reflexivity|now rewrite IHp]. Qed.

Definition u32ExpressionIdentity (p : TraversalSite) : string :=
  "s" ++ u32NameDecimal (fst p) ++ ":r" ++ u32RenderPath (snd p).

Definition u32ReadExpressionIdentity (s : string) : option TraversalSite :=
  match s with
  | String c rest =>
      if Ascii.eqb c "s"%char then
        match u32SplitColon rest with
        | Some (digits, String marker tail) =>
            if Ascii.eqb marker "r"%char then
              match u32ReadDecimal digits, u32ReadPath tail with
              | Some n, Some p => Some (n,p)
              | _, _ => None
              end
            else None
        | _ => None
        end
      else None
  | _ => None
  end.

Theorem u32_expression_identity_roundtrip p :
  u32ReadExpressionIdentity (u32ExpressionIdentity p) = Some p.
Proof.
  destruct p as [index path]. unfold u32ExpressionIdentity.
  change
    (match u32SplitColon (u32NameDecimal index ++ String ":"%char
             (String "r"%char (u32RenderPath path))) with
     | Some (digits, String marker tail) =>
       if Ascii.eqb marker "r"%char then
         match u32ReadDecimal digits, u32ReadPath tail with
         | Some n, Some p => Some (n,p)
         | _, _ => None end else None
     | _ => None end = Some (index,path)).
  unfold u32NameDecimal at 1. rewrite u32_split_colon_decimal.
  change (match u32ReadDecimal (u32NameDecimal index), u32ReadPath (u32RenderPath path) with
      | Some n, Some p => Some (n,p) | _, _ => None end = Some (index,path)).
  now rewrite u32_read_decimal, u32_read_path.
Qed.

Theorem u32_expression_identity_injective p q :
  u32ExpressionIdentity p = u32ExpressionIdentity q -> p = q.
Proof.
  intro H. apply (f_equal u32ReadExpressionIdentity) in H.
  now rewrite !u32_expression_identity_roundtrip in H; injection H.
Qed.

Theorem u32_expression_identity_child p d :
  u32ExpressionIdentity (traversalChild p d) =
    u32ExpressionIdentity p ++ String (u32DirectionByte d) EmptyString.
Proof.
  destruct p as [index path].
  unfold u32ExpressionIdentity, traversalChild. simpl fst. simpl snd.
  rewrite u32_render_path_app. simpl. repeat rewrite u32_append_assoc. reflexivity.
Qed.

Definition u32BinderIdentity (site : nat * nat) : string :=
  "b" ++ u32NameDecimal (fst site) ++ ":" ++ u32NameDecimal (snd site).

Definition u32ReadBinderIdentity (s : string) : option (nat * nat) :=
  match s with
  | String c rest =>
      if Ascii.eqb c "b"%char then
        match u32SplitColon rest with
        | Some (digits, token) =>
           match u32ReadDecimal digits, u32ReadDecimal token with
           | Some n, Some t => Some (n,t)
           | _, _ => None end
        | _ => None end
      else None
  | _ => None
  end.

Theorem u32_binder_identity_roundtrip site :
  u32ReadBinderIdentity (u32BinderIdentity site) = Some site.
Proof.
  destruct site as [index token]. unfold u32BinderIdentity.
  change
    (match u32SplitColon (u32NameDecimal index ++ String ":"%char (u32NameDecimal token)) with
     | Some (digits, suffix) =>
       match u32ReadDecimal digits, u32ReadDecimal suffix with
       | Some n, Some t => Some (n,t) | _, _ => None end
     | _ => None end = Some (index,token)).
  unfold u32NameDecimal at 1. rewrite u32_split_colon_decimal.
  change (match u32ReadDecimal (u32NameDecimal index), u32ReadDecimal (u32NameDecimal token) with
    | Some n, Some t => Some (n,t) | _, _ => None end = Some (index,token)).
  now rewrite !u32_read_decimal.
Qed.

Theorem u32_binder_identity_injective s t :
  u32BinderIdentity s = u32BinderIdentity t -> s = t.
Proof.
  intro H. apply (f_equal u32ReadBinderIdentity) in H.
  now rewrite !u32_binder_identity_roundtrip in H; injection H.
Qed.

Theorem u32_binder_expression_namespaces s p :
  u32BinderIdentity s <> u32ExpressionIdentity p.
Proof. discriminate. Qed.

(* An expression's successful read and calculation observations are exactly
   its corresponding syntactic sites, in postorder. Literal/group rows are
   not retained by TraversalEvent; therefore this is not a full row census. *)
Fixpoint u32ObservationPaths (e : TraversalExpr) : list (list TraversalDirection) :=
  match e with
  | TraverseNumber _ => []
  | TraverseName _ => [[]]
  | TraverseGroup child => map (cons ThroughGroup) (u32ObservationPaths child)
  | TraverseBinary _ l r =>
      (map (cons LeftOperand) (u32ObservationPaths l) ++
       map (cons RightOperand) (u32ObservationPaths r) ++ [[]])%list
  end.

Definition u32EventSite (ev : TraversalEvent) : option TraversalSite :=
  match ev with
  | TraverseRead p _ _ | TraverseCalc p _ _ _ _ _ _ => Some p
  | _ => None
  end.

Definition u32ExtendSite (p : TraversalSite) (q : list TraversalDirection) : TraversalSite :=
  (fst p, (snd p ++ q)%list).

Lemma u32_extend_child p d q :
  u32ExtendSite (traversalChild p d) q = u32ExtendSite p (d :: q).
Proof.
  destruct p as [i path]. unfold u32ExtendSite, traversalChild; simpl.
  now rewrite <- app_assoc.
Qed.

Theorem u32_expression_observation_paths lookup p e result :
  traversalExpression lookup p e = TraverseSuccess result ->
  map u32EventSite (traversalEvents result) =
    map (fun q => Some (u32ExtendSite p q)) (u32ObservationPaths e).
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr]; intros p result H; simpl in H.
  - destruct (traversalInRange z); [|discriminate]. now inversion H.
  - destruct (lookup name); [|discriminate]. inversion H; subst. simpl.
    destruct p as [i path]. unfold u32ExtendSite. simpl. now rewrite app_nil_r.
  - cbn [u32ObservationPaths]. rewrite (IH _ _ H), map_map.
    apply map_ext. intro q. simpl. now rewrite u32_extend_child.
  - destruct (traversalExpression lookup (traversalChild p LeftOperand) l) as [lv|] eqn:Hl; [|discriminate].
    destruct (traversalExpression lookup (traversalChild p RightOperand) r) as [rv|] eqn:Hr; [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op (traversalNumber lv) (traversalNumber rv))); [|discriminate].
    inversion H; subst. cbn [traversalEvents u32ObservationPaths].
    repeat rewrite map_app. rewrite (IHl _ _ Hl), (IHr _ _ Hr).
    repeat rewrite map_map.
    assert (El : map (fun q => Some (u32ExtendSite (traversalChild p LeftOperand) q)) (u32ObservationPaths l) =
          map (fun q => Some (u32ExtendSite p (LeftOperand :: q))) (u32ObservationPaths l)).
    { apply map_ext. intro q. now rewrite u32_extend_child. }
    assert (Er : map (fun q => Some (u32ExtendSite (traversalChild p RightOperand) q)) (u32ObservationPaths r) =
          map (fun q => Some (u32ExtendSite p (RightOperand :: q))) (u32ObservationPaths r)).
    { apply map_ext. intro q. now rewrite u32_extend_child. }
    rewrite El, Er. destruct p as [i path]. simpl. unfold u32ExtendSite. simpl.
    now rewrite app_nil_r.
Qed.

Lemma u32_nodup_map_inj {A B : Type} (f : A -> B) items :
  (forall a b, f a = f b -> a = b) ->
  NoDup items -> NoDup (map f items).
Proof.
  intros Hinj H. induction H as [|a rest Hnot Hnd IH]; simpl; constructor; auto.
  intro Hmem. apply in_map_iff in Hmem as [b [Heq Hmem]].
  apply Hinj in Heq. subst b. contradiction.
Qed.

Theorem u32_observation_paths_nodup e : NoDup (u32ObservationPaths e).
Proof.
  induction e as [z|name|inner IH|op l IHl r IHr]; simpl.
  - constructor.
  - repeat constructor. simpl. tauto.
  - apply u32_nodup_map_inj; [intros a b H; now injection H|exact IH].
  - apply NoDup_app.
    + apply u32_nodup_map_inj; [intros a b H; now injection H|exact IHl].
    + apply NoDup_app.
      * apply u32_nodup_map_inj; [intros a b H; now injection H|exact IHr].
      * repeat constructor. simpl. tauto.
      * intros a Ha Hnil. apply in_map_iff in Ha as [q [<- _]].
        simpl in Hnil. destruct Hnil as [H|H]; [discriminate|contradiction].
    + intros a Ha Hother. apply in_map_iff in Ha as [q [<- _]].
      apply in_app_iff in Hother as [Hr|Hnil].
      * apply in_map_iff in Hr as [other [H _]]. discriminate.
      * simpl in Hnil. destruct Hnil as [H|H]; [discriminate|contradiction].
Qed.

Lemma u32_extend_site_injective p q r :
  u32ExtendSite p q = u32ExtendSite p r -> q = r.
Proof.
  destruct p as [i path]. unfold u32ExtendSite; simpl.
  intro H. injection H as Htail. now apply app_inv_head in Htail.
Qed.

Definition u32EventIdentity (event : TraversalEvent) : option string :=
  option_map u32ExpressionIdentity (u32EventSite event).

Theorem u32_expression_observation_identities lookup p e result :
  traversalExpression lookup p e = TraverseSuccess result ->
  map u32EventIdentity (traversalEvents result) =
    map (fun q => Some (u32ExpressionIdentity (u32ExtendSite p q))) (u32ObservationPaths e).
Proof.
  intro H.
  pose proof (f_equal (map (option_map u32ExpressionIdentity))
      (u32_expression_observation_paths _ _ _ _ H)) as E.
  rewrite !map_map in E. exact E.
Qed.

(* Equal evaluated integers do not permit substituting another occurrence.
   An expression's entire successful normalized observation inventory has
   pairwise distinct rendered expression IDs, including nested groups and
   repeated equal-valued operands. *)
Theorem u32_expression_observation_identities_nodup lookup p e result :
  traversalExpression lookup p e = TraverseSuccess result ->
  NoDup (map u32EventIdentity (traversalEvents result)).
Proof.
  intro H. rewrite (u32_expression_observation_identities _ _ _ _ H).
  apply u32_nodup_map_inj.
  - intros q r E.
    apply (f_equal (fun x => match x with Some s => s | None => EmptyString end)) in E.
    cbn beta iota in E.
    apply u32_expression_identity_injective in E.
    now apply u32_extend_site_injective in E.
  - apply u32_observation_paths_nodup.
Qed.

Theorem u32_calculation_operand_spelling p :
  u32ExpressionIdentity (traversalChild p LeftOperand) <>
    u32ExpressionIdentity (traversalChild p RightOperand).
Proof.
  intro H. apply u32_expression_identity_injective in H.
  change (u32ExtendSite p [LeftOperand] = u32ExtendSite p [RightOperand]) in H.
  apply u32_extend_site_injective in H. discriminate.
Qed.

(* A name observation's exact binder and RHS IDs recover their full normalized
   identity, independent of the integer or emitted root shared by aliases. *)
Theorem u32_read_exact_binding_identity b other :
  u32BinderIdentity (traversalBinder b) =
    u32BinderIdentity (traversalBinder other) ->
  u32ExpressionIdentity (traversalRhs b) =
    u32ExpressionIdentity (traversalRhs other) ->
  traversalBinder b = traversalBinder other /\ traversalRhs b = traversalRhs other.
Proof.
  intros Hb Hr. split.
  - now apply u32_binder_identity_injective.
  - now apply u32_expression_identity_injective.
Qed.

Example u32_occurrence_spelling_nested_control :
  u32ExpressionIdentity
    (traversalChild (traversalChild (traversalStatement 12) ThroughGroup) LeftOperand) =
  "s12:rGL" /\
  u32ExpressionIdentity
    (traversalChild (traversalChild (traversalStatement 12) ThroughGroup) RightOperand) =
  "s12:rGR" /\
  u32BinderIdentity (12%nat, 34%nat) = "b12:34".
Proof. repeat split; reflexivity. Qed.

Example u32_occurrence_wrong_operand_equal_values_control :
  let lookup := traversalLookup
    [("x", {| traversalBinder := (0%nat, 10%nat);
               traversalRhs := traversalStatement 0;
               traversalRoot := NamedRoot "x"; traversalValue := 7%Z |})] in
  match traversalExpression lookup (traversalStatement 1)
    (TraverseBinary TraverseAdd (TraverseGroup (TraverseName "x")) (TraverseName "x")) with
  | TraverseSuccess result =>
      map u32EventIdentity (traversalEvents result) =
      [Some "s1:rLG"; Some "s1:rR"; Some "s1:r"]
  | TraverseFailure _ => False
  end.
Proof. reflexivity. Qed.

(* Bind and return rows intentionally refer to their RHS/root rather than
   introducing another read/calculation site. Collect only those observed
   expression sites, then lift uniqueness to the complete closed body. *)
Definition u32CollectPresent {A : Type} (items : list (option A)) : list A :=
  flat_map (fun item => match item with Some a => [a] | None => [] end) items.

Definition u32CollectEventSites events := u32CollectPresent (map u32EventSite events).

Lemma u32_collect_present_map_some {A B : Type} (f : A -> B) items :
  u32CollectPresent (map (fun q => Some (f q)) items) = map f items.
Proof. induction items; simpl; [reflexivity|now rewrite IHitems]. Qed.

Lemma u32_collect_sites_app l r :
  u32CollectEventSites (l ++ r)%list =
    (u32CollectEventSites l ++ u32CollectEventSites r)%list.
Proof. unfold u32CollectEventSites, u32CollectPresent. now rewrite map_app, flat_map_app. Qed.

Lemma u32_collect_expression_sites lookup p e result :
  traversalExpression lookup p e = TraverseSuccess result ->
  u32CollectEventSites (traversalEvents result) =
    map (u32ExtendSite p) (u32ObservationPaths e).
Proof.
  intro H. unfold u32CollectEventSites.
  rewrite (u32_expression_observation_paths _ _ _ _ H).
  apply u32_collect_present_map_some.
Qed.

Lemma u32_collect_expression_nodup lookup p e result :
  traversalExpression lookup p e = TraverseSuccess result ->
  NoDup (u32CollectEventSites (traversalEvents result)).
Proof.
  intro H. rewrite (u32_collect_expression_sites _ _ _ _ H).
  apply u32_nodup_map_inj; [apply u32_extend_site_injective|apply u32_observation_paths_nodup].
Qed.

Lemma u32_collect_expression_statement lookup i e result :
  traversalExpression lookup (traversalStatement i) e = TraverseSuccess result ->
  Forall (fun p => fst p = i) (u32CollectEventSites (traversalEvents result)).
Proof.
  intro H. rewrite (u32_collect_expression_sites _ _ _ _ H).
  apply Forall_forall. intros p Hp. apply in_map_iff in Hp as [q [<- _]]. reflexivity.
Qed.

Theorem u32_body_observed_sites_unique decls env index terminal events :
  traversalReconstruct env index decls terminal = TraverseSuccess events ->
  NoDup (u32CollectEventSites events) /\
  Forall (fun p => (index <= fst p)%nat) (u32CollectEventSites events).
Proof.
  revert env index events.
  induction decls as [|decl rest IH]; intros env index events H; simpl in H.
  - destruct (traversalExpression (traversalLookup env) (traversalStatement index) terminal)
      as [result|] eqn:He; [|discriminate].
    inversion H; subst. unfold traversalReturnEvents.
    rewrite u32_collect_sites_app. change (u32CollectEventSites [TraverseReturn
      (match traversalAlias result with Some b => traversalRoot b | None => SyntheticRoot end)
      (traversalNumber result)] ) with (@nil TraversalSite).
    rewrite app_nil_r.
    split; [eapply u32_collect_expression_nodup; exact He|].
    pose proof (u32_collect_expression_statement _ _ _ _ He) as Hs.
    apply Forall_forall. intros p Hp. rewrite Forall_forall in Hs. rewrite (Hs _ Hp). apply Nat.le_refl.
  - destruct (traversalLookup env (traversalName decl)); [discriminate|].
    destruct (traversalExpression (traversalLookup env) (traversalStatement index)
                 (traversalExpressionRhs decl)) as [result|] eqn:He; [|discriminate].
    simpl in H.
    destruct (traversalReconstruct ((traversalName decl,traversalBindingOf index decl result)::env)
                (S index) rest terminal) as [tail|] eqn:Ht; [|discriminate].
    inversion H; subst. unfold traversalLetEvents.
    repeat rewrite u32_collect_sites_app.
    change (u32CollectEventSites [TraverseBind (traversalName decl)
      (traversalBindingOf index decl result) (traversalAlias result)]) with (@nil TraversalSite).
    rewrite app_nil_r.
    specialize (IH _ _ _ Ht) as [Hnd Hbound].
    pose proof (u32_collect_expression_statement _ _ _ _ He) as Hs.
    split.
    + apply NoDup_app.
      * eapply u32_collect_expression_nodup; exact He.
      * exact Hnd.
      * intros p Hp Htail.
        rewrite Forall_forall in Hs, Hbound.
        specialize (Hs _ Hp). specialize (Hbound _ Htail).
        rewrite Hs in Hbound. now apply Nat.nle_succ_diag_l in Hbound.
    + apply Forall_app. split.
      * apply Forall_forall. intros p Hp. rewrite Forall_forall in Hs.
        rewrite (Hs _ Hp). apply Nat.le_refl.
      * apply Forall_forall. intros p Hp. rewrite Forall_forall in Hbound.
        eapply Nat.le_trans; [apply Nat.le_succ_diag_r|now apply Hbound].
Qed.

Corollary u32_closed_body_exact_identity_inventory decls terminal events :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events ->
  NoDup (map u32ExpressionIdentity (u32CollectEventSites events)).
Proof.
  rewrite traversal_closed_plan_agrees. intro H.
  apply (u32_nodup_map_inj u32ExpressionIdentity).
  - apply u32_expression_identity_injective.
  - exact (proj1 (u32_body_observed_sites_unique _ _ _ _ _ H)).
Qed.
