From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Core Require Import NumericSemantics.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OccurrenceIdentity.
Import ListNotations.

(* #2077 N1-A. Membership in a successful normalized expression trace
   identifies an actual AST occurrence, not merely a representable value.
   In particular the left and right IDs refer to the immediate operand
   subtrees (including group nodes), with their exact checked results.
   The scope is the normalized traversal; no concrete parser/codec claim. *)

Definition U32ExpressionEventOrigin env p e event : Prop :=
  match event with
  | TraverseRead q name binding =>
      exists path,
        q = u32PathSite p path /\
        u32AtPath e path = Some (TraverseName name) /\
        env name = Some binding
  | TraverseCalc q lp rp op a b z =>
      exists path l r left right,
        q = u32PathSite p path /\
        u32AtPath e path = Some (TraverseBinary op l r) /\
        lp = traversalChild q LeftOperand /\
        rp = traversalChild q RightOperand /\
        traversalExpression env lp l = TraverseSuccess left /\
        traversalExpression env rp r = TraverseSuccess right /\
        a = traversalNumber left /\ b = traversalNumber right /\
        z = traversalMath op a b /\ traversalInRange z = true
  | _ => False
  end.

Lemma u32_expression_origin_group env p e ev :
  U32ExpressionEventOrigin env (traversalChild p ThroughGroup) e ev ->
  U32ExpressionEventOrigin env p (TraverseGroup e) ev.
Proof.
  destruct ev; simpl; try contradiction.
  - intros [path [Hq H]]. exists (ThroughGroup :: path).
    rewrite <- u32_path_site_cons. auto.
  - intros [path [l [r [lv [rv [Hq H]]]]]].
    exists (ThroughGroup :: path), l, r, lv, rv.
    rewrite <- u32_path_site_cons. auto.
Qed.

Lemma u32_expression_origin_left env p op l r ev :
  U32ExpressionEventOrigin env (traversalChild p LeftOperand) l ev ->
  U32ExpressionEventOrigin env p (TraverseBinary op l r) ev.
Proof.
  destruct ev; simpl; try contradiction.
  - intros [path [Hq H]]. exists (LeftOperand :: path).
    rewrite <- u32_path_site_cons. auto.
  - intros [path [l' [r' [lv [rv [Hq H]]]]]].
    exists (LeftOperand :: path), l', r', lv, rv.
    rewrite <- u32_path_site_cons. auto.
Qed.

Lemma u32_expression_origin_right env p op l r ev :
  U32ExpressionEventOrigin env (traversalChild p RightOperand) r ev ->
  U32ExpressionEventOrigin env p (TraverseBinary op l r) ev.
Proof.
  destruct ev; simpl; try contradiction.
  - intros [path [Hq H]]. exists (RightOperand :: path).
    rewrite <- u32_path_site_cons. auto.
  - intros [path [l' [r' [lv [rv [Hq H]]]]]].
    exists (RightOperand :: path), l', r', lv, rv.
    rewrite <- u32_path_site_cons. auto.
Qed.

Theorem u32_expression_event_origin env p e result event :
  traversalExpression env p e = TraverseSuccess result ->
  In event (traversalEvents result) ->
  U32ExpressionEventOrigin env p e event.
Proof.
  revert p result.
  induction e as [z|name|inner IH|op l IHl r IHr];
    intros p result H Hin; simpl in H.
  - destruct (traversalInRange z); inversion H; subst. contradiction.
  - destruct (env name) as [binding|] eqn:Hb; [|discriminate].
    inversion H; subst. simpl in Hin. destruct Hin as [He|[]]. subst event.
    simpl. exists []. rewrite u32_path_site_nil. auto.
  - apply u32_expression_origin_group. eapply IH; eauto.
  - destruct (traversalExpression env (traversalChild p LeftOperand) l)
      as [left|] eqn:Hl; [|discriminate].
    destruct (traversalExpression env (traversalChild p RightOperand) r)
      as [right|] eqn:Hr; [|discriminate].
    simpl in H.
    destruct (traversalInRange (traversalMath op (traversalNumber left)
      (traversalNumber right))) eqn:Hz; [|discriminate].
    inversion H; subst. simpl in Hin.
    apply in_app_or in Hin as [Hin|Hin].
    + eapply u32_expression_origin_left. eapply IHl; eauto.
    + apply in_app_or in Hin as [Hin|Hin].
      * eapply u32_expression_origin_right. eapply IHr; eauto.
      * simpl in Hin. destruct Hin as [He|[]]. subst event.
        simpl. exists [], l, r, left, right.
        rewrite u32_path_site_nil. repeat split; assumption || reflexivity.
Qed.

(* Conversely every descendant in a successfully evaluated expression was
   itself successfully checked, and its actual trace occurs within the
   enclosing trace. This is stronger than a range predicate or a count of
   observation rows: a subtree's exact local read/calculation is retained. *)
Theorem u32_success_descendant env p e result path sub :
  traversalExpression env p e = TraverseSuccess result ->
  u32AtPath e path = Some sub ->
  exists child,
    traversalExpression env (u32PathSite p path) sub = TraverseSuccess child /\
    incl (traversalEvents child) (traversalEvents result).
Proof.
  revert p e result sub.
  induction path as [|direction path IH]; intros p e result sub H Hsub.
  - simpl in Hsub. inversion Hsub; subst. exists result.
    rewrite u32_path_site_nil. split; [exact H|apply incl_refl].
  - destruct direction; destruct e as [z|name|inner|op l r]; simpl in Hsub;
      try discriminate.
    + simpl in H. rewrite <- u32_path_site_cons.
      eapply IH; eauto.
    + simpl in H.
      destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [left|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [right|] eqn:Hr; [|discriminate].
      simpl in H.
      destruct (traversalInRange (traversalMath op (traversalNumber left)
        (traversalNumber right))); inversion H; subst.
      destruct (IH _ _ _ _ Hl Hsub) as [child [Hchild Hinc]].
      exists child. rewrite <- u32_path_site_cons. split; [exact Hchild|].
      intros ev He. simpl. apply in_or_app. left. now apply Hinc.
    + simpl in H.
      destruct (traversalExpression env (traversalChild p LeftOperand) l)
        as [left|] eqn:Hl; [|discriminate].
      destruct (traversalExpression env (traversalChild p RightOperand) r)
        as [right|] eqn:Hr; [|discriminate].
      simpl in H.
      destruct (traversalInRange (traversalMath op (traversalNumber left)
        (traversalNumber right))); inversion H; subst.
      destruct (IH _ _ _ _ Hr Hsub) as [child [Hchild Hinc]].
      exists child. rewrite <- u32_path_site_cons. split; [exact Hchild|].
      intros ev He. simpl. apply in_or_app. right. apply in_or_app.
      left. now apply Hinc.
Qed.

Theorem u32_expression_event_origin_complete env p e result event :
  traversalExpression env p e = TraverseSuccess result ->
  U32ExpressionEventOrigin env p e event ->
  In event (traversalEvents result).
Proof.
  intros H Horig. destruct event; simpl in Horig; try contradiction.
  - destruct Horig as [path [Hsite [Hsub Hbinding]]].
    subst site.
    destruct (u32_success_descendant _ _ _ _ _ _ H Hsub)
      as [child [Hchild Hinc]].
    simpl in Hchild. rewrite Hbinding in Hchild. inversion Hchild; subst.
    apply Hinc. simpl. auto.
  - destruct Horig as (path & l & r & left' & right' & Hsite & Hsub & Hlp & Hrp & Hl & Hr & Ha & Hb & Hz & Hrange).
    subst site leftSite rightSite left right result0.
    destruct (u32_success_descendant _ _ _ _ _ _ H Hsub)
      as [child [Hchild Hinc]].
    simpl in Hchild. rewrite Hl, Hr in Hchild. simpl in Hchild.
    rewrite Hrange in Hchild. inversion Hchild; subst.
    apply Hinc. simpl. apply in_or_app. right. apply in_or_app.
    right. simpl. auto.
Qed.

Corollary u32_expression_exact_event_iff env p e result ev :
  traversalExpression env p e = TraverseSuccess result ->
  (In ev (traversalEvents result) <-> U32ExpressionEventOrigin env p e ev).
Proof.
  intro H. split; [eapply u32_expression_event_origin|eapply u32_expression_event_origin_complete];
    eauto.
Qed.

Corollary u32_calculation_operand_ids_exact env p e result q lp rp op a b z :
  traversalExpression env p e = TraverseSuccess result ->
  In (TraverseCalc q lp rp op a b z) (traversalEvents result) ->
  u32ExpressionIdentity lp = u32ExpressionIdentity (traversalChild q LeftOperand) /\
  u32ExpressionIdentity rp = u32ExpressionIdentity (traversalChild q RightOperand) /\
  u32ExpressionIdentity lp <> u32ExpressionIdentity rp.
Proof.
  intros H Hin. apply (u32_expression_event_origin _ _ _ _ _ H) in Hin.
  simpl in Hin. destruct Hin as (path & l & r & left & right & _ & _ & Hlp & Hrp & _). subst lp rp.
  split; [reflexivity|]. split; [reflexivity|].
  intro Heq. apply u32_expression_identity_injective in Heq.
  destruct q as [i dirs]. inversion Heq as [Hpaths].
  apply app_inv_head in Hpaths. discriminate.
Qed.

Lemma u32_path_site_injective p path other :
  u32PathSite p path = u32PathSite p other -> path = other.
Proof.
  destruct p as [i dirs]. intro H. inversion H as [Hpaths].
  now apply app_inv_head in Hpaths.
Qed.

(* Equal-valued distinct binders cannot be substituted at a read site. *)
Theorem u32_read_site_exact_binding env p e result path name binding otherName otherBinding :
  traversalExpression env p e = TraverseSuccess result ->
  u32AtPath e path = Some (TraverseName name) ->
  env name = Some binding ->
  In (TraverseRead (u32PathSite p path) otherName otherBinding)
    (traversalEvents result) ->
  otherName = name /\ otherBinding = binding.
Proof.
  intros He Hsub Hb Hin.
  apply (u32_expression_event_origin _ _ _ _ _ He) in Hin.
  simpl in Hin. destruct Hin as [other [Hsites [Hother Hlookup]]].
  apply u32_path_site_injective in Hsites. subst other.
  rewrite Hsub in Hother. inversion Hother; subst otherName.
  rewrite Hb in Hlookup. inversion Hlookup; auto.
Qed.

(* Even when a = b or the operator is commutative, exchanged operand IDs
   cannot occur at the same calculation site. *)
Theorem u32_swapped_operand_sites_refused env p e result q op a b z :
  traversalExpression env p e = TraverseSuccess result ->
  ~ In (TraverseCalc q (traversalChild q RightOperand)
       (traversalChild q LeftOperand) op a b z) (traversalEvents result).
Proof.
  intros H Hin. apply (u32_expression_event_origin _ _ _ _ _ H) in Hin.
  simpl in Hin.
  destruct Hin as (path & l & r & left & right & _ & _ & Hwrong & _).
  destruct q as [i dirs]. inversion Hwrong as [Hpaths].
  apply app_inv_head in Hpaths. discriminate.
Qed.

Open Scope string_scope.
Open Scope Z_scope.
Definition u32OperandFixtureA : TraversalBinding :=
  {| traversalBinder := (0%nat, 3%nat); traversalRhs := traversalStatement 0;
     traversalRoot := NamedRoot "a"; traversalValue := 2^31 |}.
Definition u32OperandFixtureB : TraversalBinding :=
  {| traversalBinder := (1%nat, 15%nat); traversalRhs := traversalStatement 1;
     traversalRoot := NamedRoot "b"; traversalValue := 2^31 |}.
Definition u32OperandFixtureEnv : TraversalMap :=
  traversalInsert (traversalInsert traversalEmpty "a" u32OperandFixtureA)
    "b" u32OperandFixtureB.
Definition u32OperandFixture :=
  TraverseGroup (TraverseBinary TraverseSubtract
    (TraverseGroup (TraverseName "a")) (TraverseName "b")).
Definition u32OperandFixtureSite := traversalStatement 2.
Definition u32OperandCalcSite := traversalChild u32OperandFixtureSite ThroughGroup.

Example u32_equal_high_bit_distinct_reads :
  exists result,
    traversalExpression u32OperandFixtureEnv u32OperandFixtureSite u32OperandFixture
      = TraverseSuccess result /\
    traversalEvents result =
      [TraverseRead (traversalChild (traversalChild u32OperandCalcSite LeftOperand)
          ThroughGroup) "a" u32OperandFixtureA;
       TraverseRead (traversalChild u32OperandCalcSite RightOperand) "b" u32OperandFixtureB;
       TraverseCalc u32OperandCalcSite (traversalChild u32OperandCalcSite LeftOperand)
         (traversalChild u32OperandCalcSite RightOperand) TraverseSubtract (2^31) (2^31) 0].
Proof. eexists. split; reflexivity. Qed.

Example u32_equal_high_bit_wrong_binding_refused result :
  traversalExpression u32OperandFixtureEnv u32OperandFixtureSite u32OperandFixture
    = TraverseSuccess result ->
  ~ In (TraverseRead (u32PathSite u32OperandFixtureSite
       [ThroughGroup; LeftOperand; ThroughGroup]) "a" u32OperandFixtureB)
       (traversalEvents result).
Proof.
  intros H Hin.
  destruct (u32_read_site_exact_binding _ _ _ _
    [ThroughGroup; LeftOperand; ThroughGroup] "a" u32OperandFixtureA
    "a" u32OperandFixtureB H eq_refl eq_refl Hin) as [_ Hwrong].
  discriminate Hwrong.
Qed.
