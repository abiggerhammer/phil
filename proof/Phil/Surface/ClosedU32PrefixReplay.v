From Stdlib Require Import Lists.List Strings.String ZArith Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32OperandOrigin ClosedU32OccurrenceIdentity.
Import ListNotations.

(* #2077 N1-A: the normalized successful statement trace may be split
   only at a checked lexical prefix.  Its suffix is evaluated with the
   exact bindings created by that prefix, not an arbitrary table of
   numerically equivalent values.  No parser or concrete encoding claim. *)
Inductive U32CheckedPrefix : TraversalList -> nat -> list TraversalLet ->
    TraversalList -> list TraversalEvent -> Prop :=
| u32_prefix_empty bindings index :
    U32CheckedPrefix bindings index [] bindings []
| u32_prefix_step bindings index decl result rest final suffix :
    traversalLookup bindings (traversalName decl) = None ->
    traversalExpression (traversalLookup bindings) (traversalStatement index)
      (traversalExpressionRhs decl) = TraverseSuccess result ->
    U32CheckedPrefix
      ((traversalName decl, traversalBindingOf index decl result) :: bindings)
      (S index) rest final suffix ->
    U32CheckedPrefix bindings index (decl :: rest) final
      (traversalLetEvents index decl result ++ suffix).

Theorem u32_checked_prefix_unique bindings index prefix b1 b2 e1 e2 :
  U32CheckedPrefix bindings index prefix b1 e1 ->
  U32CheckedPrefix bindings index prefix b2 e2 -> b1 = b2 /\ e1 = e2.
Proof.
  intros H. revert b2 e2.
  induction H; intros b2 e2 H2; inversion H2; subst; auto.
  assert (result0 = result) by congruence. subst result0.
  match goal with Htail : U32CheckedPrefix _ _ rest _ _ |- _ => destruct (IHU32CheckedPrefix _ _ Htail) as [-> ->] end. auto.
Qed.

Theorem u32_reconstruct_split_prefix bindings index prefix rest terminal events :
  traversalReconstruct bindings index (prefix ++ rest) terminal = TraverseSuccess events <->
  exists reached earlier later,
    U32CheckedPrefix bindings index prefix reached earlier /\
    traversalReconstruct reached (index + List.length prefix) rest terminal = TraverseSuccess later /\
    events = (earlier ++ later)%list.
Proof.
  revert bindings index events.
  induction prefix as [|decl prefix IH]; intros bindings index events; simpl.
  - rewrite Nat.add_0_r. split.
    + intro H. exists bindings, [], events. repeat split; auto. constructor.
    + intros (reached & earlier & later & H & Htail & ->).
      inversion H; subst. exact Htail.
  - destruct (traversalLookup bindings (traversalName decl)) eqn:Hfresh.
    + split; [discriminate|]. intros (reached & earlier & later & H & _ & _).
      inversion H; subst; congruence.
    + destruct (traversalExpression (traversalLookup bindings) (traversalStatement index)
        (traversalExpressionRhs decl)) as [result|error] eqn:He; simpl.
      * set (extended := (traversalName decl, traversalBindingOf index decl result) :: bindings).
        replace (index + S (List.length prefix))%nat with (S index + List.length prefix)%nat by lia.
        split.
        -- destruct (traversalReconstruct extended (S index) (prefix ++ rest) terminal)
             as [tail|err] eqn:Ht; [|discriminate]. intro H; inversion H; subst events.
           apply IH in Ht as (reached & earlier & later & Hp & Hr & ->).
           exists reached, (traversalLetEvents index decl result ++ earlier)%list, later.
           split; [econstructor; eauto|]. split; [exact Hr|apply app_assoc].
        -- intros (reached & earlier & later & Hp & Hr & ->).
           inversion Hp; subst. assert (result0 = result) by congruence. subst result0.
           assert (Ht : traversalReconstruct extended (S index) (prefix ++ rest) terminal =
                        TraverseSuccess (suffix ++ later)%list).
           { apply IH. exists reached, suffix, later. auto. }
           rewrite Ht. simpl. now rewrite app_assoc.
      * split; [discriminate|]. intros (reached & earlier & later & Hp & _ & _).
        inversion Hp; subst; congruence.
Qed.

(* The checked prefix creates exactly one earlier binding for each
   declaration. Its ordinal cannot come from a later statement. *)
Definition u32BindingsEarlier (bindings : TraversalList) (index : nat) : Prop :=
  forall name b, traversalLookup bindings name = Some b ->
    (fst (traversalBinder b) < index)%nat /\
    traversalRhs b = traversalStatement (fst (traversalBinder b)).

Lemma u32_extend_earlier bindings index decl result :
  u32BindingsEarlier bindings index ->
  u32BindingsEarlier
    ((traversalName decl, traversalBindingOf index decl result) :: bindings) (S index).
Proof.
  intros H name b. simpl. destruct (String.eqb name (traversalName decl)).
  - intro Hb. inversion Hb; subst b. simpl. split; [lia|reflexivity].
  - intro Hb. destruct (H _ _ Hb) as [Hlt Hr]. split; [lia|exact Hr].
Qed.

Theorem u32_checked_prefix_earlier bindings index prefix reached events :
  u32BindingsEarlier bindings index ->
  U32CheckedPrefix bindings index prefix reached events ->
  u32BindingsEarlier reached (index + List.length prefix).
Proof.
  intros H Hprefix. induction Hprefix.
  - now rewrite Nat.add_0_r.
  - simpl. replace (index + S (List.length rest))%nat with (S index + List.length rest)%nat by lia.
    apply IHHprefix. now apply u32_extend_earlier.
Qed.

Theorem u32_checked_prefix_closed_reads_earlier prefix reached events n e result q name binding :
  U32CheckedPrefix [] 0 prefix reached events ->
  n = List.length prefix ->
  traversalExpression (traversalLookup reached) (traversalStatement n) e = TraverseSuccess result ->
  In (TraverseRead q name binding) (traversalEvents result) ->
  (fst (traversalBinder binding) < n)%nat /\
  traversalRhs binding = traversalStatement (fst (traversalBinder binding)) /\
  fst q = n.
Proof.
  intros Hp -> He Hin.
  assert (Hempty : u32BindingsEarlier [] 0) by (intros other bb H; discriminate).
  pose proof (u32_checked_prefix_earlier _ _ _ _ _ Hempty Hp) as Henv.
  apply (u32_expression_event_origin _ _ _ _ _ He) in Hin.
  simpl in Hin. destruct Hin as (path & Hq & Hsub & Hlookup).
  destruct (Henv name binding Hlookup) as [Hlt Hr].
  subst q. repeat split; auto.
Qed.

(* A successful read of a newly introduced binding identifies the exact
   declaration name, ordinal and token start, rather than a value match.
   The initial environment is explicitly distinguished from the prefix. *)
Theorem u32_checked_prefix_lookup_origin bindings index prefix reached events name b :
  U32CheckedPrefix bindings index prefix reached events ->
  traversalLookup reached name = Some b ->
  traversalLookup bindings name = Some b \/
  exists k decl result,
    nth_error prefix k = Some decl /\
    traversalName decl = name /\
    b = traversalBindingOf (index + k) decl result.
Proof.
  intros H Hlookup. induction H.
  - now left.
  - destruct (IHU32CheckedPrefix Hlookup) as [Hfound|(k & d & r & Hnth & Hname & Hb)].
    + simpl in Hfound. destruct (String.eqb name (traversalName decl)) eqn:Hname.
      * right. exists 0%nat, decl, result. simpl. rewrite Nat.add_0_r.
        apply String.eqb_eq in Hname. inversion Hfound. auto.
      * now left.
    + right. exists (S k), d, r. simpl. repeat split; auto.
      replace (index + S k)%nat with (S index + k)%nat by lia. exact Hb.
Qed.

Corollary u32_closed_prefix_lookup_decl prefix reached events name b :
  U32CheckedPrefix [] 0 prefix reached events ->
  traversalLookup reached name = Some b ->
  exists k decl,
    nth_error prefix k = Some decl /\ traversalName decl = name /\
    traversalBinder b = (k, traversalTokenStart decl) /\
    traversalRhs b = traversalStatement k.
Proof.
  intros H Hlookup.
  destruct (u32_checked_prefix_lookup_origin _ _ _ _ _ _ _ H Hlookup)
    as [Hempty|(k & decl & result & Hnth & Hname & ->)]; [discriminate|].
  exists k, decl. simpl. auto.
Qed.

(* Every read in an actually successful entire body, including its return,
   comes from an earlier declaration in that same body.  Accumulate the
   exact prefix relation as the real reconstructor advances. *)
Theorem u32_reconstruct_read_origin_aux prefix bindings earlier rest terminal events q name b :
  U32CheckedPrefix [] 0 prefix bindings earlier ->
  traversalReconstruct bindings (List.length prefix) rest terminal = TraverseSuccess events ->
  In (TraverseRead q name b) events ->
  exists k decl,
    nth_error (prefix ++ rest) k = Some decl /\
    traversalName decl = name /\
    traversalBinder b = (k, traversalTokenStart decl) /\
    traversalRhs b = traversalStatement k /\ (k < fst q)%nat.
Proof.
  revert prefix bindings earlier events.
  induction rest as [|decl rest IH]; intros prefix bindings earlier events Hp H Hin; simpl in H.
  - destruct (traversalExpression (traversalLookup bindings) (traversalStatement (List.length prefix)) terminal)
      as [result|error] eqn:He; [|discriminate]. inversion H; subst events.
    unfold traversalReturnEvents in Hin. apply in_app_or in Hin as [Hin|Hin].
    2: { simpl in Hin. destruct Hin as [Hbad|[]]. discriminate. }
    pose proof (u32_checked_prefix_closed_reads_earlier _ _ _ _ _ _ _ _ _ Hp eq_refl He Hin) as [Hlt [_ Hq]].
    apply (u32_expression_event_origin _ _ _ _ _ He) in Hin.
    simpl in Hin. destruct Hin as (path & Hsite & Hsub & Hlookup).
    destruct (u32_closed_prefix_lookup_decl _ _ _ _ _ Hp Hlookup) as (k & d & Hnth & Hname & Hbinder & Hrhs).
    exists k, d. rewrite app_nil_r. repeat split; auto. rewrite Hbinder in Hlt. simpl in Hlt. lia.
  - destruct (traversalLookup bindings (traversalName decl)) eqn:Hfresh; [discriminate|].
    destruct (traversalExpression (traversalLookup bindings) (traversalStatement (List.length prefix))
      (traversalExpressionRhs decl)) as [result|error] eqn:He; [|discriminate]. simpl in H.
    set (extended := (traversalName decl, traversalBindingOf (List.length prefix) decl result) :: bindings) in *.
    destruct (traversalReconstruct extended (S (List.length prefix)) rest terminal) as [later|error] eqn:Ht; [|discriminate].
    inversion H; subst events. apply in_app_or in Hin as [Hin|Hin].
    + unfold traversalLetEvents in Hin. apply in_app_or in Hin as [Hin|Hin].
      2: { simpl in Hin. destruct Hin as [Hbad|[]]. discriminate. }
      pose proof (u32_checked_prefix_closed_reads_earlier _ _ _ _ _ _ _ _ _ Hp eq_refl He Hin) as [Hlt [_ Hq]].
      apply (u32_expression_event_origin _ _ _ _ _ He) in Hin.
      simpl in Hin. destruct Hin as (path & Hsite & Hsub & Hlookup).
      destruct (u32_closed_prefix_lookup_decl _ _ _ _ _ Hp Hlookup) as (k & d & Hnth & Hname & Hbinder & Hrhs).
      exists k, d. assert (Hk : (k < List.length prefix)%nat) by (apply nth_error_Some; rewrite Hnth; discriminate).
      rewrite nth_error_app1 by exact Hk. repeat split; auto. lia.
    + assert (Hone : U32CheckedPrefix bindings (List.length prefix) [decl] extended
        (traversalLetEvents (List.length prefix) decl result)).
      { rewrite <- (app_nil_r (traversalLetEvents (List.length prefix) decl result)).
        econstructor; [exact Hfresh|exact He|constructor]. }
      (* Composition of checked prefixes is proved directly on their
         derivation, with the index advanced by the actual prefix length. *)
      assert (Hcompose : forall i bs ps reached ev,
          U32CheckedPrefix bs i ps reached ev ->
          forall next final more,
          U32CheckedPrefix reached (i + List.length ps) next final more ->
          U32CheckedPrefix bs i (ps ++ next) final (ev ++ more)%list).
      { intros i bs ps reached ev Hpre. induction Hpre; intros next final' more Hnext; simpl in *.
        - now rewrite Nat.add_0_r in Hnext.
        - rewrite <- app_assoc. econstructor; [exact H0|exact H1|].
          apply IHHpre. now rewrite <- Nat.add_succ_r. }
      assert (Hp' : U32CheckedPrefix [] 0 (prefix ++ [decl]) extended
        (earlier ++ traversalLetEvents (List.length prefix) decl result)%list).
      { eapply Hcompose; [exact Hp|exact Hone]. }
      replace (S (List.length prefix)) with (List.length (prefix ++ [decl])) in Ht by (rewrite length_app; simpl; lia).
      destruct (IH _ _ _ _ Hp' Ht Hin) as (k & d & Hnth & Hname & Hbinder & Hrhs & Hlt).
      exists k, d. rewrite <- app_assoc in Hnth. simpl in Hnth. auto.
Qed.

Corollary u32_closed_body_exact_earlier_read decls terminal events q name b :
  traversalLower traversalEmpty 0 [] decls terminal = TraverseSuccess events ->
  In (TraverseRead q name b) events ->
  exists k decl,
    nth_error decls k = Some decl /\ traversalName decl = name /\
    traversalBinder b = (k, traversalTokenStart decl) /\
    traversalRhs b = traversalStatement k /\ (k < fst q)%nat.
Proof.
  rewrite traversal_closed_plan_agrees. intros H Hin.
  exact (u32_reconstruct_read_origin_aux [] [] [] decls terminal events q name b
    (u32_prefix_empty [] 0) H Hin).
Qed.

Definition u32PrefixReplayDecls :=
  [{| traversalName := "root"%string; traversalTokenStart := 11;
      traversalExpressionRhs := TraverseNumber 4294967295%Z |};
   {| traversalName := "alias"%string; traversalTokenStart := 29;
      traversalExpressionRhs := TraverseGroup (TraverseName "root"%string) |}].
Definition u32PrefixReplayReturn := TraverseBinary TraverseSubtract
  (TraverseName "root"%string) (TraverseName "alias"%string).

(* Same root and maximum value; distinct precise binder coordinates. *)
Example u32_prefix_replay_equal_root_distinct_reads :
  match traversalLower traversalEmpty 0 [] u32PrefixReplayDecls u32PrefixReplayReturn with
  | TraverseSuccess events =>
      In (TraverseRead (2%nat,[LeftOperand]) "root"%string
          {| traversalBinder := (0%nat,11%nat); traversalRhs := traversalStatement 0;
             traversalRoot := NamedRoot "root"%string; traversalValue := 4294967295%Z |}) events /\
      In (TraverseRead (2%nat,[RightOperand]) "alias"%string
          {| traversalBinder := (1%nat,29%nat); traversalRhs := traversalStatement 1;
             traversalRoot := NamedRoot "root"%string; traversalValue := 4294967295%Z |}) events
  | TraverseFailure _ => False
  end.
Proof. vm_compute. auto 10. Qed.

Example u32_prefix_replay_wrong_token_refused :
  forall events,
    traversalLower traversalEmpty 0 [] u32PrefixReplayDecls u32PrefixReplayReturn = TraverseSuccess events ->
    ~ In (TraverseRead (2%nat,[RightOperand]) "alias"%string
        {| traversalBinder := (1%nat,11%nat); traversalRhs := traversalStatement 1;
           traversalRoot := NamedRoot "root"%string; traversalValue := 4294967295%Z |}) events.
Proof.
  intros events H Hin.
  destruct (u32_closed_body_exact_earlier_read _ _ _ _ _ _ H Hin)
    as (k & decl & Hnth & Hname & Hbind & Hrhs & Hlt).
  simpl in Hbind. inversion Hbind; subst k.
  vm_compute in Hnth. inversion Hnth; subst decl. discriminate.
Qed.
