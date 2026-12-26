From Stdlib Require Import Lists.List Strings.String ZArith.
From Phil.Surface Require Import ClosedU32TraversalAgreement
  ClosedU32RefusalPath ClosedU32OccurrenceIdentity ClosedU32ReachedEvents.
Import ListNotations.
Open Scope list_scope.

(* #2077 N1-A. Separate the ordered syntactic observation inventory at
   an actual refusal. Literal nodes have no observation row; a rejected
   name or operation has no completed row. All successful children before
   the rejecting node do, and no later occurrence can supply a row.
   This is a cut of the existing observation paths, not an evaluator. *)
Definition U32ObservationPath := list TraversalDirection.

Fixpoint u32ObservationCut (e : TraversalExpr) (path : U32ObservationPath)
    {struct path} : option (list U32ObservationPath * list U32ObservationPath) :=
  match path, e with
  | [], TraverseNumber _ => Some ([], [])
  | [], TraverseName _ => Some ([], [[]])
  | [], TraverseBinary _ l r =>
      Some (map (cons LeftOperand) (u32ObservationPaths l) ++
            map (cons RightOperand) (u32ObservationPaths r), [[]])
  | ThroughGroup :: rest, TraverseGroup child =>
      match u32ObservationCut child rest with
      | Some (before, after) =>
          Some (map (cons ThroughGroup) before, map (cons ThroughGroup) after)
      | None => None
      end
  | LeftOperand :: rest, TraverseBinary _ l r =>
      match u32ObservationCut l rest with
      | Some (before, after) =>
          Some (map (cons LeftOperand) before,
                map (cons LeftOperand) after ++
                map (cons RightOperand) (u32ObservationPaths r) ++ [[]])
      | None => None
      end
  | RightOperand :: rest, TraverseBinary _ l r =>
      match u32ObservationCut r rest with
      | Some (before, after) =>
          Some (map (cons LeftOperand) (u32ObservationPaths l) ++
                map (cons RightOperand) before,
                map (cons RightOperand) after ++ [[]])
      | None => None
      end
  | _, _ => None
  end.

Lemma u32_cut_site_map p d paths :
  map (fun q => Some (u32ExtendSite (traversalChild p d) q)) paths =
  map (fun q => Some (u32ExtendSite p q)) (map (cons d) paths).
Proof.
  rewrite map_map. apply map_ext. intro q. now rewrite u32_extend_child.
Qed.

(* One proof establishes the exact ordered cut and the identity of every
   completed event site against the independent syntactic inventory. *)
Theorem u32_refusal_observation_cut env p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  exists before after,
    u32ObservationCut e path = Some (before, after) /\
    u32ObservationPaths e = before ++ after /\
    map u32EventSite events = map (fun q => Some (u32ExtendSite p q)) before /\
    ~ In path before.
Proof.
  intro Hpath. revert events.
  induction Hpath; intros events Hevents.
  - destruct H as [z Hz|name Hname|op l r lv rv Hl Hr Hrange]; simpl in Hevents.
    + inversion Hevents; subst. exists [], []. simpl. auto.
    + inversion Hevents; subst. exists [], [[]]. simpl. auto.
    + rewrite Hl, Hr in Hevents. inversion Hevents; subst.
      exists (map (cons LeftOperand) (u32ObservationPaths l) ++
        map (cons RightOperand) (u32ObservationPaths r)), [[]].
      split; [reflexivity|]. split; [simpl; now rewrite app_assoc|].
      split.
      * rewrite map_app.
        rewrite (u32_expression_observation_paths _ _ _ _ Hl),
          (u32_expression_observation_paths _ _ _ _ Hr).
        rewrite !u32_cut_site_map. now rewrite map_app.
      * intro Hin. apply in_app_or in Hin as [Hin|Hin];
          apply in_map_iff in Hin as (q & Hq & _); discriminate.
  - simpl in Hevents.
    destruct (IHHpath _ Hevents) as (before & after & Hcut & Hpartition & Hsites & Hnot).
    exists (map (cons ThroughGroup) before), (map (cons ThroughGroup) after).
    simpl. rewrite Hcut. split; [reflexivity|]. split.
    + rewrite Hpartition. apply map_app.
    + split.
      * rewrite Hsites. apply u32_cut_site_map.
      * intro Hin. apply in_map_iff in Hin as (q & Hq & Hin).
        injection Hq as ->. contradiction.
  - simpl in Hevents.
    destruct (IHHpath _ Hevents) as (before & after & Hcut & Hpartition & Hsites & Hnot).
    exists (map (cons LeftOperand) before),
      (map (cons LeftOperand) after ++ map (cons RightOperand) (u32ObservationPaths r) ++ [[]]).
    simpl. rewrite Hcut. split; [reflexivity|]. split.
    + rewrite Hpartition, map_app. now rewrite !app_assoc.
    + split.
      * rewrite Hsites. apply u32_cut_site_map.
      * intro Hin. apply in_map_iff in Hin as (q & Hq & Hin).
        injection Hq as ->. contradiction.
  - simpl in Hevents. rewrite H in Hevents.
    destruct (u32ReachedEvents env (traversalChild p RightOperand) r path)
      as [rest|] eqn:Hrest; [|discriminate].
    inversion Hevents; subst events.
    destruct (IHHpath _ eq_refl) as (before & after & Hcut & Hpartition & Hsites & Hnot).
    exists (map (cons LeftOperand) (u32ObservationPaths l) ++ map (cons RightOperand) before),
      (map (cons RightOperand) after ++ [[]]).
    simpl. rewrite Hcut. split; [reflexivity|]. split.
    + rewrite Hpartition, map_app. now rewrite !app_assoc.
    + split.
      * rewrite map_app, (u32_expression_observation_paths _ _ _ _ H), Hsites.
        rewrite !u32_cut_site_map. now rewrite map_app.
      * intro Hin. apply in_app_or in Hin as [Hin|Hin].
        -- apply in_map_iff in Hin as (q & Hq & _). discriminate.
        -- apply in_map_iff in Hin as (q & Hq & Hin). injection Hq as ->. contradiction.
Qed.

(* The completed rows form a prefix of the full postorder observation
   inventory, with no gaps, duplicates, reordered equal-valued operands
   or conflation with later sites. *)
Corollary u32_refusal_observation_prefix env p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  exists suffix,
    map (fun q => Some (u32ExtendSite p q)) (u32ObservationPaths e) =
      map u32EventSite events ++ suffix.
Proof.
  intros Hp He.
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hp He)
    as (before & after & _ & Hpartition & Hsites & _).
  exists (map (fun q => Some (u32ExtendSite p q)) after).
  now rewrite Hpartition, map_app, Hsites.
Qed.

Lemma u32_cut_nodup_prefix {A : Type} (before after : list A) :
  NoDup (before ++ after) -> NoDup before.
Proof.
  induction before as [|x before IH]; simpl; intro H; [constructor|].
  inversion H; subst. constructor.
  - intro Hin. apply H2. apply in_or_app. now left.
  - now apply IH.
Qed.

Corollary u32_refusal_completed_sites_nodup env p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  NoDup (map u32EventSite events).
Proof.
  intros Hp He.
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hp He)
    as (before & after & _ & Hpartition & Hsites & _).
  rewrite Hsites. apply u32_nodup_map_inj.
  - intros q r Hqr. injection Hqr as Hqr. now apply app_inv_head in Hqr.
  - pose proof (u32_observation_paths_nodup e) as Hnd.
    rewrite Hpartition in Hnd. eapply u32_cut_nodup_prefix; exact Hnd.
Qed.

Corollary u32_refusal_site_not_completed env p e path error events :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  ~ In (Some (u32PathSite p path)) (map u32EventSite events).
Proof.
  intros Hp He.
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hp He)
    as (before & after & _ & _ & Hsites & Hnot).
  rewrite Hsites. intro Hin. apply in_map_iff in Hin as (q & Hq & Hin).
  change (Some (u32ExtendSite p q) = Some (u32ExtendSite p path)) in Hq.
  injection Hq as Hq. apply app_inv_head in Hq. now subst q.
Qed.

Lemma u32_cut_nodup_disjoint {A : Type} (before after : list A) (q : A) :
  NoDup (before ++ after) -> In q after -> ~ In q before.
Proof.
  induction before as [|x before IH]; simpl; intros Hnd Hafter Hbefore.
  - contradiction.
  - inversion Hnd as [|? ? Hnot Htail]; subst. destruct Hbefore as [<-|Hbefore].
    + apply Hnot. apply in_or_app. now right.
    + eapply IH; eauto.
Qed.

(* If a later occurrence is syntactically present, it cannot be claimed
   among the reached event sites even when its value would be equal to
   one of the checked operands. *)
Theorem u32_refusal_uncompleted_sites_excluded env p e path error events before after q :
  U32RefusalPath env p e path error ->
  u32ReachedEvents env p e path = Some events ->
  u32ObservationCut e path = Some (before, after) ->
  In q after ->
  ~ In (Some (u32ExtendSite p q)) (map u32EventSite events).
Proof.
  intros Hp He Hcut Hafter.
  destruct (u32_refusal_observation_cut _ _ _ _ _ _ Hp He)
    as (early & late & Hcut' & Hpartition & Hsites & _).
  rewrite Hcut in Hcut'. inversion Hcut'; subst early late.
  rewrite Hsites. intro Hin. apply in_map_iff in Hin as (r & Hr & Hin).
  injection Hr as Hr. apply app_inv_head in Hr. subst r.
  pose proof (u32_observation_paths_nodup e) as Hnd.
  rewrite Hpartition in Hnd. exact (u32_cut_nodup_disjoint _ _ _ Hnd Hafter Hin).
Qed.

(* The existing nested overflow fixture has two completed reads.
   The rejecting addition, its ancestor addition, unvisited right name,
   and enclosing multiplication all belong to the uncompleted suffix. *)
Example u32_nested_overflow_cut_control :
  u32ObservationCut u32ReachedFixture u32ReachedFixturePath =
    Some ([[LeftOperand; LeftOperand];
           [LeftOperand; RightOperand; LeftOperand]],
          [[LeftOperand; RightOperand]; [LeftOperand]; [RightOperand]; []]).
Proof. reflexivity. Qed.

(* Refusing a literal (which has no observation row) must still cut before
   an unvisited read and enclosing arithmetic calculation. *)
Open Scope string_scope.
Example u32_literal_cut_control :
  u32ObservationCut (TraverseBinary TraverseMultiply
    (TraverseNumber (2^32)%Z) (TraverseName "unvisited"))
    [LeftOperand] = Some ([], [[RightOperand]; []]) /\
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseMultiply
      (TraverseNumber (2^32)%Z) (TraverseName "unvisited")) =
      TraverseFailure (TraverseLiteralRange
        (traversalChild (traversalStatement 0) LeftOperand) (2^32)%Z) /\
  u32ReachedEvents traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseMultiply
      (TraverseNumber (2^32)%Z) (TraverseName "unvisited"))
      [LeftOperand] = Some [].
Proof. repeat split; reflexivity. Qed.

Example u32_unbound_cut_control :
  u32ObservationCut (TraverseBinary TraverseAdd
    (TraverseGroup (TraverseName "missing")) (TraverseName "later"))
    [LeftOperand; ThroughGroup] =
      Some ([], [[LeftOperand; ThroughGroup]; [RightOperand]; []]) /\
  traversalExpression traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd
      (TraverseGroup (TraverseName "missing")) (TraverseName "later")) =
    TraverseFailure (TraverseUnbound
      (u32PathSite (traversalStatement 0) [LeftOperand; ThroughGroup]) "missing") /\
  u32ReachedEvents traversalEmpty (traversalStatement 0)
    (TraverseBinary TraverseAdd
      (TraverseGroup (TraverseName "missing")) (TraverseName "later"))
    [LeftOperand; ThroughGroup] = Some [].
Proof. repeat split; reflexivity. Qed.
