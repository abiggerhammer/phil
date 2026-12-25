From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Phil.Surface Require Import
  GrammarAstSourceSpine
  GrammarAstSourceHeader
  GrammarAstGenericKindTypeSpine
  GrammarAstGenericParamKindTypeSpine
  GrammarParserProductionKernel
  GrammarDerivationOracle.

Import ListNotations.
Open Scope string_scope.

(* Finite production-carrier correspondence only. The Haskell boundary
   projects the actual returned source AST, not an AST reconstructed from
   these tokens. A failed structural projection is PilotInvalid. *)
Inductive PilotKind : Type :=
| PilotType | PilotNat | PilotSession | PilotMessage | PilotEffects.

Inductive PilotCarrier : Type :=
| PilotInvalid
| PilotAlias (alias_name binder_name : string) (kind : PilotKind)
    (unit_target : bool).

Definition pilot_kind_literal (kind : PilotKind) : string :=
  match kind with
  | PilotType => "Type"
  | PilotNat => "Nat"
  | PilotSession => "Session"
  | PilotMessage => "Message"
  | PilotEffects => "Effects"
  end.

Definition pilot_kind_spine (kind : PilotKind)
  : Phase1SurfaceGenericKindTypeSpine :=
  match kind with
  | PilotType => Phase1GenericTypeKind
  | PilotNat => Phase1GenericNatKind
  | PilotSession => Phase1GenericSessionKind
  | PilotMessage => Phase1GenericMessageKind
  | PilotEffects => Phase1GenericEffectsKind
  end.

Definition pilot_tokens (kind : PilotKind) : list ConcreteToken :=
  [ TLiteral "type"; TLexical "IDENTIFIER" "Probe"; TLiteral "[";
    TLexical "IDENTIFIER" "K"; TLiteral ":"; TLiteral (pilot_kind_literal kind);
    TLiteral "]"; TLiteral "="; TLiteral "Unit"; TLiteral ";" ].

Definition pilot_params (kind : PilotKind) : Phase1SurfaceGenericParamsKindTypeSpine :=
  {| phase1_generic_params_kind_type_spine_first :=
       {| phase1_generic_param_kind_type_spine_name := "K";
          phase1_generic_param_kind_type_spine_kind := pilot_kind_spine kind |};
     phase1_generic_params_kind_type_spine_rest := [] |}.

Definition pilot_top_level (kind : PilotKind) : ParseTree :=
  PTNonterminal "top_level_decl"
    (PTSequence
      [ PTRepetition [];
        PTNonterminal "declaration"
          (PTAlternative 2
            (PTNonterminal "type_alias_decl"
              (PTSequence
                [ PTLiteral "type"; phase1_surface_identifier_tree "Probe";
                  PTOptionalSome
                    (phase1_surface_generic_params_kind_type_spine_tree
                      (pilot_params kind));
                  PTOptionalNone; PTLiteral "=";
                  PTNonterminal "type_expression"
                    (PTAlternative 0
                      (PTNonterminal "nonreference_type_expression"
                        (PTAlternative 0 (PTLiteral "Unit"))));
                  PTLiteral ";" ]))) ]).

Definition pilot_spine (kind : PilotKind) : Phase1SurfaceSourceSpine :=
  {| phase1_source_spine_module := None;
     phase1_source_spine_imports := [];
     phase1_source_spine_top_levels := [pilot_top_level kind] |}.

Definition pilot_tree (kind : PilotKind) : ParseTree :=
  phase1_surface_source_spine_tree (pilot_spine kind).

Definition pilot_token_eqb (x y : ConcreteToken) : bool :=
  match x, y with
  | TLiteral a, TLiteral b => String.eqb a b
  | TLexical a b, TLexical c d => andb (String.eqb a c) (String.eqb b d)
  | _, _ => false
  end.

Lemma pilot_token_eqb_sound : forall x y, pilot_token_eqb x y = true -> x = y.
Proof.
  intros [a | a b] [c | c d]; cbn [pilot_token_eqb]; intro H;
    try discriminate H.
  - apply String.eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply String.eqb_eq in H1. apply String.eqb_eq in H2.
    subst. reflexivity.
Qed.

Fixpoint pilot_tokens_eqb (xs ys : list ConcreteToken) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: rest, y :: rest' =>
      andb (pilot_token_eqb x y) (pilot_tokens_eqb rest rest')
  | _, _ => false
  end.

Lemma pilot_tokens_eqb_sound :
  forall xs ys, pilot_tokens_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H;
    cbn [pilot_tokens_eqb] in H; try discriminate H.
  - reflexivity.
  - apply andb_true_iff in H as [Hhead Htail].
    apply pilot_token_eqb_sound in Hhead. apply IH in Htail.
    subst. reflexivity.
Qed.

Definition pilot_check (tokens : list ConcreteToken) (carrier : PilotCarrier) : bool :=
  match carrier with
  | PilotInvalid => false
  | PilotAlias alias binder kind target =>
      andb (String.eqb alias "Probe")
        (andb (String.eqb binder "K")
          (andb target (pilot_tokens_eqb tokens (pilot_tokens kind))))
  end.

(* Independent equality relation: exact source token classes and payloads,
   exact complete tree, and the complete selected AST carrier. *)
Definition pilot_relate (tokens : list ConcreteToken)
  (carrier : PilotCarrier) (tree : ParseTree) : Prop :=
  exists kind,
    carrier = PilotAlias "Probe" "K" kind true /\
    tokens = pilot_tokens kind /\ tree = pilot_tree kind.

(* Finite witnesses for the actual certified reference recognizer, not
   a second grammar or a proof supplied by the production caller. *)
Lemma pilot_reference_exact : forall kind,
  phase1_surface_reference_parse (pilot_tokens kind) =
    Some ([], ResultTree (pilot_tree kind)).
Proof. destruct kind; vm_compute; reflexivity. Qed.

Lemma pilot_reference_spine_exact : forall kind,
  phase1_surface_reference_source_spine (pilot_tokens kind) =
    Some (pilot_spine kind).
Proof.
  intro kind. unfold phase1_surface_reference_source_spine.
  rewrite pilot_reference_exact. reflexivity.
Qed.

Lemma pilot_complete_derivation : forall kind,
  Phase1CompleteDerivation (pilot_tokens kind) (pilot_tree kind).
Proof.
  intro kind.
  destruct (phase1_surface_reference_source_spine_sound
    (pilot_tokens kind) (pilot_spine kind) (pilot_reference_spine_exact kind))
    as [tree [_ [Heq Hderive]]].
  unfold pilot_tree. rewrite Heq. exact Hderive.
Qed.

Lemma pilot_params_exact : forall kind,
  phase1_surface_normalize_generic_params_kind_type_tree
    (phase1_surface_generic_params_kind_type_spine_tree (pilot_params kind))
    = Some (pilot_params kind).
Proof. destruct kind; reflexivity. Qed.

Theorem pilot_check_sound : forall tokens carrier,
  pilot_check tokens carrier = true ->
  exists tree,
    phase1_surface_reference_parse tokens = Some ([], ResultTree tree) /\
    Phase1CompleteDerivation tokens tree /\
    pilot_relate tokens carrier tree.
Proof.
  intros tokens [|alias binder kind target] H;
    cbn [pilot_check] in H; try discriminate H.
  apply andb_true_iff in H as [Ha H].
  apply andb_true_iff in H as [Hb H].
  apply andb_true_iff in H as [Ht Htokens].
  apply String.eqb_eq in Ha. apply String.eqb_eq in Hb.
  apply pilot_tokens_eqb_sound in Htokens.
  subst alias. subst binder. subst target. subst tokens.
  exists (pilot_tree kind). split.
  - apply pilot_reference_exact.
  - split.
    + apply pilot_complete_derivation.
    + exists kind. repeat split; reflexivity.
Qed.

Theorem pilot_checked_source_spine : forall tokens carrier,
  pilot_check tokens carrier = true ->
  exists tree spine,
    Phase1CompleteDerivation tokens tree /\
    pilot_relate tokens carrier tree /\
    phase1_surface_normalize_source_spine tree = Some spine /\
    phase1_surface_source_spine_tree spine = tree.
Proof.
  intros tokens carrier H.
  destruct (pilot_check_sound tokens carrier H) as [tree [_ [Hd Hr]]].
  destruct (phase1_surface_normalize_source_spine_total tokens tree Hd)
    as [spine [Hnormalize Herase]].
  exists tree, spine. repeat split; assumption.
Qed.

Example pilot_five_positives : forall kind,
  pilot_check (pilot_tokens kind) (PilotAlias "Probe" "K" kind true) = true.
Proof. destruct kind; reflexivity. Qed.

Example pilot_twenty_unequal_pairs : forall kind other,
  kind <> other ->
  pilot_check (pilot_tokens kind) (PilotAlias "Probe" "K" other true) = false.
Proof.
  destruct kind, other; intro H; try reflexivity;
    exfalso; apply H; reflexivity.
Qed.

Example pilot_invalid_carrier_refuses : forall tokens,
  pilot_check tokens PilotInvalid = false.
Proof. reflexivity. Qed.

Example pilot_wrong_fields_refuse :
  pilot_check (pilot_tokens PilotType) (PilotAlias "Other" "K" PilotType true) = false /\
  pilot_check (pilot_tokens PilotType) (PilotAlias "Probe" "J" PilotType true) = false /\
  pilot_check (pilot_tokens PilotType) (PilotAlias "Probe" "K" PilotType false) = false /\
  pilot_check (TLiteral "type" :: TLiteral "Probe" :: skipn 2 (pilot_tokens PilotType))
    (PilotAlias "Probe" "K" PilotType true) = false.
Proof. repeat split; reflexivity. Qed.
