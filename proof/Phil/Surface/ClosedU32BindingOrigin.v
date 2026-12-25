From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Phil.Core Require Import Scalar.
From Phil.Systems Require Import Scalar.
From Phil.LLVM Require Import Scalar.
Import ListNotations.

(* #2077 / N1-A: lexical portion of Compiler.lowerClosedUInt and
   reconstructClosedUInt after inspectStatements/inspectExpr. Names are
   normalized injectively to nat (the Systems root for a definition is
   sourceScalarValueId name). The statement ordinal and binder-token start
   model uintBinderId; the RHS identity is determined by the ordinal.
   Alias means an immediate name reference, possibly transparently grouped.
   A non-alias RHS value has ALREADY passed contextual literal / plain U32
   arithmetic checks. No parser, Text encoding, Haskell traversal, or
   LLVM/native execution correspondence is asserted here. *)

Record U32Binding := mkU32Binding {
  u32Name : nat;
  u32Ordinal : nat;
  u32TokenStart : nat;
  u32Root : ValueId;
  u32Value : nat;
  u32Direct : option (nat * nat)
}.

Definition u32BinderSite b := (u32Ordinal b, u32TokenStart b).
Definition u32Literal b := ScalarUIntLiteral 32 (u32Value b).

Fixpoint u32Lookup (name : nat) (env : list U32Binding) : option U32Binding :=
  match env with
  | [] => None
  | b :: rest => if Nat.eqb name (u32Name b) then Some b else u32Lookup name rest
  end.

Definition u32Definition (env : list U32Binding) name token value :=
  mkU32Binding name (length env) token name value None.

Definition u32Alias (env : list U32Binding) name token prior :=
  mkU32Binding name (length env) token (u32Root prior) (u32Value prior)
    (Some (u32BinderSite prior)).

(* Newest-first environment, admitted only after the actual duplicate check
   and RHS evaluation against the preceding environment. No name shadowing,
   no forward lookup, and no new scalar definition for an alias. *)
Inductive U32Prefix : list U32Binding -> Prop :=
| u32_prefix_empty : U32Prefix []
| u32_prefix_definition env name token value :
    U32Prefix env ->
    u32Lookup name env = None ->
    ScalarLiteralValid (ScalarUIntLiteral 32 value) ->
    U32Prefix (u32Definition env name token value :: env)
| u32_prefix_alias env name token referenced prior :
    U32Prefix env ->
    u32Lookup name env = None ->
    u32Lookup referenced env = Some prior ->
    U32Prefix (u32Alias env name token prior :: env).

Lemma u32_lookup_sound env name b :
  u32Lookup name env = Some b -> In b env /\ u32Name b = name.
Proof.
  induction env as [|x xs IH]; simpl; [discriminate|].
  destruct (Nat.eqb name (u32Name x)) eqn:Heq.
  - intros H. inversion H; subst. apply Nat.eqb_eq in Heq. auto.
  - intros H. apply IH in H. destruct H. auto.
Qed.

Lemma u32_lookup_extend_fresh env b name prior :
  u32Lookup (u32Name b) env = None ->
  u32Lookup name env = Some prior ->
  u32Lookup name (b :: env) = Some prior.
Proof.
  intros Hfresh Hprior. simpl.
  destruct (Nat.eqb name (u32Name b)) eqn:Heq; [|exact Hprior].
  apply Nat.eqb_eq in Heq. subst name. congruence.
Qed.

Theorem u32_prefix_lookup_exact env :
  U32Prefix env -> forall b, In b env -> u32Lookup (u32Name b) env = Some b.
Proof.
  intros Hprefix.
  induction Hprefix as [|env name token value Hp IH Hfresh Hvalid
                         |env name token referenced prior Hp IH Hfresh Href].
  - intros b [].
  - intros b [<-|Hin].
    + simpl. now rewrite Nat.eqb_refl.
    + apply u32_lookup_extend_fresh; [exact Hfresh|now apply IH].
  - intros b [<-|Hin].
    + simpl. now rewrite Nat.eqb_refl.
    + apply u32_lookup_extend_fresh; [exact Hfresh|now apply IH].
Qed.

Theorem u32_prefix_ordinal_bound env :
  U32Prefix env -> forall b, In b env -> u32Ordinal b < length env.
Proof.
  intros Hprefix.
  induction Hprefix as [|env name token value Hp IH Hfresh Hvalid
                         |env name token referenced prior Hp IH Hfresh Href].
  - intros b [].
  - intros b [<-|Hin]; simpl; [lia|specialize (IH b Hin); lia].
  - intros b [<-|Hin]; simpl; [lia|specialize (IH b Hin); lia].
Qed.

Theorem u32_prefix_ordinal_unique env :
  U32Prefix env -> forall l r, In l env -> In r env ->
  u32Ordinal l = u32Ordinal r -> l = r.
Proof.
  intros Hprefix.
  induction Hprefix as [|env name token value Hp IH Hfresh Hvalid
                         |env name token referenced prior Hp IH Hfresh Href].
  - intros l r [].
  - intros l r [<-|Hl] [<-|Hr] Heq; try reflexivity.
    + pose proof (u32_prefix_ordinal_bound env Hp r Hr). simpl in Heq. lia.
    + pose proof (u32_prefix_ordinal_bound env Hp l Hl). simpl in Heq. lia.
    + now apply IH.
  - intros l r [<-|Hl] [<-|Hr] Heq; try reflexivity.
    + pose proof (u32_prefix_ordinal_bound env Hp r Hr). simpl in Heq. lia.
    + pose proof (u32_prefix_ordinal_bound env Hp l Hl). simpl in Heq. lia.
    + now apply IH.
Qed.

Theorem u32_prefix_literal_valid env :
  U32Prefix env -> forall b, In b env -> ScalarLiteralValid (u32Literal b).
Proof.
  intros Hprefix.
  induction Hprefix as [|env name token value Hp IH Hfresh Hvalid
                         |env name token referenced prior Hp IH Hfresh Href].
  - intros b [].
  - intros b [<-|Hin]; [exact Hvalid|now apply IH].
  - intros b [<-|Hin]; [|now apply IH].
    apply u32_lookup_sound in Href. destruct Href as [Hin _].
    exact (IH prior Hin).
Qed.

(* For every binder, the exact root denotes an actual earlier-or-self
   definition with exactly the same literal. Equal payloads do not license
   a different root. The defining binder is looked up by identity, not value. *)
Definition U32Origin env b origin : Prop :=
  u32Lookup (u32Root b) env = Some origin /\
  u32Direct origin = None /\
  u32Root origin = u32Root b /\
  u32Value origin = u32Value b /\
  u32Ordinal origin <= u32Ordinal b.

Theorem u32_prefix_root_origin env :
  U32Prefix env -> forall b, In b env -> exists origin, U32Origin env b origin.
Proof.
  intros Hprefix.
  induction Hprefix as [|env name token value Hp IH Hfresh Hvalid
                         |env name token referenced prior Hp IH Hfresh Href].
  - intros b [].
  - intros b [<-|Hin].
    + exists (u32Definition env name token value).
      unfold U32Origin. simpl. rewrite Nat.eqb_refl. repeat split; lia.
    + destruct (IH b Hin) as [origin [Hlookup Hrest]].
      exists origin. split; [|exact Hrest].
      apply u32_lookup_extend_fresh; assumption.
  - intros b [<-|Hin].
    + pose proof (u32_lookup_sound env referenced prior Href) as [Hprior _].
      destruct (IH prior Hprior) as [origin [Hlookup [Hdirect [Hroot [Hvalue Horder]]]]].
      exists origin. unfold U32Origin.
      split.
      * apply u32_lookup_extend_fresh; assumption.
      * repeat split; simpl; try assumption.
        pose proof (u32_prefix_ordinal_bound env Hp prior Hprior). lia.
    + destruct (IH b Hin) as [origin [Hlookup Hrest]].
      exists origin. split; [|exact Hrest].
      apply u32_lookup_extend_fresh; assumption.
Qed.

Theorem u32_origin_unique env b l r :
  U32Origin env b l -> U32Origin env b r -> l = r.
Proof. intros [Hl _] [Hr _]. congruence. Qed.

(* An alias retains its immediate lexical binder and its ultimate scalar
   definition, which need not be the same binder. In particular it cannot
   turn into a newly emitted literal even if another literal has equal bits. *)
Theorem u32_alias_exact_earlier_origin env name token ref prior :
  U32Prefix env -> u32Lookup name env = None ->
  u32Lookup ref env = Some prior ->
  let b := u32Alias env name token prior in
  u32Direct b = Some (u32BinderSite prior) /\
  u32Ordinal prior < u32Ordinal b /\
  u32Root b <> u32Name b /\
  exists origin, U32Origin env prior origin /\
    U32Origin (b :: env) b origin /\
    u32Ordinal origin < u32Ordinal b.
Proof.
  intros Hp Hfresh Href b.
  pose proof (u32_lookup_sound env ref prior Href) as [Hprior _].
  pose proof (u32_prefix_ordinal_bound env Hp prior Hprior) as Hbefore.
  destruct (u32_prefix_root_origin env Hp prior Hprior)
    as [origin Horigin].
  destruct Horigin as [Hlookup [Hdirect [Hroot [Hvalue Hord]]]].
  split; [reflexivity|]. split; [exact Hbefore|].
  split.
  - unfold b, u32Alias. simpl. intros Heq. rewrite Heq in Hlookup. congruence.
  - exists origin. split.
    + repeat split; assumption.
    + split.
      * unfold U32Origin. split.
        -- apply u32_lookup_extend_fresh; assumption.
        -- repeat split; simpl; try assumption.
           unfold b, u32Alias. simpl. lia.
      * unfold b, u32Alias. simpl. lia.
Qed.

(* The immediate reference stays identifiable after any number of later
   lets. A transitive root lookup alone would lose this information for a
   chain of references, so separately recover the unique earlier binder. *)
Definition U32ImmediateParent (b : U32Binding) (site : nat * nat)
    (prior : U32Binding) : Prop :=
  u32BinderSite prior = site /\
  u32Ordinal prior < u32Ordinal b /\
  u32Root prior = u32Root b /\
  u32Value prior = u32Value b.

Lemma u32_prefix_immediate_parent_exists env :
  U32Prefix env -> forall b site,
    In b env -> u32Direct b = Some site ->
    exists prior, In prior env /\ U32ImmediateParent b site prior.
Proof.
  intros Hp.
  induction Hp as [|env name token value Hp IH Hfresh Hvalid
                   |env name token referenced prior Hp IH Hfresh Href].
  - intros b site [].
  - intros b site [<-|Hin] Hdirect; [discriminate|].
    destruct (IH b site Hin Hdirect) as [parent [Hparent Hfacts]].
    exists parent. split; [now right|exact Hfacts].
  - intros b site [<-|Hin] Hdirect.
    + pose proof (u32_lookup_sound env referenced prior Href) as [Hprior _].
      exists prior. split; [now right|].
      unfold U32ImmediateParent. simpl in Hdirect. inversion Hdirect.
      repeat split; try reflexivity.
      exact (u32_prefix_ordinal_bound env Hp prior Hprior).
    + destruct (IH b site Hin Hdirect) as [parent [Hparent Hfacts]].
      exists parent. split; [now right|exact Hfacts].
Qed.

Theorem u32_prefix_immediate_parent_unique env b site :
  U32Prefix env -> In b env -> u32Direct b = Some site ->
  exists prior, In prior env /\ U32ImmediateParent b site prior /\
    forall other, In other env -> u32BinderSite other = site -> other = prior.
Proof.
  intros Hp Hin Hdirect.
  destruct (u32_prefix_immediate_parent_exists env Hp b site Hin Hdirect)
    as [prior [Hprior Hfacts]].
  exists prior. split; [exact Hprior|]. split; [exact Hfacts|].
  intros other Hother Hsite.
  apply (u32_prefix_ordinal_unique env Hp other prior Hother Hprior).
  destruct Hfacts as [HpriorSite _].
  unfold u32BinderSite in Hsite, HpriorSite.
  rewrite <- HpriorSite in Hsite. now inversion Hsite.
Qed.

(* Only definitions are emitted as Systems literals. This is the normalized
   ValueId lookup of Compiler.uintDefinition / reconstructBody, not a second
   scalar verifier. *)
Definition u32EmittedLiteral env root : option ScalarLiteral :=
  match u32Lookup root env with
  | Some b =>
      match u32Direct b with
      | None => Some (u32Literal b)
      | Some _ => None
      end
  | None => None
  end.

Theorem u32_alias_has_no_own_emitted_literal env b site :
  U32Prefix env -> In b env -> u32Direct b = Some site ->
  u32EmittedLiteral env (u32Name b) = None.
Proof.
  intros Hp Hin Hdirect.
  unfold u32EmittedLiteral.
  now rewrite (u32_prefix_lookup_exact env Hp b Hin), Hdirect.
Qed.

Definition u32ReturnProjection env (b : U32Binding) : SystemsScalarModel :=
  mkSystemsScalarModel
    (u32EmittedLiteral env)
    (fun root => option_map scalarLiteralType (u32EmittedLiteral env root))
    (fun site => if Nat.eqb site 0 then Some (u32Root b) else None).

Theorem u32_prefix_emitted_origin env b :
  U32Prefix env -> In b env ->
  u32EmittedLiteral env (u32Root b) = Some (u32Literal b).
Proof.
  intros Hp Hin.
  destruct (u32_prefix_root_origin env Hp b Hin)
    as [origin [Hlookup [Hdirect [_ [Hvalue _]]]]].
  unfold u32EmittedLiteral. rewrite Hlookup, Hdirect.
  unfold u32Literal. now rewrite Hvalue.
Qed.

Theorem u32_return_projection_verified env b :
  U32Prefix env -> In b env ->
  SystemsScalarVerificationSuccess (u32ReturnProjection env b).
Proof.
  intros Hp Hin. unfold SystemsScalarVerificationSuccess.
  split.
  - intros root literal Hlit. simpl in Hlit |- *.
    split.
    + unfold u32EmittedLiteral in Hlit.
      destruct (u32Lookup root env) as [entry|] eqn:Hlookup; [|discriminate].
      destruct (u32Direct entry); [discriminate|].
      inversion Hlit; subst.
      apply u32_lookup_sound in Hlookup. destruct Hlookup as [Hentry _].
      exact (u32_prefix_literal_valid env Hp entry Hentry).
    + now rewrite Hlit.
  - split.
    + intros site root Hreturn. simpl in Hreturn |- *.
      destruct (Nat.eqb site 0); [|discriminate].
      inversion Hreturn; subst root.
      exists (ScalarUIntType 32).
      now rewrite (u32_prefix_emitted_origin env b Hp Hin).
    + intros ls rs lv rv lt rt Hl Hr Hlt Hrt.
      simpl in Hl, Hr, Hlt, Hrt.
      destruct (Nat.eqb ls 0); [|discriminate].
      destruct (Nat.eqb rs 0); [|discriminate].
      inversion Hl; inversion Hr; subst. congruence.
Qed.

(* Compose with the existing ordinary LLVM projection theorem. An accepted
   target must return the actual root, not merely a different scalar with
   the same 32-bit value. *)
Theorem u32_return_origin_preserved env b target :
  U32Prefix env -> In b env ->
  llvmScalarSource target = u32ReturnProjection env b ->
  LLVMScalarPreservationSuccess target ->
  llvmTargetLiteralAt target (u32Root b) = Some (u32Literal b) /\
  llvmTargetReturnValue target 0 = Some (u32Root b) /\
  llvmTargetReturnType target 0 = Some (ScalarUIntType 32).
Proof.
  intros Hp Hin Hsource Hverified.
  pose proof (u32_prefix_emitted_origin env b Hp Hin) as Hlit.
  split.
  - apply (verified_llvm_scalar_literal_preserves_name_type_and_value
      target (u32Root b) (u32Literal b) Hverified).
    now rewrite Hsource.
  - apply (verified_llvm_scalar_return_preserves_identity_and_type
      target 0 (u32Root b) (ScalarUIntType 32) Hverified).
    + now rewrite Hsource.
    + rewrite Hsource. simpl. now rewrite Hlit.
Qed.

Corollary u32_return_equal_bits_wrong_root_rejected env b target other :
  U32Prefix env -> In b env ->
  llvmScalarSource target = u32ReturnProjection env b ->
  other <> u32Root b ->
  llvmTargetReturnValue target 0 = Some other ->
  ~ LLVMScalarPreservationSuccess target.
Proof.
  intros Hp Hin Hsource Hother Hreturn Hverified.
  pose proof (u32_return_origin_preserved env b target Hp Hin Hsource Hverified)
    as [_ [Hexact _]].
  congruence.
Qed.

(* A two-hop alias is a particularly important discrimination: two roots
   deliberately contain the same bits, while distinct direct binder sites
   and the ultimate root must remain distinguishable. Small lookup examples
   exercise the computational representation without reducing 2^32 in nat. *)
Local Definition exampleA := u32Definition [] 10 5 7.
Local Definition exampleB := u32Definition [exampleA] 11 8 7.
Local Definition exampleC := u32Alias [exampleB; exampleA] 12 11 exampleA.
Local Definition exampleD :=
  u32Alias [exampleC; exampleB; exampleA] 13 14 exampleC.
Local Definition aliasExample := [exampleD; exampleC; exampleB; exampleA].

Example u32_two_hop_alias_distinguishes_immediate_from_root :
  u32Direct exampleD = Some (u32BinderSite exampleC) /\
  u32Root exampleD = u32Name exampleA /\
  u32BinderSite exampleC <> u32BinderSite exampleA /\
  u32Root exampleD <> u32Root exampleB /\
  u32Value exampleD = u32Value exampleB.
Proof. repeat split; discriminate. Qed.

Example u32_two_hop_alias_projection :
  u32EmittedLiteral aliasExample (u32Name exampleD) = None /\
  u32EmittedLiteral aliasExample (u32Name exampleC) = None /\
  u32EmittedLiteral aliasExample (u32Name exampleB) = Some (ScalarUIntLiteral 32 7) /\
  u32EmittedLiteral aliasExample (u32Root exampleD) = Some (ScalarUIntLiteral 32 7) /\
  systemsReturnValue (u32ReturnProjection aliasExample exampleD) 0 = Some 10.
Proof. repeat split; reflexivity. Qed.

Local Lemma u32_example_small_valid : ScalarLiteralValid (ScalarUIntLiteral 32 7).
Proof.
  change (0 < 32 /\ 7 < 2 ^ 32).
  split; [lia|].
  apply (Nat.lt_trans 7 32 (2 ^ 32)); [lia|].
  apply Nat.pow_gt_lin_r. lia.
Qed.

Example u32_two_hop_alias_admitted_prefix : U32Prefix aliasExample.
Proof.
  unfold aliasExample, exampleD.
  eapply u32_prefix_alias with (referenced := 12).
  - unfold exampleC. eapply u32_prefix_alias with (referenced := 10).
    + unfold exampleB. apply u32_prefix_definition.
      * unfold exampleA. apply u32_prefix_definition.
        -- constructor.
        -- reflexivity.
        -- exact u32_example_small_valid.
      * reflexivity.
      * exact u32_example_small_valid.
    + reflexivity.
    + reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Example u32_two_hop_alias_return_wrong_equal_value_root target :
  llvmScalarSource target = u32ReturnProjection aliasExample exampleD ->
  llvmTargetReturnValue target 0 = Some 11 ->
  ~ LLVMScalarPreservationSuccess target.
Proof.
  intros Hsource Hreturn.
  eapply (u32_return_equal_bits_wrong_root_rejected aliasExample exampleD target 11).
  - exact u32_two_hop_alias_admitted_prefix.
  - now left.
  - exact Hsource.
  - discriminate.
  - exact Hreturn.
Qed.
