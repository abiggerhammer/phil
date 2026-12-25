From Stdlib Require Import
  Strings.String Strings.Ascii Lists.List Bool.Bool Arith.PeanoNat Lia
  Init.Decimal Numbers.DecimalNat Numbers.DecimalString.
From Phil.Core Require Import Scalar.
From Phil.Systems Require Import Scalar.
From Phil.LLVM Require Import Scalar.

Import ListNotations.
Open Scope string_scope.

(* #2077 N1-A. Unlike the opaque nat identities of PHIL-LLVM-SCALAR-001,
   this layer models the concrete source identity spelling in
   Compiler.sourceScalarValueId / encodeSourceIdentifierComponent and the
   ASCII restriction of LLVM.IR.symbol. Inputs are sequences of mathematical
   Unicode code-point numbers (Haskell ord); output is an ASCII byte string.
   The proof works for all naturals, hence also for the admitted identifier
   subset. The Text/Char-to-code-point bridge, lexer admissibility, and the
   concrete Haskell functions' execution are not proved here. *)

Definition u32AsciiAlnum (n : nat) : bool :=
  ((Nat.leb 65 n) && (Nat.leb n 90)) || ((Nat.leb 97 n) && (Nat.leb n 122)) ||
  ((Nat.leb 48 n) && (Nat.leb n 57)).

Definition u32NameDecimal n :=
  DecimalString.NilEmpty.string_of_uint (Nat.to_uint n).

Definition u32ReadDecimal s :=
  option_map Nat.of_uint (DecimalString.NilEmpty.uint_of_string s).

Lemma u32_read_decimal n : u32ReadDecimal (u32NameDecimal n) = Some n.
Proof.
  unfold u32ReadDecimal, u32NameDecimal.
  rewrite DecimalString.NilEmpty.usu. simpl.
  now rewrite DecimalNat.Unsigned.of_to.
Qed.

Definition u32EncodeCharacter n :=
  if u32AsciiAlnum n then String (ascii_of_nat n) EmptyString
  else if Nat.eqb n 95 then "__" else "_u" ++ u32NameDecimal n ++ "_".

Fixpoint u32NameComponent (name : list nat) : string :=
  match name with
  | [] => EmptyString
  | c :: rest => u32EncodeCharacter c ++ u32NameComponent rest
  end.

(* A left inverse for a single encoded character, returning the untouched
   suffix. Decimal escapes cannot consume any part of the next character. *)
Fixpoint u32SplitUnderscore (s : string) : option (string * string) :=
  match s with
  | EmptyString => None
  | String c rest =>
      if Ascii.eqb c "_"%char then Some (EmptyString, rest)
      else
        match u32SplitUnderscore rest with
        | None => None
        | Some (digits, suffix) => Some (String c digits, suffix)
        end
  end.

Definition u32ReadCharacter (s : string) : option (nat * string) :=
  match s with
  | EmptyString => None
  | String c rest =>
      if Ascii.eqb c "_"%char then
        match rest with
        | String marker suffix =>
            if Ascii.eqb marker "_"%char then Some (95, suffix)
            else if Ascii.eqb marker "u"%char then
              match u32SplitUnderscore suffix with
              | Some (digits, tail) =>
                  option_map (fun n => (n, tail)) (u32ReadDecimal digits)
              | None => None
              end
            else None
        | _ => None
        end
      else if u32AsciiAlnum (nat_of_ascii c)
           then Some (nat_of_ascii c, rest)
           else None
  end.

Lemma u32_split_decimal d suffix :
  u32SplitUnderscore
    (DecimalString.NilEmpty.string_of_uint d ++ String "_"%char suffix) =
  Some (DecimalString.NilEmpty.string_of_uint d, suffix).
Proof. induction d; simpl; now rewrite ?IHd. Qed.

Lemma u32_alnum_bounds n :
  u32AsciiAlnum n = true -> n < 256 /\ n <> 95.
Proof.
  unfold u32AsciiAlnum.
  repeat rewrite Bool.orb_true_iff.
  repeat rewrite Bool.andb_true_iff.
  repeat rewrite Nat.leb_le. lia.
Qed.

Lemma u32_append_assoc a b c :
  (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a; simpl; [reflexivity|now rewrite IHa]. Qed.

Lemma u32_read_encoded_character n suffix :
  u32ReadCharacter (u32EncodeCharacter n ++ suffix) = Some (n, suffix).
Proof.
  unfold u32EncodeCharacter.
  destruct (u32AsciiAlnum n) eqn:Halnum.
  - destruct (u32_alnum_bounds n Halnum) as [Hbound Hnot].
    assert (Hnat : nat_of_ascii (ascii_of_nat n) = n)
      by (apply nat_ascii_embedding; exact Hbound).
    assert (Hunderscore : Ascii.eqb (ascii_of_nat n) "_"%char = false).
    { apply Ascii.eqb_neq. intro H. rewrite H in Hnat. simpl in Hnat.
      apply Hnot. symmetry. exact Hnat. }
    cbn [String.append u32ReadCharacter].
    now rewrite Hunderscore, Hnat, Halnum.
  - destruct (Nat.eqb n 95) eqn:Hunderscore.
    + apply Nat.eqb_eq in Hunderscore. subst n. reflexivity.
    + change
        (match u32SplitUnderscore ((u32NameDecimal n ++ "_") ++ suffix) with
         | Some (digits, tail) =>
             option_map (fun v => (v, tail)) (u32ReadDecimal digits)
         | None => None
         end = Some (n, suffix)).
      rewrite u32_append_assoc.
      change (match u32SplitUnderscore (DecimalString.NilEmpty.string_of_uint (Nat.to_uint n) ++ String "_"%char suffix) with
              | Some (digits, tail) => option_map (fun v => (v, tail)) (u32ReadDecimal digits)
              | None => None end = Some (n, suffix)).
      rewrite u32_split_decimal.
      change (option_map (fun v => (v, suffix)) (u32ReadDecimal (u32NameDecimal n)) = Some (n, suffix)).
      now rewrite u32_read_decimal.
Qed.

Theorem u32_name_component_injective left right :
  u32NameComponent left = u32NameComponent right -> left = right.
Proof.
  revert right.
  induction left as [|c rest IH]; intros [|d tail] H; try reflexivity.
  - pose proof (u32_read_encoded_character d (u32NameComponent tail)) as E.
    change (EmptyString = u32EncodeCharacter d ++ u32NameComponent tail) in H.
    rewrite <- H in E. discriminate.
  - pose proof (u32_read_encoded_character c (u32NameComponent rest)) as E.
    change (u32EncodeCharacter c ++ u32NameComponent rest = EmptyString) in H.
    rewrite H in E. discriminate.
  - change (u32EncodeCharacter c ++ u32NameComponent rest =
            u32EncodeCharacter d ++ u32NameComponent tail) in H.
    apply (f_equal u32ReadCharacter) in H.
    repeat rewrite u32_read_encoded_character in H.
    injection H as Hc Htail. subst d. f_equal. now apply IH.
Qed.

(* LLVM.IR.symbol maps nonalphanumerics to underscore. Since the component
   uses only ASCII letters/digits/underscore, this map fixes it pointwise.
   The fixed source prefix, return ID and single closed-main block label
   are all nonempty, so the renderer's empty-name fallback is unreachable. *)
Definition u32LegalCharacter (c : ascii) : Prop :=
  u32AsciiAlnum (nat_of_ascii c) = true \/ c = "_"%char.

Fixpoint u32LegalBody (s : string) : Prop :=
  match s with
  | EmptyString => True
  | String c rest => u32LegalCharacter c /\ u32LegalBody rest
  end.

Fixpoint u32SymbolMap (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c rest =>
      String (if u32AsciiAlnum (nat_of_ascii c) then c else "_"%char)
        (u32SymbolMap rest)
  end.

Definition u32RenderSymbol s :=
  match u32SymbolMap s with
  | EmptyString => "unnamed"
  | mapped => mapped
  end.

Lemma u32_legal_append left right :
  u32LegalBody left -> u32LegalBody right -> u32LegalBody (left ++ right).
Proof. induction left; simpl; intros; intuition. Qed.

Lemma u32_decimal_legal d :
  u32LegalBody (DecimalString.NilEmpty.string_of_uint d).
Proof.
  induction d; simpl; try exact I.
  all:
    split; [left; reflexivity | assumption].
Qed.

Lemma u32_character_legal n : u32LegalBody (u32EncodeCharacter n).
Proof.
  unfold u32EncodeCharacter.
  destruct (u32AsciiAlnum n) eqn:Halnum.
  - destruct (u32_alnum_bounds n Halnum) as [Hbound _].
    simpl. split; [left|exact I].
    now rewrite nat_ascii_embedding.
  - destruct (Nat.eqb n 95).
    + simpl. repeat split; try (right; reflexivity); exact I.
    + apply u32_legal_append.
      * simpl. repeat split; try (right; reflexivity);
          try (left; reflexivity); exact I.
      * apply u32_legal_append.
        -- apply u32_decimal_legal.
        -- simpl. split; [right; reflexivity|exact I].
Qed.

Lemma u32_name_component_legal name : u32LegalBody (u32NameComponent name).
Proof.
  induction name; simpl; [exact I|].
  apply u32_legal_append; [apply u32_character_legal|exact IHname].
Qed.

Lemma u32_symbol_map_append a b :
  u32SymbolMap (a ++ b) = u32SymbolMap a ++ u32SymbolMap b.
Proof. induction a; simpl; [reflexivity|now rewrite IHa]. Qed.

Lemma u32_symbol_map_legal s : u32LegalBody s -> u32SymbolMap s = s.
Proof.
  induction s as [|c rest IH]; simpl; [reflexivity|].
  intros [[Halnum|Hunderscore] Hrest].
  - now rewrite Halnum, IH.
  - subst c. now rewrite IH.
Qed.

Inductive U32RenderedIdentity :=
| U32SourceIdentity (name : list nat)
| U32SyntheticReturn
| U32EntryBlock.

Definition u32ExactIdentity id :=
  match id with
  | U32SourceIdentity name => "source.value." ++ u32NameComponent name
  | U32SyntheticReturn => "synthetic.return.value.0"
  | U32EntryBlock => "block.entry"
  end.

Definition u32RenderedIdentity id := u32RenderSymbol (u32ExactIdentity id).

Theorem u32_rendered_source_exact name :
  u32RenderedIdentity (U32SourceIdentity name) =
  "source_value_" ++ u32NameComponent name.
Proof.
  unfold u32RenderedIdentity, u32RenderSymbol, u32ExactIdentity.
  rewrite u32_symbol_map_append, (u32_symbol_map_legal (u32NameComponent name))
    by apply u32_name_component_legal.
  reflexivity.
Qed.

Lemma u32_prefix_cancel prefix left right :
  prefix ++ left = prefix ++ right -> left = right.
Proof. induction prefix; simpl; intros H; [exact H|]. inversion H; auto. Qed.

Theorem u32_rendered_identity_injective left right :
  u32RenderedIdentity left = u32RenderedIdentity right -> left = right.
Proof.
  destruct left, right; try rewrite !u32_rendered_source_exact;
    try reflexivity; try discriminate.
  intro H. apply u32_prefix_cancel in H.
  apply u32_name_component_injective in H. now subst.
Qed.

Theorem u32_exact_identity_injective left right :
  u32ExactIdentity left = u32ExactIdentity right -> left = right.
Proof.
  intro H. apply u32_rendered_identity_injective.
  unfold u32RenderedIdentity. now rewrite H.
Qed.

Theorem u32_rendered_identity_legal id : u32LegalBody (u32RenderedIdentity id).
Proof.
  destruct id.
  - rewrite u32_rendered_source_exact. apply u32_legal_append.
    + simpl. repeat split; try (left; reflexivity); try (right; reflexivity); exact I.
    + apply u32_name_component_legal.
  - simpl. repeat split; try (left; reflexivity); try (right; reflexivity); exact I.
  - simpl. repeat split; try (left; reflexivity); try (right; reflexivity); exact I.
Qed.

Definition u32LegalStart (s : string) : Prop :=
  match s with
  | String c _ => (65 <= nat_of_ascii c <= 90) \/ (97 <= nat_of_ascii c <= 122)
  | EmptyString => False
  end.

Theorem u32_rendered_identity_legal_start id : u32LegalStart (u32RenderedIdentity id).
Proof.
  destruct id; [rewrite u32_rendered_source_exact|..]; simpl; vm_compute; lia.
Qed.

Theorem u32_rendered_inventory_nodup ids :
  NoDup ids -> NoDup (map u32RenderedIdentity ids).
Proof.
  intro H. induction H as [|id ids Hnot Hdistinct IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin as [other [Hequal Hmember]].
  apply u32_rendered_identity_injective in Hequal. now subst.
Qed.

(* In a closed-main artifact the distinct non-alias source definitions are
   followed by at most one synthetic return; the entry block is also a local
   definition under verifyConcreteRunnableLLVMNames. This corollary shows
   that the renderer cannot manufacture a duplicate in that exact inventory. *)
Definition u32ClosedIdentityInventory roots (computed : bool) :=
  List.app (map U32SourceIdentity roots)
    (if computed then [U32SyntheticReturn; U32EntryBlock] else [U32EntryBlock]).

Lemma u32_source_identities_nodup roots :
  NoDup roots -> NoDup (map U32SourceIdentity roots).
Proof.
  intro H. induction H as [|name roots Hnot Hdistinct IH]; simpl; constructor; auto.
  intro Hin. apply in_map_iff in Hin as [other [Hequal Hmember]].
  injection Hequal as ->. contradiction.
Qed.

Theorem u32_closed_inventory_render_nodup roots computed :
  NoDup roots ->
  NoDup (map u32RenderedIdentity (u32ClosedIdentityInventory roots computed)).
Proof.
  intro Hdistinct. apply u32_rendered_inventory_nodup.
  unfold u32ClosedIdentityInventory. apply NoDup_app.
  - apply u32_source_identities_nodup. exact Hdistinct.
  - destruct computed; repeat constructor; simpl; intuition discriminate.
  - intros id Hsource Htail. apply in_map_iff in Hsource as [name [<- _]].
    destruct computed; simpl in Htail; intuition discriminate.
Qed.

(* Connect the concrete spelling result to the adopted LLVM scalar model.
   Identity allocation remains supplied by its caller. Under scalar
   preservation the rendered returned identity identifies the exact named
   root, even if a different named root holds the same U32 value. *)
Theorem u32_verified_named_return_rendered_identity
    (model : LLVMScalarProjectionModel) site value name
    (identity : ValueId -> U32RenderedIdentity) :
  LLVMScalarPreservationSuccess model ->
  systemsReturnValue (llvmScalarSource model) site = Some value ->
  systemsValueType (llvmScalarSource model) value = Some (ScalarUIntType 32) ->
  identity value = U32SourceIdentity name ->
  exists returned,
    llvmTargetReturnValue model site = Some returned /\
    llvmTargetReturnType model site = Some (ScalarUIntType 32) /\
    forall actual,
      u32RenderedIdentity actual = u32RenderedIdentity (identity returned) <->
      actual = U32SourceIdentity name.
Proof.
  intros Hverified Hreturn Htype Hname.
  destruct (verified_llvm_scalar_return_preserves_identity_and_type
              model site value (ScalarUIntType 32) Hverified Hreturn Htype)
    as [Hv Ht].
  exists value. repeat split; auto.
  - intro Heq. apply u32_rendered_identity_injective in Heq.
    now rewrite Hname in Heq.
  - intro Heq. now rewrite Heq, Hname.
Qed.

(* Same source letters as an escaped Unicode code point cannot impersonate
   that code point; doubled separators also cannot impersonate an escape. *)
Example u32_lambda_rendered :
  u32RenderedIdentity (U32SourceIdentity [955]) = "source_value__u955_".
Proof. vm_compute. reflexivity. Qed.

Example u32_escape_spelling_distinct :
  u32RenderedIdentity (U32SourceIdentity [95;117;57;53;53;95]) =
  "source_value___u955__".
Proof. vm_compute. reflexivity. Qed.

Example u32_lambda_not_ascii_escape :
  u32RenderedIdentity (U32SourceIdentity [955]) <>
  u32RenderedIdentity (U32SourceIdentity [95;117;57;53;53;95]).
Proof. intro H. apply u32_rendered_identity_injective in H. discriminate. Qed.

Example u32_return_not_source_escape :
  forall name, u32RenderedIdentity U32SyntheticReturn <>
               u32RenderedIdentity (U32SourceIdentity name).
Proof. intros name H. apply u32_rendered_identity_injective in H. discriminate. Qed.
