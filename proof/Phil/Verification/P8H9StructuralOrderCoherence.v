From Stdlib Require Import List Bool Arith.PeanoNat Lia.
From Phil.Verification Require Import
  P8UnicodeUtf8Model P8D2StructuralOrderModel P8H8UnicodeScalarOrder.
Import ListNotations.

(*
  P8-H9: candidate universal mathematical coherence proofs of the ORIGINAL
  D2 comparator, constructor equality and local adjacent-vs-pairwise order.
  Each statement requires exact-head hosted Rocq 9.2 validation before it
  is authoritative. No native Text/Ord/Set/Map equivalence, selected-object
  transport, or Phase 1 certification is asserted.
  Original D2 model definitions remain unchanged.
*)

(* A shared, identical byte prefix does not change the D2 byte comparison. *)
Lemma p8_h9_compare_bytes_common_prefix :
  forall prefix left right,
    p8_d2_compare_bytes (prefix ++ left) (prefix ++ right) =
    p8_d2_compare_bytes left right.
Proof.
  induction prefix as [| head tail IH]; intros left right.
  - reflexivity.
  - simpl. rewrite Nat.compare_refl. apply IH.
Qed.

(* A proper extension of a byte prefix sorts strictly after its prefix. *)
Lemma p8_h9_compare_bytes_proper_prefix :
  forall prefix next suffix,
    p8_d2_compare_bytes prefix (prefix ++ next :: suffix) = Lt.
Proof.
  induction prefix as [| head tail IH]; intros next suffix.
  - reflexivity.
  - simpl. rewrite Nat.compare_refl. apply IH.
Qed.

(* Adjacent order is an intentionally NEW local predicate; D2's original
   pairwise normalized-member predicate is NOT weakened or replaced. *)
Fixpoint p8_h9_adjacent_members (xs : P8D2Forms) : bool :=
  match xs with
  | P8D2Nil => true
  | P8D2Cons x tail =>
      match tail with
      | P8D2Nil => true
      | P8D2Cons y _ =>
          p8_d2_less x y && p8_h9_adjacent_members tail
      end
  end.

Fixpoint p8_h9_adjacent_keys (xs : P8D2Fields) : bool :=
  match xs with
  | P8D2FieldNil => true
  | P8D2FieldCons x _ tail =>
      match tail with
      | P8D2FieldNil => true
      | P8D2FieldCons y _ _ =>
          p8_d2_key_less x y && p8_h9_adjacent_keys tail
      end
  end.

(* The easier, assumption-free half of the future iff: the ORIGINAL
   pairwise predicate necessarily implies each adjacent inequality. *)
Theorem p8_h9_pairwise_implies_adjacent_members :
  forall xs,
    p8_d2_strict_members xs = true ->
    p8_h9_adjacent_members xs = true.
Proof.
  induction xs as [| x tail IH]; simpl.
  - intros _. reflexivity.
  - destruct tail as [| y rest]; simpl.
    + intros _. reflexivity.
    + intro H.
      apply andb_true_iff in H as [Hfront Htail].
      apply andb_true_iff; split.
      * apply andb_true_iff in Hfront as [Hxy _].
        exact Hxy.
      * apply IH. exact Htail.
Qed.

Theorem p8_h9_pairwise_implies_adjacent_keys :
  forall xs,
    p8_d2_strict_keys xs = true ->
    p8_h9_adjacent_keys xs = true.
Proof.
  induction xs as [| x value tail IH]; simpl.
  - intros _. reflexivity.
  - destruct tail as [| y next more]; simpl.
    + intros _. reflexivity.
    + intro H.
      apply andb_true_iff in H as [Hfront Htail].
      apply andb_true_iff; split.
      * apply andb_true_iff in Hfront as [Hxy _].
        exact Hxy.
      * apply IH. exact Htail.
Qed.

Example p8_h9_adjacent_empty_members :
  p8_h9_adjacent_members P8D2Nil = true.
Proof. reflexivity. Qed.

Example p8_h9_adjacent_duplicate_member :
  p8_h9_adjacent_members
    (P8D2Cons (P8D2Atom [97])
      (P8D2Cons (P8D2Atom [97]) P8D2Nil)) = false.
Proof. reflexivity. Qed.

Example p8_h9_adjacent_reversed_keys :
  p8_h9_adjacent_keys
    (P8D2FieldCons [98] (P8D2Atom [0])
      (P8D2FieldCons [97] (P8D2Atom [0]) P8D2FieldNil)) = false.
Proof. reflexivity. Qed.

(* Primitive algebra of the ORIGINAL D2 byte comparator: exact equality
   reflection, reversal and strict transitivity over arbitrary finite lists. *)
Lemma p8_h9_compare_bytes_reflexive :
  forall xs, p8_d2_compare_bytes xs xs = Eq.
Proof.
  induction xs as [| a tail IH]; simpl.
  - reflexivity.
  - rewrite Nat.compare_refl. exact IH.
Qed.

Lemma p8_h9_compare_bytes_eq_iff :
  forall xs ys,
    p8_d2_compare_bytes xs ys = Eq <-> xs = ys.
Proof.
  intros xs ys. split.
  - revert ys.
    induction xs as [| a tail IH]; intros [| b rest] H;
      simpl in H; try discriminate; try reflexivity.
    destruct (Nat.compare a b) eqn:Cmp; try discriminate.
    apply Nat.compare_eq_iff in Cmp. subst b.
    f_equal. apply IH. exact H.
  - intro E. subst ys. apply p8_h9_compare_bytes_reflexive.
Qed.

Definition p8_h9_reverse_compare (c : comparison) : comparison :=
  match c with Eq => Eq | Lt => Gt | Gt => Lt end.

Lemma p8_h9_compare_bytes_reversal :
  forall xs ys,
    p8_d2_compare_bytes xs ys =
    p8_h9_reverse_compare (p8_d2_compare_bytes ys xs).
Proof.
  induction xs as [| a tail IH]; intros [| b rest]; simpl;
    try reflexivity.
  destruct (Nat.compare a b) eqn:Cmp.
  - apply Nat.compare_eq_iff in Cmp. subst b.
    rewrite Nat.compare_refl. simpl. apply IH.
  - assert (Reverse : Nat.compare b a = Gt).
    { apply Nat.compare_gt_iff.
      apply Nat.compare_lt_iff in Cmp. lia. }
    rewrite Reverse. reflexivity.
  - assert (Reverse : Nat.compare b a = Lt).
    { apply Nat.compare_lt_iff.
      apply Nat.compare_gt_iff in Cmp. lia. }
    rewrite Reverse. reflexivity.
Qed.

Lemma p8_h9_compare_bytes_lt_transitive :
  forall xs ys zs,
    p8_d2_compare_bytes xs ys = Lt ->
    p8_d2_compare_bytes ys zs = Lt ->
    p8_d2_compare_bytes xs zs = Lt.
Proof.
  induction xs as [| a tail IH]; intros [| b rest] [| c final]
    Hxy Hyz; simpl in *; try discriminate; try reflexivity.
  destruct (Nat.compare a b) eqn:CmpAB; simpl in Hxy;
    try discriminate.
  - apply Nat.compare_eq_iff in CmpAB. subst b.
    destruct (Nat.compare a c) eqn:CmpAC.
    + apply Nat.compare_eq_iff in CmpAC. subst c.
      eapply IH; eassumption.
    + reflexivity.
    + discriminate.
  - apply Nat.compare_lt_iff in CmpAB.
    destruct (Nat.compare b c) eqn:CmpBC; simpl in Hyz;
      try discriminate.
    + apply Nat.compare_eq_iff in CmpBC. subst c.
      assert (CmpAC : Nat.compare a b = Lt).
      { apply Nat.compare_lt_iff. lia. }
      rewrite CmpAC. reflexivity.
    + apply Nat.compare_lt_iff in CmpBC.
      assert (CmpAC : Nat.compare a c = Lt).
      { apply Nat.compare_lt_iff. lia. }
      rewrite CmpAC. reflexivity.
Qed.

(* Genuine mutually structural induction on the same three recursive D2
   datatypes used by the comparator. No fuel or a different surrogate AST. *)
Fixpoint p8_h9_compare_form_reflexive (f : P8D2Form) {struct f} :
  p8_d2_compare_form f f = Eq
with p8_h9_compare_forms_reflexive (xs : P8D2Forms) {struct xs} :
  p8_d2_compare_forms xs xs = Eq
with p8_h9_compare_fields_reflexive (xs : P8D2Fields) {struct xs} :
  p8_d2_compare_fields xs xs = Eq.
Proof.
  - destruct f as [bytes | forms | forms | fields]; simpl.
    + apply p8_h9_compare_bytes_reflexive.
    + apply p8_h9_compare_forms_reflexive.
    + apply p8_h9_compare_forms_reflexive.
    + apply p8_h9_compare_fields_reflexive.
  - destruct xs as [| head tail]; simpl.
    + reflexivity.
    + rewrite (p8_h9_compare_form_reflexive head).
      apply p8_h9_compare_forms_reflexive.
  - destruct xs as [| key value tail]; simpl.
    + reflexivity.
    + try rewrite (p8_h9_compare_bytes_reflexive key).
      try rewrite (p8_h9_compare_form_reflexive value).
      apply p8_h9_compare_fields_reflexive.
Defined.

(* A comparator result of Eq reflects actual constructor equality, down
   every recursive form, ordered/unordered list and named field sequence. *)
Fixpoint p8_h9_compare_form_eq_reflect (f : P8D2Form) {struct f} :
  forall g, p8_d2_compare_form f g = Eq -> f = g
with p8_h9_compare_forms_eq_reflect (fs : P8D2Forms) {struct fs} :
  forall gs, p8_d2_compare_forms fs gs = Eq -> fs = gs
with p8_h9_compare_fields_eq_reflect (fs : P8D2Fields) {struct fs} :
  forall gs, p8_d2_compare_fields fs gs = Eq -> fs = gs.
Proof.
  - destruct f as [bytes | fs | fs | fs]; intros g H;
      destruct g as [other | gs | gs | gs]; simpl in H;
      try discriminate.
    + apply p8_h9_compare_bytes_eq_iff in H. subst. reflexivity.
    + apply p8_h9_compare_forms_eq_reflect in H. subst. reflexivity.
    + apply p8_h9_compare_forms_eq_reflect in H. subst. reflexivity.
    + apply p8_h9_compare_fields_eq_reflect in H. subst. reflexivity.
  - destruct fs as [| first rest]; intros gs H;
      destruct gs as [| second rest']; simpl in H;
      try discriminate.
    + reflexivity.
    + destruct (p8_d2_compare_form first second) eqn:First;
        try discriminate.
      apply p8_h9_compare_form_eq_reflect in First.
      apply p8_h9_compare_forms_eq_reflect in H.
      subst. reflexivity.
  - destruct fs as [| key value rest]; intros gs H;
      destruct gs as [| key' value' rest']; simpl in H;
      try discriminate.
    + reflexivity.
    + destruct (p8_d2_compare_bytes key key') eqn:Key;
        try discriminate.
      destruct (p8_d2_compare_form value value') eqn:Value;
        try discriminate.
      apply p8_h9_compare_bytes_eq_iff in Key.
      apply p8_h9_compare_form_eq_reflect in Value.
      apply p8_h9_compare_fields_eq_reflect in H.
      subst. reflexivity.
Defined.

(* Order reversal also descends through the ORIGINAL mutually
   inductive D2 comparisons; off-diagonal constructors use D2's fixed
   Atom < Ordered < Unordered < Record rank, not wire-tag ordering. *)
Fixpoint p8_h9_compare_form_reversal (f : P8D2Form) {struct f} :
  forall g, p8_d2_compare_form f g =
    p8_h9_reverse_compare (p8_d2_compare_form g f)
with p8_h9_compare_forms_reversal (fs : P8D2Forms) {struct fs} :
  forall gs, p8_d2_compare_forms fs gs =
    p8_h9_reverse_compare (p8_d2_compare_forms gs fs)
with p8_h9_compare_fields_reversal (fs : P8D2Fields) {struct fs} :
  forall gs, p8_d2_compare_fields fs gs =
    p8_h9_reverse_compare (p8_d2_compare_fields gs fs).
Proof.
  - destruct f as [bytes | fs | fs | fs]; intros g;
      destruct g as [other | gs | gs | gs]; simpl;
      try reflexivity.
    + apply p8_h9_compare_bytes_reversal.
    + apply p8_h9_compare_forms_reversal.
    + apply p8_h9_compare_forms_reversal.
    + apply p8_h9_compare_fields_reversal.
  - destruct fs as [| head tail]; intros gs;
      destruct gs as [| other rest]; simpl; try reflexivity.
    rewrite (p8_h9_compare_form_reversal head other).
    destruct (p8_d2_compare_form other head); simpl;
      try reflexivity.
    apply p8_h9_compare_forms_reversal.
  - destruct fs as [| key value tail]; intros gs;
      destruct gs as [| key' value' rest]; simpl; try reflexivity.
    rewrite (p8_h9_compare_bytes_reversal key key').
    destruct (p8_d2_compare_bytes key' key); simpl;
      try reflexivity.
    rewrite (p8_h9_compare_form_reversal value value').
    destruct (p8_d2_compare_form value' value); simpl;
      try reflexivity.
    apply p8_h9_compare_fields_reversal.
Defined.

(* The key-list half of the pairwise/adjacent equivalence can be
   completed independently of structural-form transitivity: original record
   ordering compares keys by the actual D2 strict byte comparator. *)
Lemma p8_h9_key_less_transitive :
  forall x y z,
    p8_d2_key_less x y = true ->
    p8_d2_key_less y z = true ->
    p8_d2_key_less x z = true.
Proof.
  intros x y z Hxy Hyz.
  unfold p8_d2_key_less in *.
  destruct (p8_d2_compare_bytes x y) eqn:XY; simpl in Hxy;
    try discriminate.
  destruct (p8_d2_compare_bytes y z) eqn:YZ; simpl in Hyz;
    try discriminate.
  rewrite (p8_h9_compare_bytes_lt_transitive x y z XY YZ).
  reflexivity.
Qed.

Lemma p8_h9_key_less_all_transitive :
  forall x y rest,
    p8_d2_key_less x y = true ->
    p8_d2_all_later_keys y rest = true ->
    p8_d2_all_later_keys x rest = true.
Proof.
  intros x y rest Hxy.
  induction rest as [| key value tail IH]; simpl.
  - intro Htrivial. reflexivity.
  - intro Hall.
    apply andb_true_iff in Hall as [Hyk Htail].
    apply andb_true_iff. split.
    + eapply p8_h9_key_less_transitive; eauto.
    + apply IH. exact Htail.
Qed.

Theorem p8_h9_adjacent_implies_pairwise_keys :
  forall fields,
    p8_h9_adjacent_keys fields = true ->
    p8_d2_strict_keys fields = true.
Proof.
  induction fields as [| key value tail IH]; simpl.
  - intro Htrivial. reflexivity.
  - destruct tail as [| next nextvalue more]; simpl.
    + intro Htrivial. reflexivity.
    + intro Adj.
      apply andb_true_iff in Adj as [KeyLess AdjTail].
      specialize (IH AdjTail).
      simpl in IH.
      apply andb_true_iff in IH as [NextAll MorePair].
      apply andb_true_iff. split.
      * apply andb_true_iff. split.
        -- exact KeyLess.
        -- eapply p8_h9_key_less_all_transitive; eauto.
      * apply andb_true_iff. split; assumption.
Qed.

Theorem p8_h9_adjacent_iff_pairwise_keys :
  forall fields,
    p8_h9_adjacent_keys fields = true <->
    p8_d2_strict_keys fields = true.
Proof.
  intro fields. split.
  - apply p8_h9_adjacent_implies_pairwise_keys.
  - apply p8_h9_pairwise_implies_adjacent_keys.
Qed.

(* The original D2 constructor rank never decreases along a
   strict structural comparison. Same-rank recursion is handled below. *)
Lemma p8_h9_compare_form_lt_rank_le :
  forall f g,
    p8_d2_compare_form f g = Lt ->
    p8_d2_rank f <= p8_d2_rank g.
Proof.
  intros f g H.
  destruct f; destruct g; simpl in *; try discriminate; lia.
Qed.

(* Mutually structural strict transitivity. The rank proof discharges every
   cross-constructor case, leaving only the four equal-constructor recursive
   cases. For field heads, the existing byte and nested-form comparators
   order key first, value next, before recursive field tails. *)
Fixpoint p8_h9_compare_form_lt_transitive (f : P8D2Form) {struct f} :
  forall g h,
    p8_d2_compare_form f g = Lt ->
    p8_d2_compare_form g h = Lt ->
    p8_d2_compare_form f h = Lt
with p8_h9_compare_forms_lt_transitive (fs : P8D2Forms) {struct fs} :
  forall gs hs,
    p8_d2_compare_forms fs gs = Lt ->
    p8_d2_compare_forms gs hs = Lt ->
    p8_d2_compare_forms fs hs = Lt
with p8_h9_compare_fields_lt_transitive (fs : P8D2Fields) {struct fs} :
  forall gs hs,
    p8_d2_compare_fields fs gs = Lt ->
    p8_d2_compare_fields gs hs = Lt ->
    p8_d2_compare_fields fs hs = Lt.
Proof.
  - intros g h Hfg Hgh.
    pose proof (p8_h9_compare_form_lt_rank_le f g Hfg) as Rfg.
    pose proof (p8_h9_compare_form_lt_rank_le g h Hgh) as Rgh.
    destruct (Nat.eq_dec (p8_d2_rank f) (p8_d2_rank h))
      as [EqualRanks | DifferentRanks].
    + assert (FGRanks : p8_d2_rank f = p8_d2_rank g) by lia.
      assert (GHRanks : p8_d2_rank g = p8_d2_rank h) by lia.
      destruct f; destruct g; destruct h; simpl in *; try lia.
      * eapply p8_h9_compare_bytes_lt_transitive; eassumption.
      * eapply p8_h9_compare_forms_lt_transitive; eassumption.
      * eapply p8_h9_compare_forms_lt_transitive; eassumption.
      * eapply p8_h9_compare_fields_lt_transitive; eassumption.
    + apply p8_d2_constructor_rank_lt. lia.
  - destruct fs as [| x xs]; intros gs hs Hfg Hgh;
      destruct gs as [| y ys]; destruct hs as [| z zs];
      simpl in *; try discriminate; try reflexivity.
    destruct (p8_d2_compare_form x y) eqn:Cxy;
      simpl in Hfg; try discriminate.
    + apply p8_h9_compare_form_eq_reflect in Cxy. subst y.
      destruct (p8_d2_compare_form x z) eqn:Cxz;
        simpl in Hgh; try discriminate.
      * apply p8_h9_compare_form_eq_reflect in Cxz. subst z.
        simpl. try rewrite (p8_h9_compare_form_reflexive x).
        eapply p8_h9_compare_forms_lt_transitive; eassumption.
      * simpl. try rewrite Cxz. reflexivity.
    + destruct (p8_d2_compare_form y z) eqn:Cyz;
        simpl in Hgh; try discriminate.
      * apply p8_h9_compare_form_eq_reflect in Cyz. subst z.
        simpl. try rewrite Cxy. reflexivity.
      * assert (Cxz : p8_d2_compare_form x z = Lt).
        { eapply p8_h9_compare_form_lt_transitive; eassumption. }
        simpl. try rewrite Cxz. reflexivity.
  - destruct fs as [| key value rest]; intros gs hs Hfg Hgh;
      destruct gs as [| key' value' mid];
      destruct hs as [| key'' value'' tail];
      simpl in *; try discriminate; try reflexivity.
    destruct (p8_d2_compare_bytes key key') eqn:Kxy;
      simpl in Hfg; try discriminate.
    + apply p8_h9_compare_bytes_eq_iff in Kxy. subst key'.
      destruct (p8_d2_compare_bytes key key'') eqn:Kxz.
      * apply p8_h9_compare_bytes_eq_iff in Kxz. subst key''.
        destruct (p8_d2_compare_form value value') eqn:Vxy;
          simpl in Hfg; try discriminate.
        -- apply p8_h9_compare_form_eq_reflect in Vxy.
           subst value'.
           destruct (p8_d2_compare_form value value'') eqn:Vxz;
             simpl in Hgh; try discriminate.
           ++ apply p8_h9_compare_form_eq_reflect in Vxz.
              subst value''.
              simpl.
              try rewrite (p8_h9_compare_bytes_reflexive key).
              try rewrite (p8_h9_compare_form_reflexive value).
              eapply p8_h9_compare_fields_lt_transitive; eassumption.
           ++ simpl.
              try rewrite (p8_h9_compare_bytes_reflexive key).
              try rewrite Vxz. reflexivity.
        -- destruct (p8_d2_compare_form value' value'') eqn:Vyz;
             simpl in Hgh; try discriminate.
           ++ apply p8_h9_compare_form_eq_reflect in Vyz.
              subst value''.
              simpl.
              try rewrite (p8_h9_compare_bytes_reflexive key).
              try rewrite Vxy. reflexivity.
           ++ assert (Vxz : p8_d2_compare_form value value'' = Lt).
              { eapply p8_h9_compare_form_lt_transitive; eassumption. }
              simpl.
              try rewrite (p8_h9_compare_bytes_reflexive key).
              try rewrite Vxz. reflexivity.
      * simpl. try rewrite Kxz. reflexivity.
      * try rewrite Kxz in Hgh. discriminate.
    + destruct (p8_d2_compare_bytes key' key'') eqn:Kyz;
        simpl in Hgh; try discriminate.
      * apply p8_h9_compare_bytes_eq_iff in Kyz. subst key''.
        simpl. try rewrite Kxy. reflexivity.
      * assert (Kxz : p8_d2_compare_bytes key key'' = Lt).
        { eapply p8_h9_compare_bytes_lt_transitive; eassumption. }
        simpl. try rewrite Kxz. reflexivity.
Defined.

(* The member-list converse now follows from TRUE strict transitivity
   of original recursively ordered D2 forms, without a foreign Ord axiom. *)
Lemma p8_h9_member_less_transitive :
  forall x y z,
    p8_d2_less x y = true ->
    p8_d2_less y z = true ->
    p8_d2_less x z = true.
Proof.
  intros x y z Hxy Hyz.
  unfold p8_d2_less in *.
  destruct (p8_d2_compare_form x y) eqn:XY; simpl in Hxy;
    try discriminate.
  destruct (p8_d2_compare_form y z) eqn:YZ; simpl in Hyz;
    try discriminate.
  rewrite (p8_h9_compare_form_lt_transitive x y z XY YZ).
  reflexivity.
Qed.

Lemma p8_h9_member_less_all_transitive :
  forall x y rest,
    p8_d2_less x y = true ->
    p8_d2_all_later_less y rest = true ->
    p8_d2_all_later_less x rest = true.
Proof.
  intros x y rest Hxy.
  induction rest as [| member tail IH]; simpl.
  - intro Htrivial. reflexivity.
  - intro Hall.
    apply andb_true_iff in Hall as [Hym Htail].
    apply andb_true_iff. split.
    + eapply p8_h9_member_less_transitive; eauto.
    + apply IH. exact Htail.
Qed.

Theorem p8_h9_adjacent_implies_pairwise_members :
  forall members,
    p8_h9_adjacent_members members = true ->
    p8_d2_strict_members members = true.
Proof.
  induction members as [| member tail IH]; simpl.
  - intro Htrivial. reflexivity.
  - destruct tail as [| next more]; simpl.
    + intro Htrivial. reflexivity.
    + intro Adj.
      apply andb_true_iff in Adj as [MemberLess AdjTail].
      specialize (IH AdjTail).
      simpl in IH.
      apply andb_true_iff in IH as [NextAll MorePair].
      apply andb_true_iff. split.
      * apply andb_true_iff. split.
        -- exact MemberLess.
        -- eapply p8_h9_member_less_all_transitive; eauto.
      * apply andb_true_iff. split; assumption.
Qed.

Theorem p8_h9_adjacent_iff_pairwise_members :
  forall members,
    p8_h9_adjacent_members members = true <->
    p8_d2_strict_members members = true.
Proof.
  intro members. split.
  - apply p8_h9_adjacent_implies_pairwise_members.
  - apply p8_h9_pairwise_implies_adjacent_members.
Qed.

Example p8_h9_unicode_nfc_nfd_distinct :
  p8_d2_compare_form
    (P8D2Atom [101; 204; 129])
    (P8D2Atom [195; 169]) = Lt.
Proof. reflexivity. Qed.

Example p8_h9_structural_rank_not_wire_tag :
  p8_d2_compare_form (P8D2Unordered P8D2Nil)
    (P8D2Record P8D2FieldNil) = Lt /\
  (117 <? 114) = false.
Proof. split; reflexivity. Qed.

Example p8_h9_member_prefix_order :
  p8_d2_compare_forms P8D2Nil
    (P8D2Cons (P8D2Atom [0]) P8D2Nil) = Lt.
Proof. reflexivity. Qed.

Example p8_h9_reversed_members_not_adjacent :
  p8_h9_adjacent_members
    (P8D2Cons (P8D2Atom [98])
      (P8D2Cons (P8D2Atom [97]) P8D2Nil)) = false.
Proof. reflexivity. Qed.

Example p8_h9_duplicate_keys_not_adjacent :
  p8_h9_adjacent_keys
    (P8D2FieldCons [97] (P8D2Atom [])
      (P8D2FieldCons [97] (P8D2Atom []) P8D2FieldNil)) = false.
Proof. reflexivity. Qed.


(* Discriminating finite witnesses supplement, but never replace, the
   universally quantified proofs above. The native Text/containers semantics
   are not assumed. *)
Example p8_h9_empty_and_prefix_cases :
  p8_d2_compare_forms P8D2Nil P8D2Nil = Eq /\
  p8_d2_compare_fields P8D2FieldNil P8D2FieldNil = Eq /\
  p8_d2_compare_fields P8D2FieldNil
    (P8D2FieldCons [0] (P8D2Atom []) P8D2FieldNil) = Lt.
Proof. repeat split; reflexivity. Qed.

Example p8_h9_nested_mixed_constructor_order :
  p8_d2_compare_form
    (P8D2Ordered (P8D2Cons (P8D2Unordered P8D2Nil) P8D2Nil))
    (P8D2Ordered (P8D2Cons (P8D2Record P8D2FieldNil) P8D2Nil))
    = Lt.
Proof. reflexivity. Qed.

Example p8_h9_record_key_before_nested_value :
  p8_d2_compare_fields
    (P8D2FieldCons [97]
      (P8D2Ordered (P8D2Cons (P8D2Atom [122]) P8D2Nil))
      P8D2FieldNil)
    (P8D2FieldCons [98] (P8D2Atom [0]) P8D2FieldNil)
    = Lt.
Proof. reflexivity. Qed.

Example p8_h9_record_equal_key_value_breaks_tie :
  p8_d2_compare_fields
    (P8D2FieldCons [97] (P8D2Atom [97]) P8D2FieldNil)
    (P8D2FieldCons [97] (P8D2Atom [98]) P8D2FieldNil)
    = Lt.
Proof. reflexivity. Qed.

Example p8_h9_record_equal_key_equal_value :
  p8_d2_compare_fields
    (P8D2FieldCons [97] (P8D2Atom [97]) P8D2FieldNil)
    (P8D2FieldCons [97] (P8D2Atom [97]) P8D2FieldNil)
    = Eq.
Proof. reflexivity. Qed.

Example p8_h9_three_members_adjacent_and_pairwise :
  let xs := P8D2Cons (P8D2Atom [0])
    (P8D2Cons (P8D2Atom [1])
      (P8D2Cons (P8D2Atom [2]) P8D2Nil)) in
  p8_h9_adjacent_members xs = true /\
  p8_d2_strict_members xs = true.
Proof. split; reflexivity. Qed.

Example p8_h9_three_keys_adjacent_and_pairwise :
  let xs := P8D2FieldCons [0] (P8D2Atom [])
    (P8D2FieldCons [1] (P8D2Atom [])
      (P8D2FieldCons [2] (P8D2Atom []) P8D2FieldNil)) in
  p8_h9_adjacent_keys xs = true /\
  p8_d2_strict_keys xs = true.
Proof. split; reflexivity. Qed.

Example p8_h9_duplicate_member_rejected_pairwise :
  p8_d2_strict_members
    (P8D2Cons (P8D2Atom [97])
      (P8D2Cons (P8D2Atom [97]) P8D2Nil)) = false.
Proof. reflexivity. Qed.

(* Canonical UTF-8 examples, including scalar-width discontinuities.
   The H8 transport theorem above provides the universal ordering law. *)
Example p8_h9_unicode_boundary_byte_orders :
  p8_d2_compare_bytes [0] [127] = Lt /\
  p8_d2_compare_bytes [127] [194; 128] = Lt /\
  p8_d2_compare_bytes [223; 191] [224; 160; 128] = Lt /\
  p8_d2_compare_bytes [237; 159; 191] [238; 128; 128] = Lt /\
  p8_d2_compare_bytes [239; 191; 191] [240; 144; 128; 128] = Lt /\
  p8_d2_compare_bytes [240; 144; 128; 128] [244; 143; 191; 191] = Lt.
Proof. repeat split; reflexivity. Qed.

Example p8_h9_invalid_unicode_octets_rejected :
  p8_d2_text_valid [192; 128] = false /\
  p8_d2_text_valid [237; 160; 128] = false /\
  p8_d2_text_valid [244; 144; 128; 128] = false.
Proof. repeat split; reflexivity. Qed.

(* Disjoint total trichotomy follows from the actual comparator's
   three constructors, mutual Eq reflection and sign reversal. *)
Theorem p8_h9_compare_form_trichotomy :
  forall f g,
    (p8_d2_compare_form f g = Lt /\
     p8_d2_compare_form g f = Gt) \/
    f = g \/
    (p8_d2_compare_form f g = Gt /\
     p8_d2_compare_form g f = Lt).
Proof.
  intros f g.
  destruct (p8_d2_compare_form f g) eqn:Cmp.
  - right. left. apply p8_h9_compare_form_eq_reflect. exact Cmp.
  - left. split.
    + reflexivity.
    + pose proof (p8_h9_compare_form_reversal f g) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_form g f); simpl in Reverse;
        try discriminate; reflexivity.
  - right. right. split.
    + reflexivity.
    + pose proof (p8_h9_compare_form_reversal f g) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_form g f); simpl in Reverse;
        try discriminate; reflexivity.
Qed.

Theorem p8_h9_compare_forms_trichotomy :
  forall fs gs,
    (p8_d2_compare_forms fs gs = Lt /\
     p8_d2_compare_forms gs fs = Gt) \/
    fs = gs \/
    (p8_d2_compare_forms fs gs = Gt /\
     p8_d2_compare_forms gs fs = Lt).
Proof.
  intros fs gs.
  destruct (p8_d2_compare_forms fs gs) eqn:Cmp.
  - right. left. apply p8_h9_compare_forms_eq_reflect. exact Cmp.
  - left. split.
    + reflexivity.
    + pose proof (p8_h9_compare_forms_reversal fs gs) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_forms gs fs); simpl in Reverse;
        try discriminate; reflexivity.
  - right. right. split.
    + reflexivity.
    + pose proof (p8_h9_compare_forms_reversal fs gs) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_forms gs fs); simpl in Reverse;
        try discriminate; reflexivity.
Qed.

Theorem p8_h9_compare_fields_trichotomy :
  forall fs gs,
    (p8_d2_compare_fields fs gs = Lt /\
     p8_d2_compare_fields gs fs = Gt) \/
    fs = gs \/
    (p8_d2_compare_fields fs gs = Gt /\
     p8_d2_compare_fields gs fs = Lt).
Proof.
  intros fs gs.
  destruct (p8_d2_compare_fields fs gs) eqn:Cmp.
  - right. left. apply p8_h9_compare_fields_eq_reflect. exact Cmp.
  - left. split.
    + reflexivity.
    + pose proof (p8_h9_compare_fields_reversal fs gs) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_fields gs fs); simpl in Reverse;
        try discriminate; reflexivity.
  - right. right. split.
    + reflexivity.
    + pose proof (p8_h9_compare_fields_reversal fs gs) as Reverse.
      rewrite Cmp in Reverse.
      destruct (p8_d2_compare_fields gs fs); simpl in Reverse;
        try discriminate; reflexivity.
Qed.

Print Assumptions p8_h9_compare_form_trichotomy.
Print Assumptions p8_h9_compare_forms_trichotomy.
Print Assumptions p8_h9_compare_fields_trichotomy.

(* Actual accepted H8 Unicode order math transports directly into
   D2 Atom ordering; this is NOT a statement about native Haskell Text. *)
Theorem p8_h9_unicode_atom_order_iff :
  forall left right,
    p8_utf8_scalar_wellformed left = true ->
    p8_utf8_scalar_wellformed right = true ->
    (p8_d2_compare_form
       (P8D2Atom (p8_utf8_scalar_bytes left))
       (P8D2Atom (p8_utf8_scalar_bytes right)) = Lt
     <-> p8_utf8_scalar_value left < p8_utf8_scalar_value right).
Proof.
  intros left right VL VR.
  simpl.
  now apply p8_h8_scalar_byte_less_iff.
Qed.

Print Assumptions p8_h9_unicode_atom_order_iff.

Print Assumptions p8_h9_member_less_transitive.
Print Assumptions p8_h9_member_less_all_transitive.
Print Assumptions p8_h9_adjacent_implies_pairwise_members.
Print Assumptions p8_h9_adjacent_iff_pairwise_members.

Print Assumptions p8_h9_compare_form_lt_rank_le.
Print Assumptions p8_h9_compare_form_lt_transitive.
Print Assumptions p8_h9_compare_forms_lt_transitive.
Print Assumptions p8_h9_compare_fields_lt_transitive.

Print Assumptions p8_h9_key_less_transitive.
Print Assumptions p8_h9_key_less_all_transitive.
Print Assumptions p8_h9_adjacent_implies_pairwise_keys.
Print Assumptions p8_h9_adjacent_iff_pairwise_keys.

Print Assumptions p8_h9_compare_form_reversal.
Print Assumptions p8_h9_compare_forms_reversal.
Print Assumptions p8_h9_compare_fields_reversal.

Print Assumptions p8_h9_compare_form_eq_reflect.
Print Assumptions p8_h9_compare_forms_eq_reflect.
Print Assumptions p8_h9_compare_fields_eq_reflect.

Print Assumptions p8_h9_compare_form_reflexive.
Print Assumptions p8_h9_compare_forms_reflexive.
Print Assumptions p8_h9_compare_fields_reflexive.

Print Assumptions p8_h9_compare_bytes_reflexive.
Print Assumptions p8_h9_compare_bytes_eq_iff.
Print Assumptions p8_h9_compare_bytes_reversal.
Print Assumptions p8_h9_compare_bytes_lt_transitive.

Print Assumptions p8_h9_compare_bytes_common_prefix.
Print Assumptions p8_h9_compare_bytes_proper_prefix.
Print Assumptions p8_h9_pairwise_implies_adjacent_members.
Print Assumptions p8_h9_pairwise_implies_adjacent_keys.

From Phil.Verification Require Import P8D1UnicodeStreamModel.

Section P8H9D2TextRoundtrip.

(* Each payload is converted in isolation. Constructors, list positions,
   and record key/value attachment are preserved, even for forms that
   have yet to pass D2's strict ordering checks. *)
Fixpoint p8_h9_convert_text_form (convert : list nat -> option (list nat))
  (f : P8D2Form) {struct f} : option P8D2Form :=
  match f with
  | P8D2Atom text => option_map P8D2Atom (convert text)
  | P8D2Ordered xs => option_map P8D2Ordered (p8_h9_convert_text_forms convert xs)
  | P8D2Unordered xs => option_map P8D2Unordered (p8_h9_convert_text_forms convert xs)
  | P8D2Record xs => option_map P8D2Record (p8_h9_convert_text_fields convert xs)
  end
with p8_h9_convert_text_forms (convert : list nat -> option (list nat))
  (xs : P8D2Forms) {struct xs} : option P8D2Forms :=
  match xs with
  | P8D2Nil => Some P8D2Nil
  | P8D2Cons x tail =>
      match p8_h9_convert_text_form convert x with
      | Some y => option_map (P8D2Cons y) (p8_h9_convert_text_forms convert tail)
      | None => None
      end
  end
with p8_h9_convert_text_fields (convert : list nat -> option (list nat))
  (xs : P8D2Fields) {struct xs} : option P8D2Fields :=
  match xs with
  | P8D2FieldNil => Some P8D2FieldNil
  | P8D2FieldCons key value tail =>
      match convert key, p8_h9_convert_text_form convert value with
      | Some key', Some value' =>
          option_map (P8D2FieldCons key' value') (p8_h9_convert_text_fields convert tail)
      | _, _ => None
      end
  end.

Local Fixpoint p8_h9_convert_text_form_inverse
  (forward backward : list nat -> option (list nat))
  (inverse : forall x y, forward x = Some y -> backward y = Some x)
  (f : P8D2Form) {struct f} :
  forall result, p8_h9_convert_text_form forward f = Some result ->
    p8_h9_convert_text_form backward result = Some f
with p8_h9_convert_text_forms_inverse
  (forward backward : list nat -> option (list nat))
  (inverse : forall x y, forward x = Some y -> backward y = Some x)
  (xs : P8D2Forms) {struct xs} :
  forall result, p8_h9_convert_text_forms forward xs = Some result ->
    p8_h9_convert_text_forms backward result = Some xs
with p8_h9_convert_text_fields_inverse
  (forward backward : list nat -> option (list nat))
  (inverse : forall x y, forward x = Some y -> backward y = Some x)
  (xs : P8D2Fields) {struct xs} :
  forall result, p8_h9_convert_text_fields forward xs = Some result ->
    p8_h9_convert_text_fields backward result = Some xs.
Proof.
  - destruct f as [text|xs|xs|xs]; intros result Converted;
      cbn [p8_h9_convert_text_form] in Converted.
    + destruct (forward text) as [text'|] eqn:Text; inversion Converted; subst.
      cbn [p8_h9_convert_text_form]. now rewrite (inverse _ _ Text).
    + destruct (p8_h9_convert_text_forms forward xs) as [xs'|] eqn:Members;
        inversion Converted; subst.
      cbn [p8_h9_convert_text_form].
      now rewrite (p8_h9_convert_text_forms_inverse forward backward inverse xs xs' Members).
    + destruct (p8_h9_convert_text_forms forward xs) as [xs'|] eqn:Members;
        inversion Converted; subst.
      cbn [p8_h9_convert_text_form].
      now rewrite (p8_h9_convert_text_forms_inverse forward backward inverse xs xs' Members).
    + destruct (p8_h9_convert_text_fields forward xs) as [xs'|] eqn:Fields;
        inversion Converted; subst.
      cbn [p8_h9_convert_text_form].
      now rewrite (p8_h9_convert_text_fields_inverse forward backward inverse xs xs' Fields).
  - destruct xs as [|x tail]; intros result Converted;
      cbn [p8_h9_convert_text_forms] in Converted.
    + now inversion Converted.
    + destruct (p8_h9_convert_text_form forward x) as [x'|] eqn:Member;
        try discriminate.
      destruct (p8_h9_convert_text_forms forward tail) as [tail'|] eqn:Tail;
        inversion Converted; subst.
      cbn [p8_h9_convert_text_forms].
      rewrite (p8_h9_convert_text_form_inverse forward backward inverse x x' Member).
      now rewrite (p8_h9_convert_text_forms_inverse forward backward inverse tail tail' Tail).
  - destruct xs as [|key value tail]; intros result Converted;
      cbn [p8_h9_convert_text_fields] in Converted.
    + now inversion Converted.
    + destruct (forward key) as [key'|] eqn:Key; try discriminate.
      destruct (p8_h9_convert_text_form forward value) as [value'|] eqn:Value;
        try discriminate.
      destruct (p8_h9_convert_text_fields forward tail) as [tail'|] eqn:Tail;
        inversion Converted; subst.
      cbn [p8_h9_convert_text_fields].
      rewrite (inverse _ _ Key).
      rewrite (p8_h9_convert_text_form_inverse forward backward inverse value value' Value).
      now rewrite (p8_h9_convert_text_fields_inverse forward backward inverse tail tail' Tail).
Qed.

Definition p8_h9_encode_numeric_text (scalars : list nat) : option (list nat) :=
  if forallb p8_unicode_scalar scalars then
    Some (p8_d1_encode (map p8_h8_encode_scalar scalars))
  else None.

Definition p8_h9_decode_numeric_text (bytes : list nat) : option (list nat) :=
  option_map (map p8_utf8_scalar_value) (p8_d1_decode bytes).

Local Lemma p8_h9_encode_numeric_text_inverse : forall scalars bytes,
  p8_h9_encode_numeric_text scalars = Some bytes ->
  p8_h9_decode_numeric_text bytes = Some scalars.
Proof.
  intros scalars bytes Encoded.
  unfold p8_h9_encode_numeric_text in Encoded.
  destruct (forallb p8_unicode_scalar scalars) eqn:Valid; inversion Encoded; subst.
  assert (p8_d1_valid (map p8_h8_encode_scalar scalars) = true) as Wellformed.
  { unfold p8_d1_valid. apply forallb_forall.
    intros s InMap. apply in_map_iff in InMap as [n [<- InScalars]].
    apply p8_h8_numeric_encoder_wellformed.
    exact (proj1 (forallb_forall _ _) Valid n InScalars). }
  unfold p8_h9_decode_numeric_text.
  rewrite (p8_d1_stream_roundtrip _ Wellformed). cbn [option_map].
  f_equal. rewrite map_map.
  clear Encoded Valid Wellformed.
  induction scalars as [|s tail IH]; cbn [map].
  - reflexivity.
  - now rewrite p8_h8_numeric_encoder_value, IH.
Qed.

Local Lemma p8_h9_decode_numeric_text_inverse : forall bytes scalars,
  p8_h9_decode_numeric_text bytes = Some scalars ->
  p8_h9_encode_numeric_text scalars = Some bytes.
Proof.
  intros bytes scalars Decoded.
  unfold p8_h9_decode_numeric_text in Decoded.
  destruct (p8_d1_decode bytes) as [octets|] eqn:Decode; inversion Decoded; subst.
  apply p8_d1_stream_canonical_acceptance in Decode as [Valid Encoded].
  unfold p8_d1_valid in Valid.
  assert (forallb p8_unicode_scalar (map p8_utf8_scalar_value octets) = true)
    as AdmittedScalars.
  { apply forallb_forall.
    intros n InMap. apply in_map_iff in InMap as [s [<- InOctets]].
    apply p8_h8_c1_valid_scalar_value.
    exact (proj1 (forallb_forall _ _) Valid s InOctets). }
  unfold p8_h9_encode_numeric_text. rewrite AdmittedScalars, map_map.
  assert (map (fun s => p8_h8_encode_scalar (p8_utf8_scalar_value s)) octets = octets)
    as Reencode.
  { clear Encoded Decoded AdmittedScalars.
    induction octets as [|s tail IH]; cbn [map].
    - reflexivity.
    - cbn [forallb] in Valid. apply andb_true_iff in Valid as [Head Tail].
      now rewrite (p8_h8_encoder_c1_inverse _ Head), (IH Tail). }
  now rewrite Reencode, Encoded.
Qed.

Definition p8_h9_encode_numeric_form := p8_h9_convert_text_form p8_h9_encode_numeric_text.
Definition p8_h9_decode_numeric_form := p8_h9_convert_text_form p8_h9_decode_numeric_text.

Theorem p8_h9_d2_numeric_text_roundtrip : forall scalars bytes,
  p8_h9_encode_numeric_form scalars = Some bytes <->
  p8_h9_decode_numeric_form bytes = Some scalars.
Proof.
  intros scalars bytes. split.
  - exact (p8_h9_convert_text_form_inverse _ _ p8_h9_encode_numeric_text_inverse scalars bytes).
  - exact (p8_h9_convert_text_form_inverse _ _ p8_h9_decode_numeric_text_inverse bytes scalars).
Qed.

(* D2 acceptance guarantees successful structural decoding, including
   every record key. Sorting predicates impose no further codec checks. *)
Local Fixpoint p8_h9_valid_form_decodable (f : P8D2Form) {struct f} :
  p8_d2_valid_form f = true ->
  exists decoded, p8_h9_convert_text_form p8_h9_decode_numeric_text f = Some decoded
with p8_h9_valid_forms_decodable (xs : P8D2Forms) {struct xs} :
  p8_d2_valid_forms xs = true ->
  exists decoded, p8_h9_convert_text_forms p8_h9_decode_numeric_text xs = Some decoded
with p8_h9_valid_fields_decodable (xs : P8D2Fields) {struct xs} :
  p8_d2_valid_fields xs = true ->
  exists decoded, p8_h9_convert_text_fields p8_h9_decode_numeric_text xs = Some decoded.
Proof.
  - destruct f as [text|xs|xs|xs]; intro Valid.
    + change (p8_d2_text_valid text = true) in Valid. unfold p8_d2_text_valid in Valid.
      destruct (p8_d1_decode text) as [octets|] eqn:Decode; try discriminate.
      cbn [p8_h9_convert_text_form]. unfold p8_h9_decode_numeric_text.
      rewrite Decode. eexists. reflexivity.
    + destruct (p8_h9_valid_forms_decodable xs Valid) as [ys Members].
      cbn [p8_h9_convert_text_form]. rewrite Members. eexists. reflexivity.
    + cbn [p8_d2_valid_form] in Valid. apply andb_true_iff in Valid as [_ Valid].
      destruct (p8_h9_valid_forms_decodable xs Valid) as [ys Members].
      cbn [p8_h9_convert_text_form]. rewrite Members. eexists. reflexivity.
    + cbn [p8_d2_valid_form] in Valid. apply andb_true_iff in Valid as [_ Valid].
      destruct (p8_h9_valid_fields_decodable xs Valid) as [ys Fields].
      cbn [p8_h9_convert_text_form]. rewrite Fields. eexists. reflexivity.
  - destruct xs as [|x tail]; intro Valid.
    + eexists. reflexivity.
    + cbn [p8_d2_valid_forms] in Valid. apply andb_true_iff in Valid as [Member Tail].
      destruct (p8_h9_valid_form_decodable x Member) as [x' HeadConverted].
      destruct (p8_h9_valid_forms_decodable tail Tail) as [tail' TailConverted].
      cbn [p8_h9_convert_text_forms]. rewrite HeadConverted, TailConverted.
      eexists. reflexivity.
  - destruct xs as [|key value tail]; intro Valid.
    + eexists. reflexivity.
    + cbn [p8_d2_valid_fields] in Valid.
      apply andb_true_iff in Valid as [Head Tail].
      apply andb_true_iff in Head as [Key Value].
      unfold p8_d2_text_valid in Key.
      destruct (p8_d1_decode key) as [octets|] eqn:Decode; try discriminate.
      destruct (p8_h9_valid_form_decodable value Value) as [value' ValueConverted].
      destruct (p8_h9_valid_fields_decodable tail Tail) as [tail' TailConverted].
      cbn [p8_h9_convert_text_fields]. rewrite ValueConverted.
      unfold p8_h9_decode_numeric_text at 1. rewrite Decode, TailConverted. eexists. reflexivity.
Qed.

Corollary p8_h9_d2_valid_form_has_unique_numeric_preimage : forall bytes,
  p8_d2_valid_form bytes = true ->
  exists scalars, p8_h9_encode_numeric_form scalars = Some bytes /\
    forall other, p8_h9_encode_numeric_form other = Some bytes -> other = scalars.
Proof.
  intros bytes Valid.
  destruct (p8_h9_valid_form_decodable bytes Valid) as [scalars Decoded].
  change (p8_h9_decode_numeric_form bytes = Some scalars) in Decoded.
  exists scalars. split.
  - now apply p8_h9_d2_numeric_text_roundtrip.
  - intros other Encoded. apply p8_h9_d2_numeric_text_roundtrip in Encoded.
    now rewrite Decoded in Encoded; inversion Encoded.
Qed.

Example p8_h9_d2_nested_text_roundtrip_non_ascii_prefix :
  p8_h9_decode_numeric_form
    (P8D2Record
      (P8D2FieldCons [195; 169]
        (P8D2Ordered (P8D2Cons (P8D2Atom [0; 195; 169]) P8D2Nil))
        (P8D2FieldCons [195; 169; 0]
          (P8D2Unordered (P8D2Cons (P8D2Atom [194; 128]) P8D2Nil))
          P8D2FieldNil))) =
  Some (P8D2Record
    (P8D2FieldCons [233]
      (P8D2Ordered (P8D2Cons (P8D2Atom [0; 233]) P8D2Nil))
      (P8D2FieldCons [233; 0]
        (P8D2Unordered (P8D2Cons (P8D2Atom [128]) P8D2Nil))
        P8D2FieldNil))).
Proof. vm_compute. reflexivity. Qed.

Example p8_h9_d2_bad_nested_record_key_rejected :
  p8_h9_decode_numeric_form
    (P8D2Ordered (P8D2Cons (P8D2Atom [195; 169])
      (P8D2Cons (P8D2Record (P8D2FieldCons [237; 160; 128]
        (P8D2Atom []) P8D2FieldNil)) P8D2Nil))) = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions p8_h9_convert_text_form_inverse.
Print Assumptions p8_h9_convert_text_forms_inverse.
Print Assumptions p8_h9_convert_text_fields_inverse.
Print Assumptions p8_h9_encode_numeric_text_inverse.
Print Assumptions p8_h9_decode_numeric_text_inverse.
Print Assumptions p8_h9_d2_numeric_text_roundtrip.
Print Assumptions p8_h9_valid_form_decodable.
Print Assumptions p8_h9_valid_forms_decodable.
Print Assumptions p8_h9_valid_fields_decodable.
Print Assumptions p8_h9_d2_valid_form_has_unique_numeric_preimage.
Print Assumptions p8_h9_d2_nested_text_roundtrip_non_ascii_prefix.
Print Assumptions p8_h9_d2_bad_nested_record_key_rejected.

End P8H9D2TextRoundtrip.

From Stdlib Require Import Sorting.Sorted Sorting.Permutation.

Section P8H9RecursiveNormalization.

(* Strict insertion retains each entry and rejects comparator equality. *)
Fixpoint p8_h9_insert_strict {A : Type} (compare : A -> A -> comparison)
    (x : A) (xs : list A) : option (list A) :=
  match xs with
  | [] => Some [x]
  | y :: tail =>
      match compare x y with
      | Eq => None
      | Lt => Some (x :: xs)
      | Gt => option_map (cons y) (p8_h9_insert_strict compare x tail)
      end
  end.

Fixpoint p8_h9_sort_strict {A : Type} (compare : A -> A -> comparison)
    (xs : list A) : option (list A) :=
  match xs with
  | [] => Some []
  | x :: tail =>
      match p8_h9_sort_strict compare tail with
      | None => None
      | Some sorted => p8_h9_insert_strict compare x sorted
      end
  end.

Lemma p8_h9_insert_strict_permutation :
  forall A (compare : A -> A -> comparison) x xs ys,
    p8_h9_insert_strict compare x xs = Some ys ->
    Permutation (x :: xs) ys.
Proof.
  intros A compare x xs. induction xs as [|y tail IH]; intros ys H.
  - cbn in H. inversion H. reflexivity.
  - cbn in H. destruct (compare x y); try discriminate.
    + inversion H. reflexivity.
    + destruct (p8_h9_insert_strict compare x tail) as [rest|] eqn:E;
        try discriminate.
      inversion H; subst. eapply Permutation_trans.
      * apply perm_swap.
      * apply perm_skip, IH. reflexivity.
Qed.

Lemma p8_h9_insert_strict_sorted :
  forall A (compare : A -> A -> comparison),
    (forall x y, compare x y = Gt -> compare y x = Lt) ->
    (forall x y z, compare x y = Lt -> compare y z = Lt -> compare x z = Lt) ->
    forall x xs ys,
      StronglySorted (fun a b => compare a b = Lt) xs ->
      p8_h9_insert_strict compare x xs = Some ys ->
      StronglySorted (fun a b => compare a b = Lt) ys.
Proof.
  intros A compare reverse trans x xs.
  induction xs as [|y tail IH]; intros ys Hsorted Hinsert.
  - cbn in Hinsert. inversion Hinsert; subst. repeat constructor.
  - inversion Hsorted as [|? ? Htail Hall]; subst.
    cbn in Hinsert. destruct (compare x y) eqn:E; try discriminate.
    + inversion Hinsert; subst. constructor; [exact Hsorted|].
      constructor; [exact E|].
      eapply Forall_impl; [|exact Hall].
      intros z Hyz. eapply trans; eassumption.
    + destruct (p8_h9_insert_strict compare x tail) as [rest|] eqn:F;
        try discriminate.
      inversion Hinsert; subst. constructor.
      * apply IH; [exact Htail|reflexivity].
      * eapply Permutation_Forall.
        -- eapply p8_h9_insert_strict_permutation. exact F.
        -- constructor; [now apply reverse|exact Hall].
Qed.

Lemma p8_h9_sort_strict_permutation :
  forall A (compare : A -> A -> comparison) xs ys,
    p8_h9_sort_strict compare xs = Some ys -> Permutation xs ys.
Proof.
  intros A compare xs. induction xs as [|x tail IH]; intros ys H.
  - cbn in H. inversion H. reflexivity.
  - cbn in H. destruct (p8_h9_sort_strict compare tail) as [rest|];
      try discriminate.
    eapply Permutation_trans.
    + apply perm_skip, IH. reflexivity.
    + eapply p8_h9_insert_strict_permutation. exact H.
Qed.

Lemma p8_h9_sort_strict_sorted :
  forall A (compare : A -> A -> comparison),
    (forall x y, compare x y = Gt -> compare y x = Lt) ->
    (forall x y z, compare x y = Lt -> compare y z = Lt -> compare x z = Lt) ->
    forall xs ys, p8_h9_sort_strict compare xs = Some ys ->
      StronglySorted (fun a b => compare a b = Lt) ys.
Proof.
  intros A compare reverse trans xs. induction xs as [|x tail IH]; intros ys H.
  - cbn in H. inversion H. constructor.
  - cbn in H. destruct (p8_h9_sort_strict compare tail) as [rest|];
      try discriminate.
    eapply p8_h9_insert_strict_sorted; try eassumption.
    apply IH. reflexivity.
Qed.

Lemma p8_h9_sort_strict_fixed :
  forall A (compare : A -> A -> comparison) xs,
    StronglySorted (fun a b => compare a b = Lt) xs ->
    p8_h9_sort_strict compare xs = Some xs.
Proof.
  intros A compare xs H. induction H as [|x tail Hsorted IH Hall].
  - reflexivity.
  - cbn. rewrite IH. destruct tail as [|y rest]; [reflexivity|].
    inversion Hall as [|? ? Hxy ?]; subst. cbn. now rewrite Hxy.
Qed.

Fixpoint p8_h9_normalizer_members (xs : P8D2Forms) : list P8D2Form :=
  match xs with
  | P8D2Nil => []
  | P8D2Cons x tail => x :: p8_h9_normalizer_members tail
  end.

Fixpoint p8_h9_normalizer_fields (xs : P8D2Fields) :
    list (list nat * P8D2Form) :=
  match xs with
  | P8D2FieldNil => []
  | P8D2FieldCons key value tail =>
      (key, value) :: p8_h9_normalizer_fields tail
  end.

Definition p8_h9_pack_members : list P8D2Form -> P8D2Forms :=
  fold_right P8D2Cons P8D2Nil.

Definition p8_h9_pack_fields : list (list nat * P8D2Form) -> P8D2Fields :=
  fold_right (fun entry => P8D2FieldCons (fst entry) (snd entry)) P8D2FieldNil.

Definition p8_h9_compare_entry_keys
    (a b : list nat * P8D2Form) : comparison :=
  p8_d2_compare_bytes (fst a) (fst b).

Definition p8_h9_valid_entry (entry : list nat * P8D2Form) : Prop :=
  p8_d2_text_valid (fst entry) = true /\ p8_d2_valid_form (snd entry) = true.

Lemma p8_h9_pack_members_inverse : forall xs,
  p8_h9_pack_members (p8_h9_normalizer_members xs) = xs.
Proof. induction xs; cbn; congruence. Qed.

Lemma p8_h9_pack_fields_inverse : forall xs,
  p8_h9_pack_fields (p8_h9_normalizer_fields xs) = xs.
Proof. induction xs; cbn; congruence. Qed.

Lemma p8_h9_pack_members_valid : forall xs,
  p8_d2_valid_forms (p8_h9_pack_members xs) = true <->
  Forall (fun x => p8_d2_valid_form x = true) xs.
Proof.
  induction xs as [|x tail IH]; cbn.
  - split; constructor.
  - rewrite Bool.andb_true_iff, IH. split.
    + intros [Hx Htail]. now constructor.
    + intros H. now inversion H.
Qed.

Lemma p8_h9_pack_fields_valid : forall xs,
  p8_d2_valid_fields (p8_h9_pack_fields xs) = true <->
  Forall p8_h9_valid_entry xs.
Proof.
  induction xs as [|[key value] tail IH]; cbn.
  - split; constructor.
  - rewrite !Bool.andb_true_iff, IH. split.
    + intros [[Hkey Hvalue] Htail]. now constructor.
    + intros H. inversion H as [|? ? [Hkey Hvalue] Htail]; subst. auto.
Qed.

Lemma p8_h9_pack_members_later : forall x xs,
  p8_d2_all_later_less x (p8_h9_pack_members xs) = true <->
  Forall (fun y => p8_d2_compare_form x y = Lt) xs.
Proof.
  intros x xs. induction xs as [|y tail IH]; cbn.
  - split; constructor.
  - rewrite Bool.andb_true_iff, IH.
    unfold p8_d2_less. split.
    + intros [H Htail]. constructor; [|exact Htail].
      now destruct (p8_d2_compare_form x y).
    + intros H. inversion H as [|? ? Hxy Htail]; subst.
      now rewrite Hxy.
Qed.

Lemma p8_h9_pack_fields_later : forall entry xs,
  p8_d2_all_later_keys (fst entry) (p8_h9_pack_fields xs) = true <->
  Forall (fun y => p8_h9_compare_entry_keys entry y = Lt) xs.
Proof.
  intros entry xs. induction xs as [|[key value] tail IH]; cbn.
  - split; constructor.
  - rewrite Bool.andb_true_iff, IH.
    unfold p8_d2_key_less, p8_h9_compare_entry_keys.
    cbn. split.
    + intros [H Htail]. constructor; [|exact Htail].
      change (p8_d2_compare_bytes (fst entry) key = Lt).
      now destruct (p8_d2_compare_bytes (fst entry) key).
    + intros H. inversion H as [|? ? Hxy Htail]; subst.
      cbn in Hxy. now rewrite Hxy.
Qed.

Lemma p8_h9_pack_members_strict : forall xs,
  p8_d2_strict_members (p8_h9_pack_members xs) = true <->
  StronglySorted (fun x y => p8_d2_compare_form x y = Lt) xs.
Proof.
  induction xs as [|x tail IH]; cbn.
  - split; constructor.
  - rewrite Bool.andb_true_iff, p8_h9_pack_members_later, IH. split.
    + intros [Hall Htail]. now constructor.
    + intros H. now inversion H.
Qed.

Lemma p8_h9_pack_fields_strict : forall xs,
  p8_d2_strict_keys (p8_h9_pack_fields xs) = true <->
  StronglySorted (fun x y => p8_h9_compare_entry_keys x y = Lt) xs.
Proof.
  induction xs as [|[key value] tail IH]; cbn.
  - split; constructor.
  - change (p8_d2_all_later_keys (fst (key, value)) (p8_h9_pack_fields tail)
       && p8_d2_strict_keys (p8_h9_pack_fields tail) = true <->
       StronglySorted (fun x y => p8_h9_compare_entry_keys x y = Lt)
         ((key, value) :: tail)).
    rewrite Bool.andb_true_iff, p8_h9_pack_fields_later, IH. split.
    + intros [Hall Htail]. now constructor.
    + intros H. now inversion H.
Qed.

Definition p8_h9_normalize_members_order (xs : P8D2Forms) : option P8D2Forms :=
  option_map p8_h9_pack_members
    (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs)).

Definition p8_h9_normalize_fields_order (xs : P8D2Fields) : option P8D2Fields :=
  option_map p8_h9_pack_fields
    (p8_h9_sort_strict p8_h9_compare_entry_keys (p8_h9_normalizer_fields xs)).

Lemma p8_h9_normalize_members_order_sound : forall xs ys,
  p8_d2_valid_forms xs = true ->
  p8_h9_normalize_members_order xs = Some ys ->
  p8_d2_strict_members ys = true /\ p8_d2_valid_forms ys = true.
Proof.
  intros xs ys Hvalid H.
  unfold p8_h9_normalize_members_order in H.
  destruct (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs))
    as [sorted|] eqn:E; try discriminate.
  inversion H; subst ys. split.
  - apply p8_h9_pack_members_strict. eapply p8_h9_sort_strict_sorted.
    + intros a b Hgt. now rewrite (p8_h9_compare_form_reversal b a), Hgt.
    + exact p8_h9_compare_form_lt_transitive.
    + exact E.
  - apply p8_h9_pack_members_valid. eapply Permutation_Forall.
    + eapply p8_h9_sort_strict_permutation. exact E.
    + apply p8_h9_pack_members_valid. now rewrite p8_h9_pack_members_inverse.
Qed.

Lemma p8_h9_normalize_fields_order_sound : forall xs ys,
  p8_d2_valid_fields xs = true ->
  p8_h9_normalize_fields_order xs = Some ys ->
  p8_d2_strict_keys ys = true /\ p8_d2_valid_fields ys = true.
Proof.
  intros xs ys Hvalid H.
  unfold p8_h9_normalize_fields_order in H.
  destruct (p8_h9_sort_strict p8_h9_compare_entry_keys
    (p8_h9_normalizer_fields xs)) as [sorted|] eqn:E; try discriminate.
  inversion H; subst ys. split.
  - apply p8_h9_pack_fields_strict. eapply p8_h9_sort_strict_sorted.
    + intros a b Hgt. unfold p8_h9_compare_entry_keys in *.
      now rewrite (p8_h9_compare_bytes_reversal (fst b) (fst a)), Hgt.
    + intros a b c. apply p8_h9_compare_bytes_lt_transitive.
    + exact E.
  - apply p8_h9_pack_fields_valid. eapply Permutation_Forall.
    + eapply p8_h9_sort_strict_permutation. exact E.
    + apply p8_h9_pack_fields_valid. now rewrite p8_h9_pack_fields_inverse.
Qed.

Lemma p8_h9_normalize_members_order_fixed : forall xs,
  p8_d2_strict_members xs = true ->
  p8_h9_normalize_members_order xs = Some xs.
Proof.
  intros xs H. unfold p8_h9_normalize_members_order.
  rewrite p8_h9_sort_strict_fixed.
  - cbn. now rewrite p8_h9_pack_members_inverse.
  - apply p8_h9_pack_members_strict. now rewrite p8_h9_pack_members_inverse.
Qed.

Lemma p8_h9_normalize_fields_order_fixed : forall xs,
  p8_d2_strict_keys xs = true ->
  p8_h9_normalize_fields_order xs = Some xs.
Proof.
  intros xs H. unfold p8_h9_normalize_fields_order.
  rewrite p8_h9_sort_strict_fixed.
  - cbn. now rewrite p8_h9_pack_fields_inverse.
  - apply p8_h9_pack_fields_strict. now rewrite p8_h9_pack_fields_inverse.
Qed.

Lemma p8_h9_normalizer_members_pack : forall xs,
  p8_h9_normalizer_members (p8_h9_pack_members xs) = xs.
Proof. induction xs; cbn; congruence. Qed.

Lemma p8_h9_normalizer_fields_pack : forall xs,
  p8_h9_normalizer_fields (p8_h9_pack_fields xs) = xs.
Proof. induction xs as [|[key value] tail IH]; cbn; congruence. Qed.

Theorem p8_h9_normalize_members_order_permutation : forall xs ys,
  p8_h9_normalize_members_order xs = Some ys ->
  Permutation (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys).
Proof.
  intros xs ys H. unfold p8_h9_normalize_members_order in H.
  destruct (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs))
    as [sorted|] eqn:E; try discriminate.
  inversion H; subst. rewrite p8_h9_normalizer_members_pack.
  now apply p8_h9_sort_strict_permutation in E.
Qed.

Theorem p8_h9_normalize_fields_order_permutation : forall xs ys,
  p8_h9_normalize_fields_order xs = Some ys ->
  Permutation (p8_h9_normalizer_fields xs) (p8_h9_normalizer_fields ys).
Proof.
  intros xs ys H. unfold p8_h9_normalize_fields_order in H.
  destruct (p8_h9_sort_strict p8_h9_compare_entry_keys
    (p8_h9_normalizer_fields xs)) as [sorted|] eqn:E; try discriminate.
  inversion H; subst. rewrite p8_h9_normalizer_fields_pack.
  now apply p8_h9_sort_strict_permutation in E.
Qed.

(* Children are normalized before they can be compared at a parent.
   Ordered nodes keep list positions. Record insertion compares keys only. *)
Fixpoint p8_h9_normalize_form (f : P8D2Form) {struct f} : option P8D2Form :=
  match f with
  | P8D2Atom bytes => if p8_d2_text_valid bytes then Some f else None
  | P8D2Ordered xs => option_map P8D2Ordered (p8_h9_normalize_children xs)
  | P8D2Unordered xs =>
      match p8_h9_normalize_children xs with
      | Some children => option_map P8D2Unordered
          (p8_h9_normalize_members_order children)
      | None => None
      end
  | P8D2Record xs =>
      match p8_h9_normalize_values xs with
      | Some entries => option_map P8D2Record
          (p8_h9_normalize_fields_order entries)
      | None => None
      end
  end
with p8_h9_normalize_children (xs : P8D2Forms) {struct xs} : option P8D2Forms :=
  match xs with
  | P8D2Nil => Some P8D2Nil
  | P8D2Cons x tail =>
      match p8_h9_normalize_form x with
      | Some y => option_map (P8D2Cons y) (p8_h9_normalize_children tail)
      | None => None
      end
  end
with p8_h9_normalize_values (xs : P8D2Fields) {struct xs} : option P8D2Fields :=
  match xs with
  | P8D2FieldNil => Some P8D2FieldNil
  | P8D2FieldCons key value tail =>
      if p8_d2_text_valid key then
        match p8_h9_normalize_form value with
        | Some y => option_map (P8D2FieldCons key y) (p8_h9_normalize_values tail)
        | None => None
        end
      else None
  end.

Fixpoint p8_h9_normalize_form_sound (f : P8D2Form) {struct f} :
  forall result, p8_h9_normalize_form f = Some result ->
    p8_d2_valid_form result = true
with p8_h9_normalize_children_sound (xs : P8D2Forms) {struct xs} :
  forall result, p8_h9_normalize_children xs = Some result ->
    p8_d2_valid_forms result = true
with p8_h9_normalize_values_sound (xs : P8D2Fields) {struct xs} :
  forall result, p8_h9_normalize_values xs = Some result ->
    p8_d2_valid_fields result = true.
Proof.
  - destruct f as [bytes|xs|xs|xs]; intros result H; cbn in H.
    + destruct (p8_d2_text_valid bytes) eqn:E; try discriminate.
      inversion H; subst. exact E.
    + destruct (p8_h9_normalize_children xs) as [children|] eqn:E;
        try discriminate.
      inversion H; subst. exact (p8_h9_normalize_children_sound xs _ E).
    + destruct (p8_h9_normalize_children xs) as [children|] eqn:E;
        try discriminate.
      destruct (p8_h9_normalize_members_order children) as [sorted|] eqn:S;
        try discriminate.
      inversion H; subst. cbn. apply Bool.andb_true_iff.
      apply (p8_h9_normalize_members_order_sound children); [|exact S].
      exact (p8_h9_normalize_children_sound xs _ E).
    + destruct (p8_h9_normalize_values xs) as [entries|] eqn:E;
        try discriminate.
      destruct (p8_h9_normalize_fields_order entries) as [sorted|] eqn:S;
        try discriminate.
      inversion H; subst. cbn. apply Bool.andb_true_iff.
      apply (p8_h9_normalize_fields_order_sound entries); [|exact S].
      exact (p8_h9_normalize_values_sound xs _ E).
  - destruct xs as [|x tail]; intros result H; cbn in H.
    + now inversion H.
    + destruct (p8_h9_normalize_form x) as [y|] eqn:E; try discriminate.
      destruct (p8_h9_normalize_children tail) as [rest|] eqn:F; try discriminate.
      inversion H; subst. cbn.
      now rewrite (p8_h9_normalize_form_sound x _ E),
        (p8_h9_normalize_children_sound tail _ F).
  - destruct xs as [|key value tail]; intros result H; cbn in H.
    + now inversion H.
    + destruct (p8_d2_text_valid key) eqn:K; try discriminate.
      destruct (p8_h9_normalize_form value) as [y|] eqn:E; try discriminate.
      destruct (p8_h9_normalize_values tail) as [rest|] eqn:F; try discriminate.
      inversion H; subst. cbn.
      now rewrite K, (p8_h9_normalize_form_sound value _ E),
        (p8_h9_normalize_values_sound tail _ F).
Qed.

Fixpoint p8_h9_normalize_form_fixed (f : P8D2Form) {struct f} :
  p8_d2_valid_form f = true -> p8_h9_normalize_form f = Some f
with p8_h9_normalize_children_fixed (xs : P8D2Forms) {struct xs} :
  p8_d2_valid_forms xs = true -> p8_h9_normalize_children xs = Some xs
with p8_h9_normalize_values_fixed (xs : P8D2Fields) {struct xs} :
  p8_d2_valid_fields xs = true -> p8_h9_normalize_values xs = Some xs.
Proof.
  - destruct f as [bytes|xs|xs|xs]; intro H; cbn in *.
    + now rewrite H.
    + now rewrite (p8_h9_normalize_children_fixed xs H).
    + apply Bool.andb_true_iff in H as [Horder Hvalid].
      rewrite (p8_h9_normalize_children_fixed xs Hvalid).
      now rewrite p8_h9_normalize_members_order_fixed.
    + apply Bool.andb_true_iff in H as [Horder Hvalid].
      rewrite (p8_h9_normalize_values_fixed xs Hvalid).
      now rewrite p8_h9_normalize_fields_order_fixed.
  - destruct xs as [|x tail]; intro H; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in H as [Hx Htail].
    now rewrite (p8_h9_normalize_form_fixed x Hx),
      (p8_h9_normalize_children_fixed tail Htail).
  - destruct xs as [|key value tail]; intro H; cbn in *; [reflexivity|].
    rewrite !Bool.andb_true_iff in H. destruct H as [[Hkey Hvalue] Htail].
    now rewrite Hkey, (p8_h9_normalize_form_fixed value Hvalue),
      (p8_h9_normalize_values_fixed tail Htail).
Qed.

Theorem p8_h9_normalize_exactly_fixed : forall f,
  p8_h9_normalize_form f = Some f <-> p8_d2_valid_form f = true.
Proof.
  split; [apply p8_h9_normalize_form_sound|apply p8_h9_normalize_form_fixed].
Qed.

Theorem p8_h9_normalize_idempotent : forall f result,
  p8_h9_normalize_form f = Some result ->
  p8_h9_normalize_form result = Some result.
Proof.
  intros f result H. apply p8_h9_normalize_form_fixed.
  exact (p8_h9_normalize_form_sound f result H).
Qed.

Example p8_h9_normalize_nested_non_ascii :
  p8_h9_normalize_form
    (P8D2Record
      (P8D2FieldCons [195; 169; 97]
        (P8D2Ordered (P8D2Cons (P8D2Atom [122])
          (P8D2Cons (P8D2Atom [97]) P8D2Nil)))
        (P8D2FieldCons [195; 169]
          (P8D2Unordered (P8D2Cons (P8D2Atom [195; 170])
            (P8D2Cons (P8D2Atom [195; 169]) P8D2Nil))) P8D2FieldNil))) =
  Some (P8D2Record
    (P8D2FieldCons [195; 169]
      (P8D2Unordered (P8D2Cons (P8D2Atom [195; 169])
        (P8D2Cons (P8D2Atom [195; 170]) P8D2Nil)))
      (P8D2FieldCons [195; 169; 97]
        (P8D2Ordered (P8D2Cons (P8D2Atom [122])
          (P8D2Cons (P8D2Atom [97]) P8D2Nil))) P8D2FieldNil))).
Proof. vm_compute. reflexivity. Qed.

Example p8_h9_normalize_rejects_duplicate_after_recursion :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 170] in
  let ab := P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let ba := P8D2Unordered (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  p8_h9_normalize_form (P8D2Unordered (P8D2Cons ab (P8D2Cons ba P8D2Nil)))
  = None.
Proof. vm_compute. reflexivity. Qed.

Example p8_h9_normalize_rejects_malformed_nested_key :
  p8_h9_normalize_form
    (P8D2Ordered (P8D2Cons (P8D2Atom [97])
      (P8D2Cons (P8D2Record (P8D2FieldCons [192; 128]
        (P8D2Atom []) P8D2FieldNil)) P8D2Nil))) = None.
Proof. vm_compute. reflexivity. Qed.

Example p8_h9_normalize_rejects_duplicate_keys_with_distinct_values :
  p8_h9_normalize_form
    (P8D2Record (P8D2FieldCons [195; 169] (P8D2Atom [97])
      (P8D2FieldCons [195; 169] (P8D2Atom [98]) P8D2FieldNil))) = None.
Proof. vm_compute. reflexivity. Qed.

End P8H9RecursiveNormalization.

Print Assumptions p8_h9_insert_strict_permutation.
Print Assumptions p8_h9_insert_strict_sorted.
Print Assumptions p8_h9_sort_strict_permutation.
Print Assumptions p8_h9_sort_strict_sorted.
Print Assumptions p8_h9_sort_strict_fixed.
Print Assumptions p8_h9_pack_members_inverse.
Print Assumptions p8_h9_pack_fields_inverse.
Print Assumptions p8_h9_pack_members_valid.
Print Assumptions p8_h9_pack_fields_valid.
Print Assumptions p8_h9_pack_members_later.
Print Assumptions p8_h9_pack_fields_later.
Print Assumptions p8_h9_pack_members_strict.
Print Assumptions p8_h9_pack_fields_strict.
Print Assumptions p8_h9_normalize_members_order_sound.
Print Assumptions p8_h9_normalize_fields_order_sound.
Print Assumptions p8_h9_normalize_members_order_fixed.
Print Assumptions p8_h9_normalize_fields_order_fixed.
Print Assumptions p8_h9_normalizer_members_pack.
Print Assumptions p8_h9_normalizer_fields_pack.
Print Assumptions p8_h9_normalize_members_order_permutation.
Print Assumptions p8_h9_normalize_fields_order_permutation.
Print Assumptions p8_h9_normalize_form_sound.
Print Assumptions p8_h9_normalize_children_sound.
Print Assumptions p8_h9_normalize_values_sound.
Print Assumptions p8_h9_normalize_form_fixed.
Print Assumptions p8_h9_normalize_children_fixed.
Print Assumptions p8_h9_normalize_values_fixed.
Print Assumptions p8_h9_normalize_exactly_fixed.
Print Assumptions p8_h9_normalize_idempotent.
Print Assumptions p8_h9_normalize_nested_non_ascii.
Print Assumptions p8_h9_normalize_rejects_duplicate_after_recursion.
Print Assumptions p8_h9_normalize_rejects_malformed_nested_key.
Print Assumptions p8_h9_normalize_rejects_duplicate_keys_with_distinct_values.

Section P8H9NormalizationDuplicateCriterion.

(* The sort checks equality of projected keys. For member lists the key
   is the full normalized member. For records it is the field name. *)
Local Lemma p8_h9_insert_strict_fresh :
  forall (A K : Type) (compare : A -> A -> comparison) (key : A -> K),
    (forall x y, compare x y = Eq -> key x = key y) ->
    forall x xs, ~ In (key x) (map key xs) ->
      exists ys, p8_h9_insert_strict compare x xs = Some ys.
Proof.
  intros A K compare key EqKey x xs.
  induction xs as [|y tail IH]; intro Fresh; cbn.
  - eexists. reflexivity.
  - destruct (compare x y) eqn:Cmp.
    + exfalso. apply Fresh. left. symmetry. now apply EqKey.
    + eexists. reflexivity.
    + destruct IH as [ys Inserted].
      { intro Seen. apply Fresh. now right. }
      rewrite Inserted. eexists. reflexivity.
Qed.

Local Lemma p8_h9_strong_order_distinct_keys :
  forall (A K : Type) (compare : A -> A -> comparison) (key : A -> K),
    (forall x y, key x = key y -> compare x y = Eq) ->
    forall xs, StronglySorted (fun x y => compare x y = Lt) xs ->
      NoDup (map key xs).
Proof.
  intros A K compare key KeyEq xs Sorted.
  induction Sorted as [|x tail Sorted IH Later]; cbn.
  - constructor.
  - constructor; [|exact IH]. intro Seen.
    apply in_map_iff in Seen as [y [Same Present]].
    apply Forall_forall with (x := y) in Later; [|exact Present].
    rewrite (KeyEq x y (eq_sym Same)) in Later. discriminate.
Qed.

Theorem p8_h9_sort_strict_succeeds_iff_distinct_keys :
  forall (A K : Type) (compare : A -> A -> comparison) (key : A -> K),
    (forall x y, compare x y = Eq <-> key x = key y) ->
    (forall x y, compare x y = Gt -> compare y x = Lt) ->
    (forall x y z, compare x y = Lt -> compare y z = Lt -> compare x z = Lt) ->
    forall xs, (exists ys, p8_h9_sort_strict compare xs = Some ys) <->
      NoDup (map key xs).
Proof.
  intros A K compare key EqKey Reverse Trans xs. split.
  - intros [ys Sorted].
    assert (Permutation (map key ys) (map key xs)) as Perm.
    { apply Permutation_map, Permutation_sym.
      now apply p8_h9_sort_strict_permutation in Sorted. }
    eapply Permutation_NoDup; [exact Perm|].
    apply (p8_h9_strong_order_distinct_keys A K compare key).
    + intros x y. apply EqKey.
    + eapply p8_h9_sort_strict_sorted; eassumption.
  - induction xs as [|x tail IH]; intro Distinct; cbn.
    + eexists. reflexivity.
    + inversion Distinct as [|? ? Fresh NoDupTail]; subst.
      destruct (IH NoDupTail) as [ys Sorted]. rewrite Sorted.
      apply (p8_h9_insert_strict_fresh A K compare key).
      * intros a b. apply EqKey.
      * intro Seen. apply Fresh. eapply Permutation_in; [|exact Seen].
        apply Permutation_map, Permutation_sym.
        now apply p8_h9_sort_strict_permutation in Sorted.
Qed.

Theorem p8_h9_normalize_members_order_succeeds_iff_distinct :
  forall xs, (exists ys, p8_h9_normalize_members_order xs = Some ys) <->
    NoDup (p8_h9_normalizer_members xs).
Proof.
  intro xs. unfold p8_h9_normalize_members_order.
  assert ((exists ys, p8_h9_sort_strict p8_d2_compare_form
      (p8_h9_normalizer_members xs) = Some ys) <->
    NoDup (p8_h9_normalizer_members xs)) as Sort.
  { assert (forall x y, p8_d2_compare_form x y = Eq <-> x = y) as EqForm.
    { intros x y. split.
      - apply p8_h9_compare_form_eq_reflect.
      - intros ->. apply p8_h9_compare_form_reflexive. }
    assert (forall x y, p8_d2_compare_form x y = Gt ->
      p8_d2_compare_form y x = Lt) as Reverse.
    { intros x y Gt. now rewrite (p8_h9_compare_form_reversal y x), Gt. }
    pose proof (p8_h9_sort_strict_succeeds_iff_distinct_keys
      P8D2Form P8D2Form p8_d2_compare_form (fun x => x) EqForm Reverse
      p8_h9_compare_form_lt_transitive (p8_h9_normalizer_members xs)) as Sort.
    now rewrite map_id in Sort. }
  destruct (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs))
    as [sorted|]; rewrite <- Sort; cbn; split; intros [result Found];
    try discriminate; eexists; reflexivity.
Qed.

Theorem p8_h9_normalize_fields_order_succeeds_iff_distinct_keys :
  forall xs, (exists ys, p8_h9_normalize_fields_order xs = Some ys) <->
    NoDup (map fst (p8_h9_normalizer_fields xs)).
Proof.
  intro xs. unfold p8_h9_normalize_fields_order.
  assert ((exists ys, p8_h9_sort_strict p8_h9_compare_entry_keys
      (p8_h9_normalizer_fields xs) = Some ys) <->
    NoDup (map fst (p8_h9_normalizer_fields xs))) as Sort.
  { apply p8_h9_sort_strict_succeeds_iff_distinct_keys.
    - intros x y. apply p8_h9_compare_bytes_eq_iff.
    - intros x y Gt. unfold p8_h9_compare_entry_keys in *.
      now rewrite (p8_h9_compare_bytes_reversal (fst y) (fst x)), Gt.
    - intros x y z. apply p8_h9_compare_bytes_lt_transitive. }
  destruct (p8_h9_sort_strict p8_h9_compare_entry_keys (p8_h9_normalizer_fields xs))
    as [sorted|]; rewrite <- Sort; cbn; split; intros [result Found];
    try discriminate; eexists; reflexivity.
Qed.

(* Check uniqueness only after recursive normalization of the children.
   Permutations of a nested unordered value may converge to one member. *)
Theorem p8_h9_normalize_unordered_succeeds_iff :
  forall xs, (exists f, p8_h9_normalize_form (P8D2Unordered xs) = Some f) <->
    exists children, p8_h9_normalize_children xs = Some children /\
      NoDup (p8_h9_normalizer_members children).
Proof.
  intro xs. cbn [p8_h9_normalize_form].
  destruct (p8_h9_normalize_children xs) as [children|].
  - split.
    + intros [f Success]. exists children. split; [reflexivity|].
      apply p8_h9_normalize_members_order_succeeds_iff_distinct.
      destruct (p8_h9_normalize_members_order children); try discriminate.
      eexists. reflexivity.
    + intros [ys [Same Distinct]]. inversion Same; subst ys.
      apply p8_h9_normalize_members_order_succeeds_iff_distinct in Distinct.
      destruct Distinct as [sorted Sorted]. rewrite Sorted.
      eexists. reflexivity.
  - split; [intros [f Success]|intros [ys [Success _]]]; discriminate.
Qed.

Theorem p8_h9_normalize_record_succeeds_iff :
  forall xs, (exists f, p8_h9_normalize_form (P8D2Record xs) = Some f) <->
    exists entries, p8_h9_normalize_values xs = Some entries /\
      NoDup (map fst (p8_h9_normalizer_fields entries)).
Proof.
  intro xs. cbn [p8_h9_normalize_form].
  destruct (p8_h9_normalize_values xs) as [entries|].
  - split.
    + intros [f Success]. exists entries. split; [reflexivity|].
      apply p8_h9_normalize_fields_order_succeeds_iff_distinct_keys.
      destruct (p8_h9_normalize_fields_order entries); try discriminate.
      eexists. reflexivity.
    + intros [ys [Same Distinct]]. inversion Same; subst ys.
      apply p8_h9_normalize_fields_order_succeeds_iff_distinct_keys in Distinct.
      destruct Distinct as [sorted Sorted]. rewrite Sorted.
      eexists. reflexivity.
  - split; [intros [f Success]|intros [ys [Success _]]]; discriminate.
Qed.

Example p8_h9_normalize_distinct_non_ascii_keys_with_equal_values :
  let child := P8D2Ordered (P8D2Cons (P8D2Atom [195; 169]) P8D2Nil) in
  p8_h9_normalize_form (P8D2Record
    (P8D2FieldCons [195; 169; 0] child
      (P8D2FieldCons [195; 169] child P8D2FieldNil))) =
  Some (P8D2Record (P8D2FieldCons [195; 169] child
    (P8D2FieldCons [195; 169; 0] child P8D2FieldNil))).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions p8_h9_insert_strict_fresh.
Print Assumptions p8_h9_strong_order_distinct_keys.
Print Assumptions p8_h9_sort_strict_succeeds_iff_distinct_keys.
Print Assumptions p8_h9_normalize_members_order_succeeds_iff_distinct.
Print Assumptions p8_h9_normalize_fields_order_succeeds_iff_distinct_keys.
Print Assumptions p8_h9_normalize_unordered_succeeds_iff.
Print Assumptions p8_h9_normalize_record_succeeds_iff.
Print Assumptions p8_h9_normalize_distinct_non_ascii_keys_with_equal_values.

End P8H9NormalizationDuplicateCriterion.

Section P8H9NormalizationPermutation.

(* A strict ordering fixes the sequence of a successful permutation. *)
Local Lemma p8_h9_sorted_permutation_unique :
  forall A (lt : A -> A -> Prop),
    (forall x y, lt x y -> lt y x -> False) ->
    forall xs ys, StronglySorted lt xs -> StronglySorted lt ys ->
      Permutation xs ys -> xs = ys.
Proof.
  intros A lt Asym xs ys X. revert ys.
  induction X as [|x tail X IH LaterX]; intros [|y rest] Y Perm.
  - reflexivity.
  - apply Permutation_nil in Perm. discriminate.
  - apply Permutation_sym, Permutation_nil in Perm. discriminate.
  - inversion Y as [|? ? SortedRest LaterY]; subst.
    assert (x = y) as Same.
    { destruct (Permutation_in x Perm (or_introl eq_refl)) as [Same|Xin].
      - symmetry. exact Same.
      - destruct (Permutation_in y (Permutation_sym Perm) (or_introl eq_refl))
          as [Same|Yin]; [exact Same|].
        exfalso. apply (Asym x y).
        + apply Forall_forall with (x := y) in LaterX; assumption.
        + apply Forall_forall with (x := x) in LaterY; assumption. }
    subst y. f_equal. apply IH; [exact SortedRest|].
    now apply Permutation_cons_inv in Perm.
Qed.

Local Lemma p8_h9_sort_strict_permutation_agrees :
  forall (A K : Type) (compare : A -> A -> comparison) (key : A -> K),
    (forall x y, compare x y = Eq <-> key x = key y) ->
    (forall x y, compare x y = Gt -> compare y x = Lt) ->
    (forall x y z, compare x y = Lt -> compare y z = Lt -> compare x z = Lt) ->
    (forall x y, compare x y = Lt -> compare y x = Lt -> False) ->
    forall xs ys, Permutation xs ys ->
      p8_h9_sort_strict compare xs = p8_h9_sort_strict compare ys.
Proof.
  intros A K compare key EqKey Reverse Trans Asym xs ys Perm.
  pose proof (p8_h9_sort_strict_succeeds_iff_distinct_keys
    A K compare key EqKey Reverse Trans) as Domain.
  assert ((exists a, p8_h9_sort_strict compare xs = Some a) <->
          (exists b, p8_h9_sort_strict compare ys = Some b)) as Success.
  { rewrite !Domain. split; intro Distinct; eapply Permutation_NoDup;
      [apply Permutation_map; exact Perm | exact Distinct |
       apply Permutation_map, Permutation_sym; exact Perm | exact Distinct]. }
  destruct (p8_h9_sort_strict compare xs) as [a|] eqn:SortX;
    destruct (p8_h9_sort_strict compare ys) as [b|] eqn:SortY; try reflexivity.
  - f_equal. eapply p8_h9_sorted_permutation_unique; [exact Asym| | |].
    + eapply p8_h9_sort_strict_sorted; eassumption.
    + eapply p8_h9_sort_strict_sorted; eassumption.
    + apply p8_h9_sort_strict_permutation in SortX, SortY.
      exact (Permutation_trans (Permutation_sym SortX) (Permutation_trans Perm SortY)).
  - destruct (proj1 Success (ex_intro _ a eq_refl)) as [b H]. discriminate.
  - destruct (proj2 Success (ex_intro _ b eq_refl)) as [a H]. discriminate.
Qed.

Theorem p8_h9_normalize_members_order_permutation_agrees :
  forall xs ys,
    Permutation (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys) ->
    p8_h9_normalize_members_order xs = p8_h9_normalize_members_order ys.
Proof.
  intros xs ys Perm. unfold p8_h9_normalize_members_order. f_equal.
  eapply (p8_h9_sort_strict_permutation_agrees _ _ _ (fun x => x)).
  - intros x y. split.
    + apply p8_h9_compare_form_eq_reflect.
    + intros ->. apply p8_h9_compare_form_reflexive.
  - intros x y Gt. now rewrite (p8_h9_compare_form_reversal y x), Gt.
  - apply p8_h9_compare_form_lt_transitive.
  - intros x y Lt Rlt. rewrite (p8_h9_compare_form_reversal x y), Rlt in Lt.
    discriminate.
  - exact Perm.
Qed.

Theorem p8_h9_normalize_fields_order_permutation_agrees :
  forall xs ys,
    Permutation (p8_h9_normalizer_fields xs) (p8_h9_normalizer_fields ys) ->
    p8_h9_normalize_fields_order xs = p8_h9_normalize_fields_order ys.
Proof.
  intros xs ys Perm. unfold p8_h9_normalize_fields_order. f_equal.
  eapply (p8_h9_sort_strict_permutation_agrees _ _ _ fst).
  - intros x y. apply p8_h9_compare_bytes_eq_iff.
  - intros x y Gt. unfold p8_h9_compare_entry_keys in *.
    now rewrite (p8_h9_compare_bytes_reversal (fst y) (fst x)), Gt.
  - intros x y z. apply p8_h9_compare_bytes_lt_transitive.
  - intros x y Lt Rlt. unfold p8_h9_compare_entry_keys in *.
    rewrite (p8_h9_compare_bytes_reversal (fst x) (fst y)), Rlt in Lt.
    discriminate.
  - exact Perm.
Qed.

Print Assumptions p8_h9_sorted_permutation_unique.
Print Assumptions p8_h9_sort_strict_permutation_agrees.
Print Assumptions p8_h9_normalize_members_order_permutation_agrees.
Print Assumptions p8_h9_normalize_fields_order_permutation_agrees.


(* Lift a partial transformation through a permutation without dropping a
   failed input. The output permutation retains each transformed occurrence. *)
Local Fixpoint p8_h9_collect {A B : Type} (f : A -> option B) (xs : list A) :
    option (list B) :=
  match xs with
  | [] => Some []
  | x :: tail =>
      match f x with
      | None => None
      | Some y => option_map (cons y) (p8_h9_collect f tail)
      end
  end.

Local Lemma p8_h9_collect_permutation :
  forall A B (f : A -> option B) xs ys, Permutation xs ys ->
    forall values, p8_h9_collect f xs = Some values ->
      exists other, p8_h9_collect f ys = Some other /\ Permutation values other.
Proof.
  intros A B f xs ys Perm.
  induction Perm as [|x l r Perm IH|x y tail|l m r LM IHLM MR IHMR];
    intros values Collect.
  - exists values. split; [exact Collect|reflexivity].
  - cbn in *. destruct (f x) as [value|]; try discriminate.
    destruct (p8_h9_collect f l) as [rest|]; try discriminate.
    inversion Collect; subst values.
    destruct (IH rest eq_refl) as [other [Result PermResult]].
    rewrite Result. exists (value :: other). split; [reflexivity|].
    now apply perm_skip.
  - cbn in *. destruct (f x) as [a|], (f y) as [b|]; try discriminate.
    destruct (p8_h9_collect f tail) as [rest|]; try discriminate.
    inversion Collect; subst values.
    exists (a :: b :: rest). split; [reflexivity|apply perm_swap].
  - destruct (IHLM values Collect) as [middle [M PermM]].
    destruct (IHMR middle M) as [other [R PermR]].
    exists other. split; [exact R|]. now transitivity middle.
Qed.

Local Definition p8_h9_normalize_entry (entry : list nat * P8D2Form) :
    option (list nat * P8D2Form) :=
  if p8_d2_text_valid (fst entry)
  then option_map (pair (fst entry)) (p8_h9_normalize_form (snd entry))
  else None.

Local Lemma p8_h9_collect_normalized_children : forall xs,
  p8_h9_collect p8_h9_normalize_form (p8_h9_normalizer_members xs) =
    option_map p8_h9_normalizer_members (p8_h9_normalize_children xs).
Proof.
  induction xs as [|x tail IH]; cbn; [reflexivity|].
  rewrite IH. destruct (p8_h9_normalize_form x),
    (p8_h9_normalize_children tail); reflexivity.
Qed.

Local Lemma p8_h9_collect_normalized_entries : forall xs,
  p8_h9_collect p8_h9_normalize_entry (p8_h9_normalizer_fields xs) =
    option_map p8_h9_normalizer_fields (p8_h9_normalize_values xs).
Proof.
  induction xs as [|key value tail IH]; cbn; [reflexivity|].
  rewrite IH. unfold p8_h9_normalize_entry. cbn.
  destruct (p8_d2_text_valid key), (p8_h9_normalize_form value),
    (p8_h9_normalize_values tail); reflexivity.
Qed.

Theorem p8_h9_normalize_unordered_permutation_agrees :
  forall xs ys,
    Permutation (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys) ->
    p8_h9_normalize_form (P8D2Unordered xs) =
    p8_h9_normalize_form (P8D2Unordered ys).
Proof.
  intros xs ys Perm. cbn [p8_h9_normalize_form].
  pose proof (p8_h9_collect_permutation _ _ p8_h9_normalize_form _ _ Perm)
    as Forward.
  pose proof (p8_h9_collect_permutation _ _ p8_h9_normalize_form _ _
    (Permutation_sym Perm)) as Backward.
  rewrite !p8_h9_collect_normalized_children in Forward, Backward.
  destruct (p8_h9_normalize_children xs) as [children|],
    (p8_h9_normalize_children ys) as [other|]; cbn in Forward, Backward.
  - destruct (Forward _ eq_refl) as [values [Same PermValues]].
    inversion Same; subst values.
    now rewrite (p8_h9_normalize_members_order_permutation_agrees _ _ PermValues).
  - destruct (Forward _ eq_refl) as [values [Same _]]. discriminate.
  - destruct (Backward _ eq_refl) as [values [Same _]]. discriminate.
  - reflexivity.
Qed.

Theorem p8_h9_normalize_record_permutation_agrees :
  forall xs ys,
    Permutation (p8_h9_normalizer_fields xs) (p8_h9_normalizer_fields ys) ->
    p8_h9_normalize_form (P8D2Record xs) = p8_h9_normalize_form (P8D2Record ys).
Proof.
  intros xs ys Perm. cbn [p8_h9_normalize_form].
  pose proof (p8_h9_collect_permutation _ _ p8_h9_normalize_entry _ _ Perm)
    as Forward.
  pose proof (p8_h9_collect_permutation _ _ p8_h9_normalize_entry _ _
    (Permutation_sym Perm)) as Backward.
  rewrite !p8_h9_collect_normalized_entries in Forward, Backward.
  destruct (p8_h9_normalize_values xs) as [entries|],
    (p8_h9_normalize_values ys) as [other|]; cbn in Forward, Backward.
  - destruct (Forward _ eq_refl) as [values [Same PermValues]].
    inversion Same; subst values.
    now rewrite (p8_h9_normalize_fields_order_permutation_agrees _ _ PermValues).
  - destruct (Forward _ eq_refl) as [values [Same _]]. discriminate.
  - destruct (Backward _ eq_refl) as [values [Same _]]. discriminate.
  - reflexivity.
Qed.

Example p8_h9_normalize_record_permutation_retains_value_attachment :
  let a := P8D2Ordered (P8D2Cons (P8D2Atom [195; 169]) P8D2Nil) in
  let b := P8D2Atom [195; 169; 0] in
  let forward := P8D2Record (P8D2FieldCons [195; 169] a
    (P8D2FieldCons [195; 169; 0] b P8D2FieldNil)) in
  let reverse := P8D2Record (P8D2FieldCons [195; 169; 0] b
    (P8D2FieldCons [195; 169] a P8D2FieldNil)) in
  p8_h9_normalize_form reverse = Some forward.
Proof. vm_compute. reflexivity. Qed.

Example p8_h9_normalize_permuted_children_still_reject_duplicate :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let left := P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let right := P8D2Unordered (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  p8_h9_normalize_form (P8D2Unordered (P8D2Cons right
    (P8D2Cons left P8D2Nil))) = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions p8_h9_collect_permutation.
Print Assumptions p8_h9_collect_normalized_children.
Print Assumptions p8_h9_collect_normalized_entries.
Print Assumptions p8_h9_normalize_unordered_permutation_agrees.
Print Assumptions p8_h9_normalize_record_permutation_agrees.
Print Assumptions p8_h9_normalize_record_permutation_retains_value_attachment.
Print Assumptions p8_h9_normalize_permuted_children_still_reject_duplicate.

End P8H9NormalizationPermutation.

Section P8H9NormalizationEquivalence.

(* The allowed rearrangements preserve atom bytes, ordered positions and
   the association between each record key and its value. *)
Inductive p8_h9_rearranged : P8D2Form -> P8D2Form -> Prop :=
| p8_h9_rearranged_atom : forall bytes,
    p8_h9_rearranged (P8D2Atom bytes) (P8D2Atom bytes)
| p8_h9_rearranged_ordered : forall xs ys,
    p8_h9_rearranged_children xs ys ->
    p8_h9_rearranged (P8D2Ordered xs) (P8D2Ordered ys)
| p8_h9_rearranged_unordered_children : forall xs ys,
    p8_h9_rearranged_children xs ys ->
    p8_h9_rearranged (P8D2Unordered xs) (P8D2Unordered ys)
| p8_h9_rearranged_unordered_permutation : forall xs ys,
    Permutation (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys) ->
    p8_h9_rearranged (P8D2Unordered xs) (P8D2Unordered ys)
| p8_h9_rearranged_record_values : forall xs ys,
    p8_h9_rearranged_values xs ys ->
    p8_h9_rearranged (P8D2Record xs) (P8D2Record ys)
| p8_h9_rearranged_record_permutation : forall xs ys,
    Permutation (p8_h9_normalizer_fields xs) (p8_h9_normalizer_fields ys) ->
    p8_h9_rearranged (P8D2Record xs) (P8D2Record ys)
| p8_h9_rearranged_sym : forall left right,
    p8_h9_rearranged left right -> p8_h9_rearranged right left
| p8_h9_rearranged_trans : forall left middle right,
    p8_h9_rearranged left middle -> p8_h9_rearranged middle right ->
    p8_h9_rearranged left right
with p8_h9_rearranged_children : P8D2Forms -> P8D2Forms -> Prop :=
| p8_h9_rearranged_nil : p8_h9_rearranged_children P8D2Nil P8D2Nil
| p8_h9_rearranged_cons : forall x y xs ys,
    p8_h9_rearranged x y -> p8_h9_rearranged_children xs ys ->
    p8_h9_rearranged_children (P8D2Cons x xs) (P8D2Cons y ys)
with p8_h9_rearranged_values : P8D2Fields -> P8D2Fields -> Prop :=
| p8_h9_rearranged_field_nil :
    p8_h9_rearranged_values P8D2FieldNil P8D2FieldNil
| p8_h9_rearranged_field_cons : forall key x y xs ys,
    p8_h9_rearranged x y -> p8_h9_rearranged_values xs ys ->
    p8_h9_rearranged_values (P8D2FieldCons key x xs) (P8D2FieldCons key y ys).

Scheme p8_h9_rearranged_induction := Induction for p8_h9_rearranged Sort Prop
with p8_h9_rearranged_children_induction :=
  Induction for p8_h9_rearranged_children Sort Prop
with p8_h9_rearranged_values_induction :=
  Induction for p8_h9_rearranged_values Sort Prop.
Combined Scheme p8_h9_rearranged_mutual_induction from
  p8_h9_rearranged_induction, p8_h9_rearranged_children_induction,
  p8_h9_rearranged_values_induction.

Local Lemma p8_h9_normalize_rearranged_mutual :
  (forall left right, p8_h9_rearranged left right ->
    p8_h9_normalize_form left = p8_h9_normalize_form right) /\
  (forall xs ys, p8_h9_rearranged_children xs ys ->
    p8_h9_normalize_children xs = p8_h9_normalize_children ys) /\
  (forall xs ys, p8_h9_rearranged_values xs ys ->
    p8_h9_normalize_values xs = p8_h9_normalize_values ys).
Proof.
  apply p8_h9_rearranged_mutual_induction.
  - reflexivity.
  - intros xs ys _ IH. cbn. now rewrite IH.
  - intros xs ys _ IH. cbn. now rewrite IH.
  - apply p8_h9_normalize_unordered_permutation_agrees.
  - intros xs ys _ IH. cbn. now rewrite IH.
  - apply p8_h9_normalize_record_permutation_agrees.
  - intros left right _ IH. symmetry. exact IH.
  - intros left middle right _ First _ Second. exact (eq_trans First Second).
  - reflexivity.
  - intros x y xs ys _ Head _ Tail. cbn. now rewrite Head, Tail.
  - reflexivity.
  - intros key x y xs ys _ Head _ Tail. cbn. now rewrite Head, Tail.
Qed.

Theorem p8_h9_normalize_rearranged : forall left right,
  p8_h9_rearranged left right ->
  p8_h9_normalize_form left = p8_h9_normalize_form right.
Proof. exact (proj1 p8_h9_normalize_rearranged_mutual). Qed.

Local Lemma p8_h9_normalize_members_order_rearranges : forall xs ys,
  p8_h9_normalize_members_order xs = Some ys ->
  Permutation (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys).
Proof.
  intros xs ys H. unfold p8_h9_normalize_members_order in H.
  destruct (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs))
    as [sorted|] eqn:Sort; try discriminate.
  inversion H; subst ys. rewrite p8_h9_normalizer_members_pack.
  now apply p8_h9_sort_strict_permutation in Sort.
Qed.

Local Lemma p8_h9_normalize_fields_order_rearranges : forall xs ys,
  p8_h9_normalize_fields_order xs = Some ys ->
  Permutation (p8_h9_normalizer_fields xs) (p8_h9_normalizer_fields ys).
Proof.
  intros xs ys H. unfold p8_h9_normalize_fields_order in H.
  destruct (p8_h9_sort_strict p8_h9_compare_entry_keys (p8_h9_normalizer_fields xs))
    as [sorted|] eqn:Sort; try discriminate.
  inversion H; subst ys. rewrite p8_h9_normalizer_fields_pack.
  now apply p8_h9_sort_strict_permutation in Sort.
Qed.

Local Fixpoint p8_h9_normalize_form_rearranges (f : P8D2Form) {struct f} :
  forall result, p8_h9_normalize_form f = Some result ->
    p8_h9_rearranged f result
with p8_h9_normalize_children_rearranges (xs : P8D2Forms) {struct xs} :
  forall result, p8_h9_normalize_children xs = Some result ->
    p8_h9_rearranged_children xs result
with p8_h9_normalize_values_rearranges (xs : P8D2Fields) {struct xs} :
  forall result, p8_h9_normalize_values xs = Some result ->
    p8_h9_rearranged_values xs result.
Proof.
  - destruct f as [bytes|xs|xs|xs]; intros result H; cbn in H.
    + destruct (p8_d2_text_valid bytes); [|discriminate].
      inversion H. apply p8_h9_rearranged_atom.
    + destruct (p8_h9_normalize_children xs) as [children|] eqn:Children;
        [|discriminate].
      inversion H; subst result. apply p8_h9_rearranged_ordered.
      now apply p8_h9_normalize_children_rearranges.
    + destruct (p8_h9_normalize_children xs) as [children|] eqn:Children;
        [|discriminate].
      destruct (p8_h9_normalize_members_order children) as [sorted|] eqn:Sort;
        [|discriminate].
      inversion H; subst result.
      apply p8_h9_rearranged_trans with (middle := P8D2Unordered children).
      * apply p8_h9_rearranged_unordered_children.
        now apply p8_h9_normalize_children_rearranges.
      * apply p8_h9_rearranged_unordered_permutation.
        now apply p8_h9_normalize_members_order_rearranges.
    + destruct (p8_h9_normalize_values xs) as [entries|] eqn:Entries;
        [|discriminate].
      destruct (p8_h9_normalize_fields_order entries) as [sorted|] eqn:Sort;
        [|discriminate].
      inversion H; subst result.
      apply p8_h9_rearranged_trans with (middle := P8D2Record entries).
      * apply p8_h9_rearranged_record_values.
        now apply p8_h9_normalize_values_rearranges.
      * apply p8_h9_rearranged_record_permutation.
        now apply p8_h9_normalize_fields_order_rearranges.
  - destruct xs as [|x tail]; intros result H; cbn in H.
    + inversion H. apply p8_h9_rearranged_nil.
    + destruct (p8_h9_normalize_form x) as [y|] eqn:Head; [|discriminate].
      destruct (p8_h9_normalize_children tail) as [ys|] eqn:Tail;
        [|discriminate].
      inversion H; subst result. apply p8_h9_rearranged_cons.
      * now apply p8_h9_normalize_form_rearranges.
      * now apply p8_h9_normalize_children_rearranges.
  - destruct xs as [|key x tail]; intros result H; cbn in H.
    + inversion H. apply p8_h9_rearranged_field_nil.
    + destruct (p8_d2_text_valid key); [|discriminate].
      destruct (p8_h9_normalize_form x) as [y|] eqn:Head; [|discriminate].
      destruct (p8_h9_normalize_values tail) as [ys|] eqn:Tail;
        [|discriminate].
      inversion H; subst result. apply p8_h9_rearranged_field_cons.
      * now apply p8_h9_normalize_form_rearranges.
      * now apply p8_h9_normalize_values_rearranges.
Qed.

(* On a successful input, its normal result is a complete invariant. *)
Theorem p8_h9_normalize_result_iff_rearranged : forall left right result,
  p8_h9_normalize_form left = Some result ->
  (p8_h9_normalize_form right = Some result <-> p8_h9_rearranged left right).
Proof.
  intros left right result Left. split.
  - intro Right. apply p8_h9_rearranged_trans with (middle := result).
    + now apply p8_h9_normalize_form_rearranges.
    + apply p8_h9_rearranged_sym. now apply p8_h9_normalize_form_rearranges.
  - intro Related. now rewrite <- (p8_h9_normalize_rearranged _ _ Related).
Qed.

Example p8_h9_normalize_rearranged_nested_record :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let left := P8D2Unordered (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  let right := P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let wrap x := P8D2Ordered
    (P8D2Cons (P8D2Record (P8D2FieldCons [195; 169] x P8D2FieldNil)) P8D2Nil) in
  p8_h9_rearranged (wrap left) (wrap right).
Proof.
  cbn. apply p8_h9_rearranged_ordered, p8_h9_rearranged_cons.
  - apply p8_h9_rearranged_record_values, p8_h9_rearranged_field_cons.
    + apply p8_h9_rearranged_unordered_permutation. cbn. apply perm_swap.
    + apply p8_h9_rearranged_field_nil.
  - apply p8_h9_rearranged_nil.
Qed.

Example p8_h9_normalize_ordered_positions_cannot_be_rearranged :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  ~ p8_h9_rearranged (P8D2Ordered (P8D2Cons a (P8D2Cons b P8D2Nil)))
    (P8D2Ordered (P8D2Cons b (P8D2Cons a P8D2Nil))).
Proof.
  cbn. intro Related. apply p8_h9_normalize_rearranged in Related.
  vm_compute in Related. discriminate.
Qed.

Print Assumptions p8_h9_normalize_rearranged_mutual.
Print Assumptions p8_h9_normalize_rearranged.
Print Assumptions p8_h9_normalize_members_order_rearranges.
Print Assumptions p8_h9_normalize_fields_order_rearranges.
Print Assumptions p8_h9_normalize_form_rearranges.
Print Assumptions p8_h9_normalize_children_rearranges.
Print Assumptions p8_h9_normalize_values_rearranges.
Print Assumptions p8_h9_normalize_result_iff_rearranged.
Print Assumptions p8_h9_normalize_rearranged_nested_record.
Print Assumptions p8_h9_normalize_ordered_positions_cannot_be_rearranged.

End P8H9NormalizationEquivalence.

Section P8H9NormalizationDomain.

(* A declarative domain on the original input. Unordered members must be
   distinct modulo rearrangement, while record keys must be distinct as bytes.
   Neither condition depends on the output of the normalizer. *)
Fixpoint p8_h9_normalizable_form (f : P8D2Form) : Prop :=
  match f with
  | P8D2Atom bytes => p8_d2_text_valid bytes = true
  | P8D2Ordered xs => p8_h9_normalizable_children xs
  | P8D2Unordered xs =>
      p8_h9_normalizable_children xs /\
      StronglySorted (fun x y => ~ p8_h9_rearranged x y)
        (p8_h9_normalizer_members xs)
  | P8D2Record xs =>
      p8_h9_normalizable_values xs /\
      NoDup (map fst (p8_h9_normalizer_fields xs))
  end
with p8_h9_normalizable_children (xs : P8D2Forms) : Prop :=
  match xs with
  | P8D2Nil => True
  | P8D2Cons x tail =>
      p8_h9_normalizable_form x /\ p8_h9_normalizable_children tail
  end
with p8_h9_normalizable_values (xs : P8D2Fields) : Prop :=
  match xs with
  | P8D2FieldNil => True
  | P8D2FieldCons key x tail =>
      p8_d2_text_valid key = true /\ p8_h9_normalizable_form x /\
      p8_h9_normalizable_values tail
  end.

Local Lemma p8_h9_normalize_children_pointwise : forall xs ys,
  p8_h9_normalize_children xs = Some ys ->
  Forall2 (fun x y => p8_h9_normalize_form x = Some y)
    (p8_h9_normalizer_members xs) (p8_h9_normalizer_members ys).
Proof.
  induction xs as [|x tail IH]; intros ys Success; cbn in Success.
  - inversion Success. constructor.
  - destruct (p8_h9_normalize_form x) as [y|] eqn:Head; [|discriminate].
    destruct (p8_h9_normalize_children tail) as [rest|] eqn:Tail;
      [|discriminate].
    inversion Success; subst ys. constructor; [exact Head|].
    now apply IH.
Qed.

Local Lemma p8_h9_normalized_member_absent : forall xs ys,
  Forall2 (fun x y => p8_h9_normalize_form x = Some y) xs ys ->
  forall x y, p8_h9_normalize_form x = Some y ->
    (Forall (fun later => ~ p8_h9_rearranged x later) xs <-> ~ In y ys).
Proof.
  intros xs ys Pointwise.
  induction Pointwise as [|z w zs ws Head Tail IH]; intros x y Normal.
  - cbn. split; intro; [tauto|constructor].
  - assert (p8_h9_rearranged x z <-> w = y) as Same.
    { rewrite <- (p8_h9_normalize_result_iff_rearranged x z y Normal), Head.
      split; [now intros [=]|now intros ->]. }
    rewrite Forall_cons_iff, Same, (IH x y Normal). cbn. tauto.
Qed.

Local Lemma p8_h9_normalized_members_distinct : forall xs ys,
  Forall2 (fun x y => p8_h9_normalize_form x = Some y) xs ys ->
  (NoDup ys <-> StronglySorted (fun x y => ~ p8_h9_rearranged x y) xs).
Proof.
  intros xs ys Pointwise.
  induction Pointwise as [|x y xs ys Head Tail IH].
  - split; intro; constructor.
  - pose proof (p8_h9_normalized_member_absent xs ys Tail x y Head) as Absent.
    split; intro Distinct.
    + inversion Distinct; subst. constructor.
      * now apply IH.
      * now apply Absent.
    + apply StronglySorted_inv in Distinct as [Sorted Fresh]. constructor.
      * now apply Absent.
      * now apply IH.
Qed.

Local Lemma p8_h9_normalize_values_keys : forall xs ys,
  p8_h9_normalize_values xs = Some ys ->
  map fst (p8_h9_normalizer_fields ys) = map fst (p8_h9_normalizer_fields xs).
Proof.
  induction xs as [|key x tail IH]; intros ys Success; cbn in Success.
  - now inversion Success.
  - destruct (p8_d2_text_valid key); [|discriminate].
    destruct (p8_h9_normalize_form x) as [y|]; [|discriminate].
    destruct (p8_h9_normalize_values tail) as [rest|] eqn:Tail; [|discriminate].
    inversion Success; subst ys. cbn. f_equal. now apply IH.
Qed.

Fixpoint p8_h9_normalize_form_domain (f : P8D2Form) {struct f} :
  (exists result, p8_h9_normalize_form f = Some result) <->
  p8_h9_normalizable_form f
with p8_h9_normalize_children_domain (xs : P8D2Forms) {struct xs} :
  (exists result, p8_h9_normalize_children xs = Some result) <->
  p8_h9_normalizable_children xs
with p8_h9_normalize_values_domain (xs : P8D2Fields) {struct xs} :
  (exists result, p8_h9_normalize_values xs = Some result) <->
  p8_h9_normalizable_values xs.
Proof.
  - destruct f as [bytes|xs|xs|xs].
    + cbn. destruct (p8_d2_text_valid bytes).
      * split; intro; [reflexivity|eexists; reflexivity].
      * split; [intros [? Success]|intro Success]; discriminate.
    + cbn. rewrite <- (p8_h9_normalize_children_domain xs).
      destruct (p8_h9_normalize_children xs);
        split; intros [? Success]; try discriminate; eexists; reflexivity.
    + cbn [p8_h9_normalizable_form].
      rewrite p8_h9_normalize_unordered_succeeds_iff,
        <- (p8_h9_normalize_children_domain xs).
      split.
      * intros [children [Success Distinct]]. split; [now exists children|].
        apply (p8_h9_normalized_members_distinct _ _
          (p8_h9_normalize_children_pointwise _ _ Success)). exact Distinct.
      * intros [[children Success] Distinct]. exists children. split; [exact Success|].
        apply (p8_h9_normalized_members_distinct _ _
          (p8_h9_normalize_children_pointwise _ _ Success)). exact Distinct.
    + cbn [p8_h9_normalizable_form].
      rewrite p8_h9_normalize_record_succeeds_iff,
        <- (p8_h9_normalize_values_domain xs).
      split.
      * intros [entries [Success Distinct]]. split; [now exists entries|].
        now rewrite <- (p8_h9_normalize_values_keys _ _ Success).
      * intros [[entries Success] Distinct]. exists entries. split; [exact Success|].
        now rewrite (p8_h9_normalize_values_keys _ _ Success).
  - destruct xs as [|x tail]; cbn.
    + split; intro; [exact I|eexists; reflexivity].
    + rewrite <- (p8_h9_normalize_form_domain x),
        <- (p8_h9_normalize_children_domain tail).
      destruct (p8_h9_normalize_form x), (p8_h9_normalize_children tail);
        cbn; split.
      all: try solve [intros [? Success]; try discriminate;
        split; eexists; reflexivity].
      all: intros [[? Head] [? Tail]]; try discriminate; eexists; reflexivity.
  - destruct xs as [|key x tail]; cbn.
    + split; intro; [exact I|eexists; reflexivity].
    + rewrite <- (p8_h9_normalize_form_domain x),
        <- (p8_h9_normalize_values_domain tail).
      destruct (p8_d2_text_valid key), (p8_h9_normalize_form x),
        (p8_h9_normalize_values tail); cbn; split.
      all: first
        [ solve [intros [result Success]; discriminate Success]
        | solve [intros [Valid [[y Head] [ys Tail]]]; discriminate]
        | solve [intros [result Success]; split;
                 [reflexivity|split; eexists; reflexivity]]
        | solve [intros [Valid [[y Head] [ys Tail]]]; eexists; reflexivity] ].
Qed.

Theorem p8_h9_normalize_refusal_iff : forall f,
  p8_h9_normalize_form f = None <-> ~ p8_h9_normalizable_form f.
Proof.
  intro f. rewrite <- (p8_h9_normalize_form_domain f).
  destruct (p8_h9_normalize_form f) as [result|]; split.
  - discriminate.
  - intros Refusal. exfalso. apply Refusal. now exists result.
  - intros _ [result Success]. discriminate.
  - reflexivity.
Qed.

Theorem p8_h9_normalize_valid_representative : forall f result,
  p8_h9_normalize_form f = Some result <->
  p8_d2_valid_form result = true /\ p8_h9_rearranged f result.
Proof.
  intros f result. split.
  - intro Success. split.
    + now apply p8_h9_normalize_form_sound in Success.
    + apply (p8_h9_normalize_result_iff_rearranged f result result Success).
      now apply p8_h9_normalize_idempotent in Success.
  - intros [Valid Related]. rewrite (p8_h9_normalize_rearranged _ _ Related).
    now apply p8_h9_normalize_form_fixed.
Qed.

Example p8_h9_normalizable_non_ascii_prefix_keys_and_ordered_repetition :
  let atom := P8D2Atom [195; 169] in
  let value := P8D2Ordered (P8D2Cons atom (P8D2Cons atom P8D2Nil)) in
  p8_h9_normalizable_form (P8D2Record
    (P8D2FieldCons [195; 169; 0] value
      (P8D2FieldCons [195; 169] value P8D2FieldNil))).
Proof.
  cbn. split.
  - repeat split; reflexivity.
  - constructor.
    + cbn. intros [Same|Absent]; [discriminate|contradiction].
    + constructor; [cbn; tauto|constructor].
Qed.

Example p8_h9_normalizable_rejects_rearranged_nested_members :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let wrap xs := P8D2Record
    (P8D2FieldCons [0] (P8D2Unordered xs) P8D2FieldNil) in
  let left := wrap (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let right := wrap (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  ~ p8_h9_normalizable_form (P8D2Unordered
    (P8D2Cons left (P8D2Cons right P8D2Nil))).
Proof.
  cbn zeta. intros [_ Distinct].
  apply StronglySorted_inv in Distinct as [_ Fresh].
  apply Forall_cons_iff in Fresh as [Different _]. apply Different.
  apply p8_h9_rearranged_record_values, p8_h9_rearranged_field_cons.
  - apply p8_h9_rearranged_unordered_permutation. cbn. apply perm_swap.
  - apply p8_h9_rearranged_field_nil.
Qed.

Print Assumptions p8_h9_normalize_children_pointwise.
Print Assumptions p8_h9_normalized_member_absent.
Print Assumptions p8_h9_normalized_members_distinct.
Print Assumptions p8_h9_normalize_values_keys.
Print Assumptions p8_h9_normalize_form_domain.
Print Assumptions p8_h9_normalize_children_domain.
Print Assumptions p8_h9_normalize_values_domain.
Print Assumptions p8_h9_normalize_refusal_iff.
Print Assumptions p8_h9_normalize_valid_representative.
Print Assumptions p8_h9_normalizable_non_ascii_prefix_keys_and_ordered_repetition.
Print Assumptions p8_h9_normalizable_rejects_rearranged_nested_members.

End P8H9NormalizationDomain.

Section P8H9CanonicalComparison.

(* Compare the unique valid representatives of normalizable D2 forms. *)
Definition p8_h9_compare_normalized (left right : P8D2Form) :
  option comparison :=
  match p8_h9_normalize_form left, p8_h9_normalize_form right with
  | Some x, Some y => Some (p8_d2_compare_form x y)
  | _, _ => None
  end.

Theorem p8_h9_compare_normalized_domain : forall left right,
  (exists order, p8_h9_compare_normalized left right = Some order) <->
  p8_h9_normalizable_form left /\ p8_h9_normalizable_form right.
Proof.
  intros left right. unfold p8_h9_compare_normalized.
  rewrite <- (p8_h9_normalize_form_domain left),
    <- (p8_h9_normalize_form_domain right).
  destruct (p8_h9_normalize_form left), (p8_h9_normalize_form right);
    split.
  all: first
    [ solve [intros [order H]; discriminate H]
    | solve [intros [[x H] _]; discriminate H]
    | solve [intros [_ [y H]]; discriminate H]
    | solve [intros _; split; eexists; reflexivity]
    | solve [intros _; eexists; reflexivity] ].
Qed.

Theorem p8_h9_compare_normalized_refusal : forall left right,
  p8_h9_compare_normalized left right = None <->
  ~ (p8_h9_normalizable_form left /\ p8_h9_normalizable_form right).
Proof.
  intros left right. rewrite <- p8_h9_compare_normalized_domain.
  destruct (p8_h9_compare_normalized left right); split.
  - discriminate.
  - intros NoOrder. exfalso. apply NoOrder. eexists. reflexivity.
  - intros _ [order H]. discriminate H.
  - reflexivity.
Qed.

Theorem p8_h9_compare_normalized_rearranged : forall left left' right right',
  p8_h9_rearranged left left' -> p8_h9_rearranged right right' ->
  p8_h9_compare_normalized left right = p8_h9_compare_normalized left' right'.
Proof.
  intros left left' right right' Left Right.
  unfold p8_h9_compare_normalized.
  now rewrite (p8_h9_normalize_rearranged _ _ Left),
    (p8_h9_normalize_rearranged _ _ Right).
Qed.

Theorem p8_h9_compare_normalized_valid : forall left right,
  p8_d2_valid_form left = true -> p8_d2_valid_form right = true ->
  p8_h9_compare_normalized left right = Some (p8_d2_compare_form left right).
Proof.
  intros left right Left Right. unfold p8_h9_compare_normalized.
  now rewrite (p8_h9_normalize_form_fixed _ Left),
    (p8_h9_normalize_form_fixed _ Right).
Qed.

Theorem p8_h9_compare_normalized_eq_iff : forall left right,
  p8_h9_compare_normalized left right = Some Eq <->
  p8_h9_normalizable_form left /\ p8_h9_rearranged left right.
Proof.
  intros left right. unfold p8_h9_compare_normalized.
  rewrite <- (p8_h9_normalize_form_domain left).
  destruct (p8_h9_normalize_form left) as [x|] eqn:Left.
  - rewrite <- (p8_h9_normalize_result_iff_rearranged _ _ _ Left).
    split.
    + destruct (p8_h9_normalize_form right) as [y|]; [|discriminate].
      intros H. injection H as Compare.
      apply p8_h9_compare_form_eq_reflect in Compare. subst y.
      split; [eexists |]; reflexivity.
    + intros [_ Right]. now rewrite Right, p8_h9_compare_form_reflexive.
  - split; [discriminate | intros [[x H] _]; discriminate H].
Qed.

Theorem p8_h9_compare_normalized_reversal : forall left right,
  p8_h9_compare_normalized left right =
    option_map p8_h9_reverse_compare (p8_h9_compare_normalized right left).
Proof.
  intros left right. unfold p8_h9_compare_normalized.
  destruct (p8_h9_normalize_form left), (p8_h9_normalize_form right);
    cbn; try reflexivity.
  now rewrite p8_h9_compare_form_reversal.
Qed.

Theorem p8_h9_compare_normalized_lt_transitive : forall left middle right,
  p8_h9_compare_normalized left middle = Some Lt ->
  p8_h9_compare_normalized middle right = Some Lt ->
  p8_h9_compare_normalized left right = Some Lt.
Proof.
  intros left middle right. unfold p8_h9_compare_normalized.
  destruct (p8_h9_normalize_form left), (p8_h9_normalize_form middle),
    (p8_h9_normalize_form right); try (intros; discriminate).
  intros First Second. injection First as First. injection Second as Second.
  f_equal. eapply p8_h9_compare_form_lt_transitive; eassumption.
Qed.

Example p8_h9_compare_normalized_nested_prefix :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let wrap xs := P8D2Record
    (P8D2FieldCons [240; 144; 128; 128] xs P8D2FieldNil) in
  let ab := P8D2Cons a (P8D2Cons b P8D2Nil) in
  let ba := P8D2Cons b (P8D2Cons a P8D2Nil) in
  p8_h9_compare_normalized (wrap (P8D2Unordered ab))
    (wrap (P8D2Unordered ba)) = Some Eq /\
  p8_h9_compare_normalized (wrap (P8D2Ordered ab))
    (wrap (P8D2Ordered ba)) = Some Lt.
Proof. split; reflexivity. Qed.

Example p8_h9_compare_normalized_refuses_duplicate_class :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let ab := P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let ba := P8D2Unordered (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  let duplicate := P8D2Unordered (P8D2Cons ab (P8D2Cons ba P8D2Nil)) in
  p8_h9_compare_normalized duplicate duplicate = None.
Proof. reflexivity. Qed.

Print Assumptions p8_h9_compare_normalized_domain.
Print Assumptions p8_h9_compare_normalized_refusal.
Print Assumptions p8_h9_compare_normalized_rearranged.
Print Assumptions p8_h9_compare_normalized_valid.
Print Assumptions p8_h9_compare_normalized_eq_iff.
Print Assumptions p8_h9_compare_normalized_reversal.
Print Assumptions p8_h9_compare_normalized_lt_transitive.
Print Assumptions p8_h9_compare_normalized_nested_prefix.
Print Assumptions p8_h9_compare_normalized_refuses_duplicate_class.

End P8H9CanonicalComparison.

Section P8H9TextEmbedding.

(* Apply one text transformation to every atom and key, retaining the
   constructor, member position, and key-value attachment. *)
Fixpoint p8_h9_map_text (embed : list nat -> list nat) (f : P8D2Form) :
    P8D2Form :=
  match f with
  | P8D2Atom bytes => P8D2Atom (embed bytes)
  | P8D2Ordered xs => P8D2Ordered (p8_h9_map_member_text embed xs)
  | P8D2Unordered xs => P8D2Unordered (p8_h9_map_member_text embed xs)
  | P8D2Record xs => P8D2Record (p8_h9_map_field_text embed xs)
  end
with p8_h9_map_member_text (embed : list nat -> list nat) (xs : P8D2Forms) :
    P8D2Forms :=
  match xs with
  | P8D2Nil => P8D2Nil
  | P8D2Cons x tail =>
      P8D2Cons (p8_h9_map_text embed x) (p8_h9_map_member_text embed tail)
  end
with p8_h9_map_field_text (embed : list nat -> list nat) (xs : P8D2Fields) :
    P8D2Fields :=
  match xs with
  | P8D2FieldNil => P8D2FieldNil
  | P8D2FieldCons key value tail =>
      P8D2FieldCons (embed key) (p8_h9_map_text embed value)
        (p8_h9_map_field_text embed tail)
  end.

Local Lemma p8_h9_insert_strict_map :
  forall (A B : Type) (f : A -> B) compareA compareB,
    (forall x y, compareB (f x) (f y) = compareA x y) ->
    forall x xs,
      p8_h9_insert_strict compareB (f x) (map f xs) =
      option_map (map f) (p8_h9_insert_strict compareA x xs).
Proof.
  intros A B f compareA compareB Compare x xs.
  induction xs as [|y tail IH]; [reflexivity|].
  cbn [map p8_h9_insert_strict]. rewrite Compare.
  destruct (compareA x y); try reflexivity.
  rewrite IH. destruct (p8_h9_insert_strict compareA x tail); reflexivity.
Qed.

Local Lemma p8_h9_sort_strict_map :
  forall (A B : Type) (f : A -> B) compareA compareB,
    (forall x y, compareB (f x) (f y) = compareA x y) ->
    forall xs,
      p8_h9_sort_strict compareB (map f xs) =
      option_map (map f) (p8_h9_sort_strict compareA xs).
Proof.
  intros A B f compareA compareB Compare xs.
  induction xs as [|x tail IH]; [reflexivity|].
  cbn [map p8_h9_sort_strict]. rewrite IH.
  destruct (p8_h9_sort_strict compareA tail); [|reflexivity].
  now apply p8_h9_insert_strict_map.
Qed.

Context (embed : list nat -> list nat).
Hypothesis EmbedOrder : forall x y,
  p8_d2_compare_bytes (embed x) (embed y) = p8_d2_compare_bytes x y.

Fixpoint p8_h9_compare_mapped_text (x : P8D2Form) {struct x} :
  forall y, p8_d2_compare_form (p8_h9_map_text embed x)
    (p8_h9_map_text embed y) = p8_d2_compare_form x y
with p8_h9_compare_mapped_member_text (xs : P8D2Forms) {struct xs} :
  forall ys, p8_d2_compare_forms (p8_h9_map_member_text embed xs)
    (p8_h9_map_member_text embed ys) = p8_d2_compare_forms xs ys
with p8_h9_compare_mapped_field_text (xs : P8D2Fields) {struct xs} :
  forall ys, p8_d2_compare_fields (p8_h9_map_field_text embed xs)
    (p8_h9_map_field_text embed ys) = p8_d2_compare_fields xs ys.
Proof.
  - destruct x, y; cbn; try reflexivity.
    + apply EmbedOrder.
    + apply p8_h9_compare_mapped_member_text.
    + apply p8_h9_compare_mapped_member_text.
    + apply p8_h9_compare_mapped_field_text.
  - destruct xs as [|x tail], ys as [|y rest]; cbn; try reflexivity.
    now rewrite (p8_h9_compare_mapped_text x y),
      (p8_h9_compare_mapped_member_text tail rest).
  - destruct xs as [|key x tail], ys as [|key' y rest]; cbn; try reflexivity.
    now rewrite EmbedOrder, (p8_h9_compare_mapped_text x y),
      (p8_h9_compare_mapped_field_text tail rest).
Qed.

Local Definition p8_h9_map_entry_text (entry : list nat * P8D2Form) :=
  (embed (fst entry), p8_h9_map_text embed (snd entry)).

Local Lemma p8_h9_normalizer_members_map : forall xs,
  p8_h9_normalizer_members (p8_h9_map_member_text embed xs) =
  map (p8_h9_map_text embed) (p8_h9_normalizer_members xs).
Proof. induction xs; cbn; f_equal; assumption. Qed.

Local Lemma p8_h9_normalizer_fields_map : forall xs,
  p8_h9_normalizer_fields (p8_h9_map_field_text embed xs) =
  map p8_h9_map_entry_text (p8_h9_normalizer_fields xs).
Proof. induction xs; cbn; f_equal; assumption. Qed.

Local Lemma p8_h9_pack_members_map : forall xs,
  p8_h9_pack_members (map (p8_h9_map_text embed) xs) =
  p8_h9_map_member_text embed (p8_h9_pack_members xs).
Proof.
  unfold p8_h9_pack_members.
  induction xs as [|x tail IH]; [reflexivity|].
  cbn. now rewrite IH.
Qed.

Local Lemma p8_h9_pack_fields_map : forall xs,
  p8_h9_pack_fields (map p8_h9_map_entry_text xs) =
  p8_h9_map_field_text embed (p8_h9_pack_fields xs).
Proof.
  unfold p8_h9_pack_fields.
  induction xs as [|[key value] tail IH]; [reflexivity|].
  cbn. now rewrite IH.
Qed.

Local Lemma p8_h9_normalize_members_order_map : forall xs,
  p8_h9_normalize_members_order (p8_h9_map_member_text embed xs) =
  option_map (p8_h9_map_member_text embed) (p8_h9_normalize_members_order xs).
Proof.
  intro xs. unfold p8_h9_normalize_members_order.
  rewrite p8_h9_normalizer_members_map.
  rewrite (p8_h9_sort_strict_map _ _ (p8_h9_map_text embed)
    p8_d2_compare_form p8_d2_compare_form p8_h9_compare_mapped_text).
  destruct (p8_h9_sort_strict p8_d2_compare_form (p8_h9_normalizer_members xs));
    cbn; [now rewrite p8_h9_pack_members_map|reflexivity].
Qed.

Local Lemma p8_h9_normalize_fields_order_map : forall xs,
  p8_h9_normalize_fields_order (p8_h9_map_field_text embed xs) =
  option_map (p8_h9_map_field_text embed) (p8_h9_normalize_fields_order xs).
Proof.
  intro xs. unfold p8_h9_normalize_fields_order.
  rewrite p8_h9_normalizer_fields_map.
  rewrite (p8_h9_sort_strict_map _ _ p8_h9_map_entry_text
    p8_h9_compare_entry_keys p8_h9_compare_entry_keys)
    by (intros; apply EmbedOrder).
  destruct (p8_h9_sort_strict p8_h9_compare_entry_keys (p8_h9_normalizer_fields xs));
    cbn; [now rewrite p8_h9_pack_fields_map|reflexivity].
Qed.

Lemma p8_h9_map_text_injective : forall x y,
  p8_h9_map_text embed x = p8_h9_map_text embed y -> x = y.
Proof.
  intros x y Same. apply p8_h9_compare_form_eq_reflect.
  rewrite <- p8_h9_compare_mapped_text, Same.
  apply p8_h9_compare_form_reflexive.
Qed.

Hypothesis EmbedValidity : forall bytes,
  p8_d2_text_valid (embed bytes) = p8_d2_text_valid bytes.

(* Option equality transports both the exact resulting tree and refusal.
   Strict sorting follows the same branch at every comparison. *)
Fixpoint p8_h9_normalize_mapped_text (f : P8D2Form) {struct f} :
  p8_h9_normalize_form (p8_h9_map_text embed f) =
  option_map (p8_h9_map_text embed) (p8_h9_normalize_form f)
with p8_h9_normalize_mapped_children (xs : P8D2Forms) {struct xs} :
  p8_h9_normalize_children (p8_h9_map_member_text embed xs) =
  option_map (p8_h9_map_member_text embed) (p8_h9_normalize_children xs)
with p8_h9_normalize_mapped_values (xs : P8D2Fields) {struct xs} :
  p8_h9_normalize_values (p8_h9_map_field_text embed xs) =
  option_map (p8_h9_map_field_text embed) (p8_h9_normalize_values xs).
Proof.
  - destruct f as [bytes|xs|xs|xs]; cbn.
    + rewrite EmbedValidity. destruct (p8_d2_text_valid bytes); reflexivity.
    + rewrite (p8_h9_normalize_mapped_children xs).
      destruct (p8_h9_normalize_children xs); reflexivity.
    + rewrite (p8_h9_normalize_mapped_children xs).
      destruct (p8_h9_normalize_children xs) as [sorted|]; [|reflexivity].
      cbn. rewrite p8_h9_normalize_members_order_map.
      destruct (p8_h9_normalize_members_order sorted); reflexivity.
    + rewrite (p8_h9_normalize_mapped_values xs).
      destruct (p8_h9_normalize_values xs) as [entries|]; [|reflexivity].
      cbn. rewrite p8_h9_normalize_fields_order_map.
      destruct (p8_h9_normalize_fields_order entries); reflexivity.
  - destruct xs as [|x tail]; cbn; [reflexivity|].
    rewrite (p8_h9_normalize_mapped_text x), (p8_h9_normalize_mapped_children tail).
    destruct (p8_h9_normalize_form x), (p8_h9_normalize_children tail); reflexivity.
  - destruct xs as [|key value tail]; cbn; [reflexivity|].
    rewrite EmbedValidity, (p8_h9_normalize_mapped_text value),
      (p8_h9_normalize_mapped_values tail).
    destruct (p8_d2_text_valid key), (p8_h9_normalize_form value),
      (p8_h9_normalize_values tail); reflexivity.
Qed.

Theorem p8_h9_valid_mapped_text : forall f,
  p8_d2_valid_form (p8_h9_map_text embed f) = true <->
  p8_d2_valid_form f = true.
Proof.
  intro f. rewrite <- !p8_h9_normalize_exactly_fixed.
  rewrite p8_h9_normalize_mapped_text.
  split.
  - destruct (p8_h9_normalize_form f) as [result|]; [|discriminate].
    intros Same. injection Same as Same.
    now apply p8_h9_map_text_injective in Same; subst result.
  - intros Fixed. now rewrite Fixed.
Qed.

Theorem p8_h9_compare_normalized_mapped_text : forall left right,
  p8_h9_compare_normalized (p8_h9_map_text embed left)
    (p8_h9_map_text embed right) = p8_h9_compare_normalized left right.
Proof.
  intros left right. unfold p8_h9_compare_normalized.
  rewrite !p8_h9_normalize_mapped_text.
  destruct (p8_h9_normalize_form left), (p8_h9_normalize_form right);
    cbn; try reflexivity.
  now rewrite p8_h9_compare_mapped_text.
Qed.

End P8H9TextEmbedding.

Print Assumptions p8_h9_insert_strict_map.
Print Assumptions p8_h9_sort_strict_map.
Print Assumptions p8_h9_compare_mapped_text.
Print Assumptions p8_h9_compare_mapped_member_text.
Print Assumptions p8_h9_compare_mapped_field_text.
Print Assumptions p8_h9_normalizer_members_map.
Print Assumptions p8_h9_normalizer_fields_map.
Print Assumptions p8_h9_pack_members_map.
Print Assumptions p8_h9_pack_fields_map.
Print Assumptions p8_h9_normalize_members_order_map.
Print Assumptions p8_h9_normalize_fields_order_map.
Print Assumptions p8_h9_map_text_injective.
Print Assumptions p8_h9_normalize_mapped_text.
Print Assumptions p8_h9_normalize_mapped_children.
Print Assumptions p8_h9_normalize_mapped_values.
Print Assumptions p8_h9_valid_mapped_text.
Print Assumptions p8_h9_compare_normalized_mapped_text.

(* A concrete non-identity embedding. A single ASCII NUL byte always
   decodes on its own and leaves the original stream intact. *)
Lemma p8_h9_text_nul_prefix_valid : forall bytes,
  p8_d2_text_valid (0 :: bytes) = p8_d2_text_valid bytes.
Proof.
  intro bytes.
  unfold p8_d2_text_valid, P8D1UnicodeStreamModel.p8_d1_decode.
  cbn [length P8D1UnicodeStreamModel.p8_d1_decode_fuel].
  assert (P8D1UnicodeStreamModel.p8_d1_decode_one (0 :: bytes) =
    Some (P8Utf8One 0, bytes)) as DecodePrefix by reflexivity.
  rewrite DecodePrefix.
  destruct (P8D1UnicodeStreamModel.p8_d1_decode_fuel (length bytes) bytes);
    reflexivity.
Qed.

Corollary p8_h9_compare_normalized_nul_prefix : forall left right,
  p8_h9_compare_normalized (p8_h9_map_text (cons 0) left)
    (p8_h9_map_text (cons 0) right) = p8_h9_compare_normalized left right.
Proof.
  apply p8_h9_compare_normalized_mapped_text.
  - exact (p8_h9_compare_bytes_common_prefix [0]).
  - apply p8_h9_text_nul_prefix_valid.
Qed.

Example p8_h9_nul_prefix_orders_nested_unsorted_records :
  let key := [195; 169] in
  let longer := [195; 169; 0] in
  let nested x := P8D2Record (P8D2FieldCons longer (P8D2Atom key)
    (P8D2FieldCons key (P8D2Ordered (P8D2Cons x P8D2Nil)) P8D2FieldNil)) in
  p8_h9_compare_normalized
    (p8_h9_map_text (cons 0) (nested (P8D2Atom key)))
    (p8_h9_map_text (cons 0) (nested (P8D2Atom longer))) = Some Lt.
Proof. cbv zeta. rewrite p8_h9_compare_normalized_nul_prefix. reflexivity. Qed.

Example p8_h9_nul_prefix_keeps_malformed_nested_key_rejected :
  let form := P8D2Ordered (P8D2Cons
    (P8D2Record (P8D2FieldCons [192; 128] (P8D2Atom [195; 169]) P8D2FieldNil))
    P8D2Nil) in
  p8_h9_compare_normalized (p8_h9_map_text (cons 0) form)
    (p8_h9_map_text (cons 0) form) = None.
Proof. cbv zeta. rewrite p8_h9_compare_normalized_nul_prefix. reflexivity. Qed.

Print Assumptions p8_h9_text_nul_prefix_valid.
Print Assumptions p8_h9_compare_normalized_nul_prefix.
Print Assumptions p8_h9_nul_prefix_orders_nested_unsorted_records.
Print Assumptions p8_h9_nul_prefix_keeps_malformed_nested_key_rejected.

Section P8H9TextEmbeddingStrictOrder.

Context (embed : list nat -> list nat).
Hypothesis EmbedOrder : forall x y,
  p8_d2_compare_bytes (embed x) (embed y) = p8_d2_compare_bytes x y.

Local Lemma p8_h9_all_later_members_mapped_text : forall x xs,
  p8_d2_all_later_less (p8_h9_map_text embed x)
    (p8_h9_map_member_text embed xs) = p8_d2_all_later_less x xs.
Proof.
  intros x xs. induction xs as [|y tail IH]; [reflexivity|].
  cbn. unfold p8_d2_less.
  now rewrite (p8_h9_compare_mapped_text embed EmbedOrder x y), IH.
Qed.

Theorem p8_h9_strict_members_mapped_text : forall xs,
  p8_d2_strict_members (p8_h9_map_member_text embed xs) =
  p8_d2_strict_members xs.
Proof.
  induction xs as [|x tail IH]; [reflexivity|].
  cbn. now rewrite p8_h9_all_later_members_mapped_text, IH.
Qed.

Local Lemma p8_h9_all_later_keys_mapped_text : forall key xs,
  p8_d2_all_later_keys (embed key) (p8_h9_map_field_text embed xs) =
  p8_d2_all_later_keys key xs.
Proof.
  intros key xs. induction xs as [|k value tail IH]; [reflexivity|].
  cbn. unfold p8_d2_key_less. now rewrite EmbedOrder, IH.
Qed.

Theorem p8_h9_strict_keys_mapped_text : forall xs,
  p8_d2_strict_keys (p8_h9_map_field_text embed xs) = p8_d2_strict_keys xs.
Proof.
  induction xs as [|key value tail IH]; [reflexivity|].
  cbn. now rewrite p8_h9_all_later_keys_mapped_text, IH.
Qed.

End P8H9TextEmbeddingStrictOrder.

Section P8H9TextMapRearrangement.

Context (transform : list nat -> list nat).

(* Mapping also respects rearrangement on inputs that cannot normalize. *)
Local Lemma p8_h9_rearranged_text_map_mutual :
  (forall x y, p8_h9_rearranged x y ->
    p8_h9_rearranged (p8_h9_map_text transform x)
      (p8_h9_map_text transform y)) /\
  (forall xs ys, p8_h9_rearranged_children xs ys ->
    p8_h9_rearranged_children (p8_h9_map_member_text transform xs)
      (p8_h9_map_member_text transform ys)) /\
  (forall xs ys, p8_h9_rearranged_values xs ys ->
    p8_h9_rearranged_values (p8_h9_map_field_text transform xs)
      (p8_h9_map_field_text transform ys)).
Proof.
  apply p8_h9_rearranged_mutual_induction.
  - intro bytes. apply p8_h9_rearranged_atom.
  - intros xs ys _ IH. now apply p8_h9_rearranged_ordered.
  - intros xs ys _ IH. now apply p8_h9_rearranged_unordered_children.
  - intros xs ys Permuted. apply p8_h9_rearranged_unordered_permutation.
    rewrite !p8_h9_normalizer_members_map. now apply Permutation_map.
  - intros xs ys _ IH. now apply p8_h9_rearranged_record_values.
  - intros xs ys Permuted. apply p8_h9_rearranged_record_permutation.
    rewrite !p8_h9_normalizer_fields_map. now apply Permutation_map.
  - intros x y _ IH. now apply p8_h9_rearranged_sym.
  - intros x y z _ First _ Second.
    exact (p8_h9_rearranged_trans _ _ _ First Second).
  - apply p8_h9_rearranged_nil.
  - intros x y xs ys _ Head _ Tail. now apply p8_h9_rearranged_cons.
  - apply p8_h9_rearranged_field_nil.
  - intros key x y xs ys _ Head _ Tail. now apply p8_h9_rearranged_field_cons.
Qed.

Theorem p8_h9_rearranged_text_map : forall x y,
  p8_h9_rearranged x y ->
  p8_h9_rearranged (p8_h9_map_text transform x) (p8_h9_map_text transform y).
Proof. exact (proj1 p8_h9_rearranged_text_map_mutual). Qed.

End P8H9TextMapRearrangement.

Section P8H9TextMapRetraction.

Context (transform recover : list nat -> list nat).
Hypothesis RecoverText : forall bytes, recover (transform bytes) = bytes.

Local Fixpoint p8_h9_recover_mapped_text (f : P8D2Form) {struct f} :
  p8_h9_map_text recover (p8_h9_map_text transform f) = f
with p8_h9_recover_mapped_member_text (xs : P8D2Forms) {struct xs} :
  p8_h9_map_member_text recover (p8_h9_map_member_text transform xs) = xs
with p8_h9_recover_mapped_field_text (xs : P8D2Fields) {struct xs} :
  p8_h9_map_field_text recover (p8_h9_map_field_text transform xs) = xs.
Proof.
  - destruct f; cbn.
    + now rewrite RecoverText.
    + now rewrite p8_h9_recover_mapped_member_text.
    + now rewrite p8_h9_recover_mapped_member_text.
    + now rewrite p8_h9_recover_mapped_field_text.
  - destruct xs; cbn; [reflexivity|].
    now rewrite p8_h9_recover_mapped_text, p8_h9_recover_mapped_member_text.
  - destruct xs; cbn; [reflexivity|].
    now rewrite RecoverText, p8_h9_recover_mapped_text,
      p8_h9_recover_mapped_field_text.
Qed.

Theorem p8_h9_rearranged_retractable_text_map : forall x y,
  p8_h9_rearranged (p8_h9_map_text transform x) (p8_h9_map_text transform y) <->
  p8_h9_rearranged x y.
Proof.
  intros x y. split.
  - intro Mapped. apply (p8_h9_rearranged_text_map recover) in Mapped.
    now rewrite !p8_h9_recover_mapped_text in Mapped.
  - apply p8_h9_rearranged_text_map.
Qed.

End P8H9TextMapRetraction.

Example p8_h9_nul_prefix_keeps_equal_nested_members_non_strict :
  let key := [195; 169] in
  let nested := P8D2Record (P8D2FieldCons key (P8D2Atom key) P8D2FieldNil) in
  p8_d2_strict_members
    (p8_h9_map_member_text (cons 0) (P8D2Cons nested (P8D2Cons nested P8D2Nil))) =
  false.
Proof.
  cbv zeta.
  rewrite p8_h9_strict_members_mapped_text by
    exact (p8_h9_compare_bytes_common_prefix [0]).
  reflexivity.
Qed.

Example p8_h9_nul_prefix_keeps_prefix_keys_strict :
  let short := [195; 169] in
  let long := [195; 169; 0] in
  p8_d2_strict_keys (p8_h9_map_field_text (cons 0)
    (P8D2FieldCons short (P8D2Atom long)
      (P8D2FieldCons long (P8D2Atom short) P8D2FieldNil))) = true.
Proof.
  cbv zeta.
  rewrite p8_h9_strict_keys_mapped_text by
    exact (p8_h9_compare_bytes_common_prefix [0]).
  reflexivity.
Qed.

Example p8_h9_nul_prefix_respects_rearrangement_of_rejected_records :
  let good := [195; 169] in
  let bad := [192; 128] in
  let left := P8D2Record (P8D2FieldCons good (P8D2Atom bad)
    (P8D2FieldCons bad (P8D2Atom good) P8D2FieldNil)) in
  let right := P8D2Record (P8D2FieldCons bad (P8D2Atom good)
    (P8D2FieldCons good (P8D2Atom bad) P8D2FieldNil)) in
  p8_h9_rearranged (p8_h9_map_text (cons 0) left) (p8_h9_map_text (cons 0) right)
  /\ p8_h9_normalize_form (p8_h9_map_text (cons 0) left) = None.
Proof.
  cbv zeta. split.
  - rewrite (p8_h9_rearranged_retractable_text_map (cons 0) (@tl nat))
      by reflexivity.
    apply p8_h9_rearranged_record_permutation. apply perm_swap.
  - reflexivity.
Qed.

Print Assumptions p8_h9_all_later_members_mapped_text.
Print Assumptions p8_h9_strict_members_mapped_text.
Print Assumptions p8_h9_all_later_keys_mapped_text.
Print Assumptions p8_h9_strict_keys_mapped_text.
Print Assumptions p8_h9_rearranged_text_map_mutual.
Print Assumptions p8_h9_rearranged_text_map.
Print Assumptions p8_h9_recover_mapped_text.
Print Assumptions p8_h9_recover_mapped_member_text.
Print Assumptions p8_h9_recover_mapped_field_text.
Print Assumptions p8_h9_rearranged_retractable_text_map.
Print Assumptions p8_h9_nul_prefix_keeps_equal_nested_members_non_strict.
Print Assumptions p8_h9_nul_prefix_keeps_prefix_keys_strict.
Print Assumptions p8_h9_nul_prefix_respects_rearrangement_of_rejected_records.

Section P8H9InjectiveTextMap.

Context (transform : list nat -> list nat).
Hypothesis InjectiveText :
  forall x y, transform x = transform y -> x = y.

(* Rearrangement may pass through intermediate forms. A recovery function
   need only invert the mapping on the atoms and keys of the two operands. *)
Local Fixpoint p8_h9_form_texts (f : P8D2Form) : list (list nat) :=
  match f with
  | P8D2Atom bytes => [bytes]
  | P8D2Ordered xs | P8D2Unordered xs => p8_h9_member_texts xs
  | P8D2Record xs => p8_h9_field_texts xs
  end
with p8_h9_member_texts (xs : P8D2Forms) : list (list nat) :=
  match xs with
  | P8D2Nil => []
  | P8D2Cons x tail => p8_h9_form_texts x ++ p8_h9_member_texts tail
  end
with p8_h9_field_texts (xs : P8D2Fields) : list (list nat) :=
  match xs with
  | P8D2FieldNil => []
  | P8D2FieldCons key value tail =>
      key :: (p8_h9_form_texts value ++ p8_h9_field_texts tail)
  end.

Local Definition p8_h9_recover_from_texts (texts : list (list nat))
    (target : list nat) : list nat :=
  match find (fun bytes => match p8_d2_compare_bytes (transform bytes) target with
                           | Eq => true
                           | _ => false
                           end) texts with
  | Some bytes => bytes
  | None => target
  end.

Local Lemma p8_h9_recover_from_texts_member : forall texts bytes,
  In bytes texts ->
  p8_h9_recover_from_texts texts (transform bytes) = bytes.
Proof.
  intros texts bytes Present.
  unfold p8_h9_recover_from_texts.
  set (matches := fun candidate =>
    match p8_d2_compare_bytes (transform candidate) (transform bytes) with
    | Eq => true
    | _ => false
    end).
  destruct (find matches texts) as [candidate|] eqn:Found.
  - apply find_some in Found as [_ Match].
    unfold matches in Match.
    destruct (p8_d2_compare_bytes (transform candidate) (transform bytes))
      eqn:Compare; try discriminate.
    apply InjectiveText. now apply p8_h9_compare_bytes_eq_iff.
  - exfalso. pose proof (find_none _ _ Found bytes Present) as Miss.
    unfold matches in Miss.
    assert (p8_d2_compare_bytes (transform bytes) (transform bytes) = Eq)
      as Equal by (apply p8_h9_compare_bytes_eq_iff; reflexivity).
    now rewrite Equal in Miss.
Qed.

Local Fixpoint p8_h9_recover_form_on_texts
    (recover : list nat -> list nat) (f : P8D2Form) {struct f} :
  (forall bytes, In bytes (p8_h9_form_texts f) ->
    recover (transform bytes) = bytes) ->
  p8_h9_map_text recover (p8_h9_map_text transform f) = f
with p8_h9_recover_members_on_texts
    (recover : list nat -> list nat) (xs : P8D2Forms) {struct xs} :
  (forall bytes, In bytes (p8_h9_member_texts xs) ->
    recover (transform bytes) = bytes) ->
  p8_h9_map_member_text recover (p8_h9_map_member_text transform xs) = xs
with p8_h9_recover_fields_on_texts
    (recover : list nat -> list nat) (xs : P8D2Fields) {struct xs} :
  (forall bytes, In bytes (p8_h9_field_texts xs) ->
    recover (transform bytes) = bytes) ->
  p8_h9_map_field_text recover (p8_h9_map_field_text transform xs) = xs.
Proof.
  - destruct f; cbn; intro Recover; f_equal.
    + apply Recover. now left.
    + now apply p8_h9_recover_members_on_texts.
    + now apply p8_h9_recover_members_on_texts.
    + now apply p8_h9_recover_fields_on_texts.
  - destruct xs; cbn; intro Recover; [reflexivity|].
    f_equal.
    + apply p8_h9_recover_form_on_texts. intros bytes Present.
      apply Recover, in_or_app. now left.
    + apply p8_h9_recover_members_on_texts. intros bytes Present.
      apply Recover, in_or_app. now right.
  - destruct xs; cbn; intro Recover; [reflexivity|].
    f_equal.
    + apply Recover. now left.
    + apply p8_h9_recover_form_on_texts. intros bytes Present.
      apply Recover. right. apply in_or_app. now left.
    + apply p8_h9_recover_fields_on_texts. intros bytes Present.
      apply Recover. right. apply in_or_app. now right.
Qed.

Theorem p8_h9_rearranged_injective_text_map : forall x y,
  p8_h9_rearranged (p8_h9_map_text transform x) (p8_h9_map_text transform y) <->
  p8_h9_rearranged x y.
Proof.
  intros x y. split; [|apply p8_h9_rearranged_text_map].
  intro Related.
  set (texts := p8_h9_form_texts x ++ p8_h9_form_texts y).
  pose proof (p8_h9_rearranged_text_map (p8_h9_recover_from_texts texts)
    _ _ Related) as Recovered.
  rewrite !p8_h9_recover_form_on_texts in Recovered.
  - exact Recovered.
  - intros bytes Present. apply p8_h9_recover_from_texts_member, in_or_app.
    now right.
  - intros bytes Present. apply p8_h9_recover_from_texts_member, in_or_app.
    now left.
Qed.

End P8H9InjectiveTextMap.

Example p8_h9_injective_text_map_reflects_nested_record_rearrangement :
  let transform := fun bytes : list nat => rev bytes ++ [0] in
  let nested := P8D2Record
    (P8D2FieldCons [255] (P8D2Atom [195; 169]) P8D2FieldNil) in
  let key := [195; 169] in
  let prefix_extension := [195; 169; 0] in
  let other := P8D2Atom prefix_extension in
  let left := P8D2Record (P8D2FieldCons key nested
    (P8D2FieldCons prefix_extension other P8D2FieldNil)) in
  let right := P8D2Record (P8D2FieldCons prefix_extension other
    (P8D2FieldCons key nested P8D2FieldNil)) in
  p8_h9_normalize_form left = None /\ p8_h9_rearranged left right.
Proof.
  cbv zeta. split.
  - vm_compute. reflexivity.
  - assert (forall x y : list nat, rev x ++ [0] = rev y ++ [0] -> x = y)
      as Injective.
    { intros x y Same. apply app_inv_tail in Same.
      now rewrite <- (rev_involutive x), <- (rev_involutive y), Same. }
    apply (proj1 (p8_h9_rearranged_injective_text_map _ Injective _ _)).
    apply p8_h9_rearranged_record_permutation. cbn. apply perm_swap.
Qed.

Print Assumptions p8_h9_recover_from_texts_member.
Print Assumptions p8_h9_recover_form_on_texts.
Print Assumptions p8_h9_recover_members_on_texts.
Print Assumptions p8_h9_recover_fields_on_texts.
Print Assumptions p8_h9_rearranged_injective_text_map.
Print Assumptions p8_h9_injective_text_map_reflects_nested_record_rearrangement.

Section P8H9ValidatedTextEmbedding.

Context (embed : list nat -> list nat).
Hypothesis EmbedValidity : forall bytes,
  p8_d2_text_valid (embed bytes) = p8_d2_text_valid bytes.
Hypothesis EmbedValidOrder : forall x y,
  p8_d2_text_valid x = true -> p8_d2_text_valid y = true ->
  p8_d2_compare_bytes (embed x) (embed y) = p8_d2_compare_bytes x y.

(* Refused text never participates in sorting. An embedding therefore
   only needs to preserve order on text accepted by D1. *)
Fixpoint p8_h9_compare_valid_mapped_text (x : P8D2Form) {struct x} :
  forall y, p8_d2_valid_form x = true -> p8_d2_valid_form y = true ->
  p8_d2_compare_form (p8_h9_map_text embed x) (p8_h9_map_text embed y) =
  p8_d2_compare_form x y
with p8_h9_compare_valid_mapped_members (xs : P8D2Forms) {struct xs} :
  forall ys, p8_d2_valid_forms xs = true -> p8_d2_valid_forms ys = true ->
  p8_d2_compare_forms (p8_h9_map_member_text embed xs)
    (p8_h9_map_member_text embed ys) = p8_d2_compare_forms xs ys
with p8_h9_compare_valid_mapped_fields (xs : P8D2Fields) {struct xs} :
  forall ys, p8_d2_valid_fields xs = true -> p8_d2_valid_fields ys = true ->
  p8_d2_compare_fields (p8_h9_map_field_text embed xs)
    (p8_h9_map_field_text embed ys) = p8_d2_compare_fields xs ys.
Proof.
  - destruct x, y; intros VX VY; cbn in *; try reflexivity.
    + now apply EmbedValidOrder.
    + now apply p8_h9_compare_valid_mapped_members.
    + apply andb_true_iff in VX as [_ VX].
      apply andb_true_iff in VY as [_ VY].
      now apply p8_h9_compare_valid_mapped_members.
    + apply andb_true_iff in VX as [_ VX].
      apply andb_true_iff in VY as [_ VY].
      now apply p8_h9_compare_valid_mapped_fields.
  - destruct xs as [|x tail], ys as [|y rest]; intros VX VY;
      cbn in *; try reflexivity.
    apply andb_true_iff in VX as [VX VTail].
    apply andb_true_iff in VY as [VY VRest].
    now rewrite (p8_h9_compare_valid_mapped_text x y VX VY),
      (p8_h9_compare_valid_mapped_members tail rest VTail VRest).
  - destruct xs as [|key x tail], ys as [|key' y rest]; intros VX VY;
      cbn in *; try reflexivity.
    apply andb_true_iff in VX as [VX VTail].
    apply andb_true_iff in VY as [VY VRest].
    apply andb_true_iff in VX as [VK VX].
    apply andb_true_iff in VY as [VK' VY].
    now rewrite (EmbedValidOrder key key' VK VK'),
      (p8_h9_compare_valid_mapped_text x y VX VY),
      (p8_h9_compare_valid_mapped_fields tail rest VTail VRest).
Qed.

Local Lemma p8_h9_insert_strict_map_on :
  forall (A B : Type) (valid : A -> Prop) (f : A -> B) compareA compareB,
  (forall x y, valid x -> valid y -> compareB (f x) (f y) = compareA x y) ->
  forall x xs, valid x -> Forall valid xs ->
  p8_h9_insert_strict compareB (f x) (map f xs) =
  option_map (map f) (p8_h9_insert_strict compareA x xs).
Proof.
  intros A B valid f compareA compareB Compare x xs VX All.
  induction All as [|y tail VY VTail IH]; [reflexivity|].
  cbn [map p8_h9_insert_strict]. rewrite (Compare x y VX VY).
  destruct (compareA x y); try reflexivity.
  rewrite IH. destruct (p8_h9_insert_strict compareA x tail); reflexivity.
Qed.

Local Lemma p8_h9_sort_strict_map_on :
  forall (A B : Type) (valid : A -> Prop) (f : A -> B) compareA compareB,
  (forall x y, valid x -> valid y -> compareB (f x) (f y) = compareA x y) ->
  forall xs, Forall valid xs ->
  p8_h9_sort_strict compareB (map f xs) =
  option_map (map f) (p8_h9_sort_strict compareA xs).
Proof.
  intros A B valid f compareA compareB Compare xs All.
  induction All as [|x tail VX VTail IH]; [reflexivity|].
  cbn [map p8_h9_sort_strict]. rewrite IH.
  destruct (p8_h9_sort_strict compareA tail) as [sorted|] eqn:Sorted;
    [|reflexivity].
  apply (p8_h9_insert_strict_map_on A B valid); try assumption.
  eapply Permutation_Forall; [|exact VTail].
  now apply p8_h9_sort_strict_permutation in Sorted.
Qed.

Local Lemma p8_h9_sort_valid_mapped_members : forall xs,
  p8_d2_valid_forms xs = true ->
  p8_h9_normalize_members_order (p8_h9_map_member_text embed xs) =
  option_map (p8_h9_map_member_text embed) (p8_h9_normalize_members_order xs).
Proof.
  intros xs Valid.
  unfold p8_h9_normalize_members_order.
  rewrite p8_h9_normalizer_members_map.
  rewrite (p8_h9_sort_strict_map_on _ _
    (fun x => p8_d2_valid_form x = true) (p8_h9_map_text embed)
    p8_d2_compare_form p8_d2_compare_form p8_h9_compare_valid_mapped_text).
  - destruct (p8_h9_sort_strict p8_d2_compare_form
        (p8_h9_normalizer_members xs));
      cbn; [now rewrite p8_h9_pack_members_map|reflexivity].
  - now rewrite <- p8_h9_pack_members_valid, p8_h9_pack_members_inverse.
Qed.

Local Lemma p8_h9_sort_valid_mapped_fields : forall xs,
  p8_d2_valid_fields xs = true ->
  p8_h9_normalize_fields_order (p8_h9_map_field_text embed xs) =
  option_map (p8_h9_map_field_text embed) (p8_h9_normalize_fields_order xs).
Proof.
  intros xs Valid.
  unfold p8_h9_normalize_fields_order.
  rewrite p8_h9_normalizer_fields_map.
  rewrite (p8_h9_sort_strict_map_on _ _ p8_h9_valid_entry
    (p8_h9_map_entry_text embed) p8_h9_compare_entry_keys
    p8_h9_compare_entry_keys).
  - destruct (p8_h9_sort_strict p8_h9_compare_entry_keys
        (p8_h9_normalizer_fields xs));
      cbn; [now rewrite p8_h9_pack_fields_map|reflexivity].
  - intros x y [VX _] [VY _]. now apply EmbedValidOrder.
  - now rewrite <- p8_h9_pack_fields_valid, p8_h9_pack_fields_inverse.
Qed.

Fixpoint p8_h9_normalize_valid_mapped_text (f : P8D2Form) {struct f} :
  p8_h9_normalize_form (p8_h9_map_text embed f) =
  option_map (p8_h9_map_text embed) (p8_h9_normalize_form f)
with p8_h9_normalize_valid_mapped_children (xs : P8D2Forms) {struct xs} :
  p8_h9_normalize_children (p8_h9_map_member_text embed xs) =
  option_map (p8_h9_map_member_text embed) (p8_h9_normalize_children xs)
with p8_h9_normalize_valid_mapped_values (xs : P8D2Fields) {struct xs} :
  p8_h9_normalize_values (p8_h9_map_field_text embed xs) =
  option_map (p8_h9_map_field_text embed) (p8_h9_normalize_values xs).
Proof.
  - destruct f as [bytes|xs|xs|xs]; cbn.
    + rewrite EmbedValidity. destruct (p8_d2_text_valid bytes); reflexivity.
    + rewrite (p8_h9_normalize_valid_mapped_children xs).
      destruct (p8_h9_normalize_children xs); reflexivity.
    + rewrite (p8_h9_normalize_valid_mapped_children xs).
      destruct (p8_h9_normalize_children xs) as [children|] eqn:Children;
        [|reflexivity].
      cbn. rewrite p8_h9_sort_valid_mapped_members
        by now apply p8_h9_normalize_children_sound in Children.
      destruct (p8_h9_normalize_members_order children); reflexivity.
    + rewrite (p8_h9_normalize_valid_mapped_values xs).
      destruct (p8_h9_normalize_values xs) as [entries|] eqn:Entries;
        [|reflexivity].
      cbn. rewrite p8_h9_sort_valid_mapped_fields
        by now apply p8_h9_normalize_values_sound in Entries.
      destruct (p8_h9_normalize_fields_order entries); reflexivity.
  - destruct xs as [|x tail]; cbn; [reflexivity|].
    rewrite (p8_h9_normalize_valid_mapped_text x),
      (p8_h9_normalize_valid_mapped_children tail).
    destruct (p8_h9_normalize_form x), (p8_h9_normalize_children tail); reflexivity.
  - destruct xs as [|key value tail]; cbn; [reflexivity|].
    rewrite EmbedValidity, (p8_h9_normalize_valid_mapped_text value),
      (p8_h9_normalize_valid_mapped_values tail).
    destruct (p8_d2_text_valid key), (p8_h9_normalize_form value),
      (p8_h9_normalize_values tail); reflexivity.
Qed.

Theorem p8_h9_compare_normalized_valid_mapped_text : forall left right,
  p8_h9_compare_normalized (p8_h9_map_text embed left)
    (p8_h9_map_text embed right) = p8_h9_compare_normalized left right.
Proof.
  intros left right. unfold p8_h9_compare_normalized.
  rewrite !p8_h9_normalize_valid_mapped_text.
  destruct (p8_h9_normalize_form left) as [x|] eqn:Left,
           (p8_h9_normalize_form right) as [y|] eqn:Right;
    cbn; try reflexivity.
  rewrite p8_h9_compare_valid_mapped_text; try reflexivity.
  - now apply p8_h9_normalize_form_sound in Left.
  - now apply p8_h9_normalize_form_sound in Right.
Qed.

End P8H9ValidatedTextEmbedding.

(* This map deliberately identifies distinct malformed streams. *)
Local Definition p8_h9_prefix_valid_text (bytes : list nat) : list nat :=
  if p8_d2_text_valid bytes then 0 :: bytes else [255].

Local Lemma p8_h9_prefix_valid_text_validity : forall bytes,
  p8_d2_text_valid (p8_h9_prefix_valid_text bytes) = p8_d2_text_valid bytes.
Proof.
  intro bytes. unfold p8_h9_prefix_valid_text.
  destruct (p8_d2_text_valid bytes) eqn:Valid.
  - now rewrite p8_h9_text_nul_prefix_valid.
  - reflexivity.
Qed.

Local Lemma p8_h9_prefix_valid_text_order : forall x y,
  p8_d2_text_valid x = true -> p8_d2_text_valid y = true ->
  p8_d2_compare_bytes (p8_h9_prefix_valid_text x) (p8_h9_prefix_valid_text y) =
  p8_d2_compare_bytes x y.
Proof.
  intros x y VX VY. unfold p8_h9_prefix_valid_text.
  rewrite VX, VY. exact (p8_h9_compare_bytes_common_prefix [0] x y).
Qed.

Example p8_h9_valid_text_embedding_collapses_malformed_streams :
  p8_d2_compare_bytes [254] [255] = Lt /\
  p8_d2_compare_bytes (p8_h9_prefix_valid_text [254])
    (p8_h9_prefix_valid_text [255]) = Eq.
Proof. split; reflexivity. Qed.

Example p8_h9_valid_text_embedding_compares_nested_unsorted_records :
  let key := [195; 169] in
  let extended := [195; 169; 0] in
  let value := fun bytes => P8D2Unordered
    (P8D2Cons (P8D2Ordered (P8D2Cons (P8D2Atom bytes) P8D2Nil))
      (P8D2Cons (P8D2Atom key) P8D2Nil)) in
  let record := fun bytes => P8D2Record
    (P8D2FieldCons extended (P8D2Atom key)
      (P8D2FieldCons key (value bytes) P8D2FieldNil)) in
  p8_h9_compare_normalized
    (p8_h9_map_text p8_h9_prefix_valid_text (record key))
    (p8_h9_map_text p8_h9_prefix_valid_text (record extended)) = Some Lt.
Proof.
  cbn beta zeta. rewrite p8_h9_compare_normalized_valid_mapped_text.
  - reflexivity.
  - apply p8_h9_prefix_valid_text_validity.
  - apply p8_h9_prefix_valid_text_order.
Qed.

Example p8_h9_valid_text_embedding_still_refuses_nested_malformed_key :
  let bad := P8D2Ordered (P8D2Cons (P8D2Atom [195; 169])
    (P8D2Cons (P8D2Record (P8D2FieldCons [254] (P8D2Atom [])
      P8D2FieldNil)) P8D2Nil)) in
  p8_h9_normalize_form (p8_h9_map_text p8_h9_prefix_valid_text bad) = None.
Proof.
  cbn zeta. rewrite p8_h9_normalize_valid_mapped_text.
  - reflexivity.
  - apply p8_h9_prefix_valid_text_validity.
  - apply p8_h9_prefix_valid_text_order.
Qed.

Print Assumptions p8_h9_compare_valid_mapped_text.
Print Assumptions p8_h9_compare_valid_mapped_members.
Print Assumptions p8_h9_compare_valid_mapped_fields.
Print Assumptions p8_h9_insert_strict_map_on.
Print Assumptions p8_h9_sort_strict_map_on.
Print Assumptions p8_h9_sort_valid_mapped_members.
Print Assumptions p8_h9_sort_valid_mapped_fields.
Print Assumptions p8_h9_normalize_valid_mapped_text.
Print Assumptions p8_h9_normalize_valid_mapped_children.
Print Assumptions p8_h9_normalize_valid_mapped_values.
Print Assumptions p8_h9_compare_normalized_valid_mapped_text.
Print Assumptions p8_h9_prefix_valid_text_validity.
Print Assumptions p8_h9_prefix_valid_text_order.
Print Assumptions p8_h9_valid_text_embedding_collapses_malformed_streams.
Print Assumptions p8_h9_valid_text_embedding_compares_nested_unsorted_records.
Print Assumptions p8_h9_valid_text_embedding_still_refuses_nested_malformed_key.

Section P8H9ValidatedTextStrictOrder.

Context (embed : list nat -> list nat).
Hypothesis EmbedValidOrder : forall x y,
  p8_d2_text_valid x = true -> p8_d2_text_valid y = true ->
  p8_d2_compare_bytes (embed x) (embed y) = p8_d2_compare_bytes x y.

Local Lemma p8_h9_all_later_valid_mapped_members : forall x xs,
  p8_d2_valid_form x = true -> p8_d2_valid_forms xs = true ->
  p8_d2_all_later_less (p8_h9_map_text embed x)
    (p8_h9_map_member_text embed xs) = p8_d2_all_later_less x xs.
Proof.
  intros x xs VX. induction xs as [|y tail IH]; [reflexivity|].
  intro Valid. apply andb_true_iff in Valid as [VY VT].
  cbn. unfold p8_d2_less.
  now rewrite (p8_h9_compare_valid_mapped_text embed EmbedValidOrder x y VX VY),
    (IH VT).
Qed.

Theorem p8_h9_strict_members_valid_mapped_text : forall xs,
  p8_d2_valid_forms xs = true ->
  p8_d2_strict_members (p8_h9_map_member_text embed xs) =
  p8_d2_strict_members xs.
Proof.
  induction xs as [|x tail IH]; [reflexivity|].
  intro Valid. apply andb_true_iff in Valid as [VX VT].
  cbn. now rewrite (p8_h9_all_later_valid_mapped_members x tail VX VT), (IH VT).
Qed.

Local Lemma p8_h9_all_later_valid_mapped_keys : forall key xs,
  p8_d2_text_valid key = true -> p8_d2_valid_fields xs = true ->
  p8_d2_all_later_keys (embed key) (p8_h9_map_field_text embed xs) =
  p8_d2_all_later_keys key xs.
Proof.
  intros key xs VK. induction xs as [|k value tail IH]; [reflexivity|].
  intro Valid. apply andb_true_iff in Valid as [KV VT].
  apply andb_true_iff in KV as [VKey _].
  cbn. unfold p8_d2_key_less. now rewrite (EmbedValidOrder key k VK VKey), (IH VT).
Qed.

Theorem p8_h9_strict_keys_valid_mapped_text : forall xs,
  p8_d2_valid_fields xs = true ->
  p8_d2_strict_keys (p8_h9_map_field_text embed xs) = p8_d2_strict_keys xs.
Proof.
  induction xs as [|key value tail IH]; [reflexivity|].
  intro Valid. apply andb_true_iff in Valid as [KV VT].
  apply andb_true_iff in KV as [VK _].
  cbn. now rewrite (p8_h9_all_later_valid_mapped_keys key tail VK VT), (IH VT).
Qed.

Hypothesis EmbedValidity : forall bytes,
  p8_d2_text_valid (embed bytes) = p8_d2_text_valid bytes.

(* Check child validity first. A failed child determines the result without
   requiring an ordering law for any malformed payload. *)
Fixpoint p8_h9_valid_form_valid_mapped_text (f : P8D2Form) {struct f} :
  p8_d2_valid_form (p8_h9_map_text embed f) = p8_d2_valid_form f
with p8_h9_valid_members_valid_mapped_text (xs : P8D2Forms) {struct xs} :
  p8_d2_valid_forms (p8_h9_map_member_text embed xs) = p8_d2_valid_forms xs
with p8_h9_valid_fields_valid_mapped_text (xs : P8D2Fields) {struct xs} :
  p8_d2_valid_fields (p8_h9_map_field_text embed xs) = p8_d2_valid_fields xs.
Proof.
  - destruct f as [bytes|xs|xs|xs]; cbn.
    + apply EmbedValidity.
    + apply p8_h9_valid_members_valid_mapped_text.
    + rewrite (p8_h9_valid_members_valid_mapped_text xs).
      destruct (p8_d2_valid_forms xs) eqn:Valid.
      * now rewrite (p8_h9_strict_members_valid_mapped_text xs Valid).
      * now rewrite !andb_false_r.
    + rewrite (p8_h9_valid_fields_valid_mapped_text xs).
      destruct (p8_d2_valid_fields xs) eqn:Valid.
      * now rewrite (p8_h9_strict_keys_valid_mapped_text xs Valid).
      * now rewrite !andb_false_r.
  - destruct xs as [|x tail]; cbn; [reflexivity|].
    now rewrite (p8_h9_valid_form_valid_mapped_text x),
      (p8_h9_valid_members_valid_mapped_text tail).
  - destruct xs as [|key value tail]; cbn; [reflexivity|].
    now rewrite EmbedValidity, (p8_h9_valid_form_valid_mapped_text value),
      (p8_h9_valid_fields_valid_mapped_text tail).
Qed.

End P8H9ValidatedTextStrictOrder.

Example p8_h9_valid_text_embedding_preserves_nested_prefix_order :
  let fields := P8D2FieldCons [195; 169]
    (P8D2Unordered (P8D2Cons (P8D2Atom [195; 169])
      (P8D2Cons (P8D2Atom [195; 169; 0]) P8D2Nil)))
    (P8D2FieldCons [195; 169; 0] (P8D2Ordered P8D2Nil) P8D2FieldNil) in
  p8_d2_valid_form
    (p8_h9_map_text p8_h9_prefix_valid_text (P8D2Record fields)) = true.
Proof. reflexivity. Qed.

Example p8_h9_valid_text_embedding_reflects_tied_nested_members :
  let member := P8D2Record
    (P8D2FieldCons [195; 169] (P8D2Atom [195; 169; 0]) P8D2FieldNil) in
  let members := P8D2Cons member (P8D2Cons member P8D2Nil) in
  p8_d2_valid_forms (p8_h9_map_member_text p8_h9_prefix_valid_text members) = true /\
  p8_d2_strict_members (p8_h9_map_member_text p8_h9_prefix_valid_text members) = false.
Proof. split; reflexivity. Qed.

Example p8_h9_valid_text_embedding_keeps_malformed_nested_value_invalid :
  let fields := P8D2FieldCons [195; 169]
    (P8D2Ordered (P8D2Cons (P8D2Atom [192; 128]) P8D2Nil)) P8D2FieldNil in
  p8_d2_strict_keys (p8_h9_map_field_text p8_h9_prefix_valid_text fields) = true /\
  p8_d2_valid_form
    (p8_h9_map_text p8_h9_prefix_valid_text (P8D2Record fields)) = false.
Proof. split; reflexivity. Qed.

Print Assumptions p8_h9_all_later_valid_mapped_members.
Print Assumptions p8_h9_strict_members_valid_mapped_text.
Print Assumptions p8_h9_all_later_valid_mapped_keys.
Print Assumptions p8_h9_strict_keys_valid_mapped_text.
Print Assumptions p8_h9_valid_form_valid_mapped_text.
Print Assumptions p8_h9_valid_members_valid_mapped_text.
Print Assumptions p8_h9_valid_fields_valid_mapped_text.
Print Assumptions p8_h9_valid_text_embedding_preserves_nested_prefix_order.
Print Assumptions p8_h9_valid_text_embedding_reflects_tied_nested_members.
Print Assumptions p8_h9_valid_text_embedding_keeps_malformed_nested_value_invalid.

Section P8H9RawTextOrderEmbedding.

(* D2 comparison consumes the presented order even when normalization
   would reorder or reject the input. Require valid text at each leaf
   without imposing any order or uniqueness on the intervening lists. *)
Definition p8_h9_all_text_valid (f : P8D2Form) : Prop :=
  Forall (fun bytes => p8_d2_text_valid bytes = true) (p8_h9_form_texts f).

Definition p8_h9_all_member_text_valid (xs : P8D2Forms) : Prop :=
  Forall (fun bytes => p8_d2_text_valid bytes = true) (p8_h9_member_texts xs).

Definition p8_h9_all_field_text_valid (xs : P8D2Fields) : Prop :=
  Forall (fun bytes => p8_d2_text_valid bytes = true) (p8_h9_field_texts xs).

Context (embed : list nat -> list nat).
Hypothesis EmbedValidOrder : forall x y,
  p8_d2_text_valid x = true -> p8_d2_text_valid y = true ->
  p8_d2_compare_bytes (embed x) (embed y) = p8_d2_compare_bytes x y.

Fixpoint p8_h9_compare_text_valid_mapped_form (x : P8D2Form) {struct x} :
  forall y, p8_h9_all_text_valid x -> p8_h9_all_text_valid y ->
  p8_d2_compare_form (p8_h9_map_text embed x) (p8_h9_map_text embed y) =
  p8_d2_compare_form x y
with p8_h9_compare_text_valid_mapped_members (xs : P8D2Forms) {struct xs} :
  forall ys, p8_h9_all_member_text_valid xs -> p8_h9_all_member_text_valid ys ->
  p8_d2_compare_forms (p8_h9_map_member_text embed xs)
    (p8_h9_map_member_text embed ys) = p8_d2_compare_forms xs ys
with p8_h9_compare_text_valid_mapped_fields (xs : P8D2Fields) {struct xs} :
  forall ys, p8_h9_all_field_text_valid xs -> p8_h9_all_field_text_valid ys ->
  p8_d2_compare_fields (p8_h9_map_field_text embed xs)
    (p8_h9_map_field_text embed ys) = p8_d2_compare_fields xs ys.
Proof.
  - destruct x, y; intros Left Right; cbn; try reflexivity.
    + unfold p8_h9_all_text_valid in Left, Right. cbn in Left, Right.
      apply Forall_inv in Left. apply Forall_inv in Right.
      now apply EmbedValidOrder.
    + now apply p8_h9_compare_text_valid_mapped_members.
    + now apply p8_h9_compare_text_valid_mapped_members.
    + now apply p8_h9_compare_text_valid_mapped_fields.
  - destruct xs as [|x tail], ys as [|y rest]; intros Left Right;
      cbn; try reflexivity.
    unfold p8_h9_all_member_text_valid in Left, Right. cbn in Left, Right.
    apply Forall_app in Left as [VX VTail].
    apply Forall_app in Right as [VY VRest].
    now rewrite (p8_h9_compare_text_valid_mapped_form x y VX VY),
      (p8_h9_compare_text_valid_mapped_members tail rest VTail VRest).
  - destruct xs as [|key x tail], ys as [|key' y rest]; intros Left Right;
      cbn; try reflexivity.
    unfold p8_h9_all_field_text_valid in Left, Right. cbn in Left, Right.
    apply Forall_cons_iff in Left as [VK Left].
    apply Forall_cons_iff in Right as [VK' Right].
    apply Forall_app in Left as [VX VTail].
    apply Forall_app in Right as [VY VRest].
    now rewrite (EmbedValidOrder key key' VK VK'),
      (p8_h9_compare_text_valid_mapped_form x y VX VY),
      (p8_h9_compare_text_valid_mapped_fields tail rest VTail VRest).
Qed.

End P8H9RawTextOrderEmbedding.

Example p8_h9_raw_text_order_ties_rejected_prefix_before_field_tail :
  let short := [195; 169] in
  let long := [195; 169; 0] in
  let repeated := P8D2Ordered (P8D2Cons (P8D2Atom short) P8D2Nil) in
  let duplicate := P8D2Unordered
    (P8D2Cons repeated (P8D2Cons repeated P8D2Nil)) in
  let record := fun bytes => P8D2Record (P8D2FieldCons short duplicate
    (P8D2FieldCons long (P8D2Atom bytes) P8D2FieldNil)) in
  p8_h9_normalize_form (record short) = None /\
  p8_d2_compare_form
    (p8_h9_map_text p8_h9_prefix_valid_text (record short))
    (p8_h9_map_text p8_h9_prefix_valid_text (record long)) = Lt.
Proof.
  cbv zeta. split; [reflexivity|].
  rewrite p8_h9_compare_text_valid_mapped_form.
  - reflexivity.
  - exact p8_h9_prefix_valid_text_order.
  - unfold p8_h9_all_text_valid. cbn. repeat constructor.
  - unfold p8_h9_all_text_valid. cbn. repeat constructor.
Qed.

Print Assumptions p8_h9_compare_text_valid_mapped_form.
Print Assumptions p8_h9_compare_text_valid_mapped_members.
Print Assumptions p8_h9_compare_text_valid_mapped_fields.
Print Assumptions p8_h9_raw_text_order_ties_rejected_prefix_before_field_tail.

Section P8H9NormalizationTextInventory.

(* A normalizer may move a whole member or record entry. Preserve one
   occurrence per text leaf, even when distinct positions hold equal text. *)
Local Lemma p8_h9_member_texts_flat_map : forall xs,
  p8_h9_member_texts xs =
  flat_map p8_h9_form_texts (p8_h9_normalizer_members xs).
Proof. induction xs; cbn; [reflexivity|now rewrite IHxs]. Qed.

Local Lemma p8_h9_field_texts_flat_map : forall xs,
  p8_h9_field_texts xs =
  flat_map (fun field => fst field :: p8_h9_form_texts (snd field))
    (p8_h9_normalizer_fields xs).
Proof. induction xs; cbn; [reflexivity|now rewrite IHxs]. Qed.

Local Lemma p8_h9_rearranged_text_inventory_mutual :
  (forall x y, p8_h9_rearranged x y ->
    Permutation (p8_h9_form_texts x) (p8_h9_form_texts y)) /\
  (forall xs ys, p8_h9_rearranged_children xs ys ->
    Permutation (p8_h9_member_texts xs) (p8_h9_member_texts ys)) /\
  (forall xs ys, p8_h9_rearranged_values xs ys ->
    Permutation (p8_h9_field_texts xs) (p8_h9_field_texts ys)).
Proof.
  apply p8_h9_rearranged_mutual_induction.
  - reflexivity.
  - intros xs ys _ Children. exact Children.
  - intros xs ys _ Children. exact Children.
  - intros xs ys Permuted. cbn. rewrite !p8_h9_member_texts_flat_map.
    now apply Permutation_flat_map.
  - intros xs ys _ Values. exact Values.
  - intros xs ys Permuted. cbn. rewrite !p8_h9_field_texts_flat_map.
    now apply Permutation_flat_map.
  - intros x y _ Texts. now symmetry.
  - intros x y z _ First _ Second. now transitivity (p8_h9_form_texts y).
  - reflexivity.
  - intros x y xs ys _ Head _ Tail. cbn. now apply Permutation_app.
  - reflexivity.
  - intros key x y xs ys _ Value _ Tail. cbn.
    now apply perm_skip, Permutation_app.
Qed.

Theorem p8_h9_rearranged_text_inventory : forall x y,
  p8_h9_rearranged x y ->
  Permutation (p8_h9_form_texts x) (p8_h9_form_texts y).
Proof. exact (proj1 p8_h9_rearranged_text_inventory_mutual). Qed.

Theorem p8_h9_normalize_text_inventory : forall f result,
  p8_h9_normalize_form f = Some result ->
  Permutation (p8_h9_form_texts f) (p8_h9_form_texts result).
Proof.
  intros f result Success. apply p8_h9_rearranged_text_inventory.
  now apply p8_h9_normalize_form_rearranges.
Qed.

Theorem p8_h9_rearranged_all_text_valid : forall x y,
  p8_h9_rearranged x y ->
  (p8_h9_all_text_valid x <-> p8_h9_all_text_valid y).
Proof.
  intros x y Related. apply p8_h9_rearranged_text_inventory in Related.
  unfold p8_h9_all_text_valid. split; intro Valid.
  - exact (Permutation_Forall Related Valid).
  - exact (Permutation_Forall (Permutation_sym Related) Valid).
Qed.

Local Fixpoint p8_h9_valid_form_all_text_valid (f : P8D2Form) {struct f} :
  p8_d2_valid_form f = true -> p8_h9_all_text_valid f
with p8_h9_valid_members_all_text_valid (xs : P8D2Forms) {struct xs} :
  p8_d2_valid_forms xs = true -> p8_h9_all_member_text_valid xs
with p8_h9_valid_fields_all_text_valid (xs : P8D2Fields) {struct xs} :
  p8_d2_valid_fields xs = true -> p8_h9_all_field_text_valid xs.
Proof.
  - destruct f; intro Valid; cbn in Valid.
    + unfold p8_h9_all_text_valid. cbn. now constructor.
    + now apply p8_h9_valid_members_all_text_valid.
    + apply andb_true_iff in Valid as [_ Valid].
      now apply p8_h9_valid_members_all_text_valid.
    + apply andb_true_iff in Valid as [_ Valid].
      now apply p8_h9_valid_fields_all_text_valid.
  - destruct xs as [|x tail]; intro Valid.
    + constructor.
    + cbn in Valid. apply andb_true_iff in Valid as [Head Tail].
      unfold p8_h9_all_member_text_valid. cbn. apply Forall_app. split.
      * now apply p8_h9_valid_form_all_text_valid.
      * now apply p8_h9_valid_members_all_text_valid.
  - destruct xs as [|key x tail]; intro Valid.
    + constructor.
    + cbn in Valid. apply andb_true_iff in Valid as [Head Tail].
      apply andb_true_iff in Head as [Key Value].
      unfold p8_h9_all_field_text_valid. cbn. constructor; [exact Key|].
      apply Forall_app. split.
      * now apply p8_h9_valid_form_all_text_valid.
      * now apply p8_h9_valid_fields_all_text_valid.
Qed.

Theorem p8_h9_normalize_refuses_malformed_text : forall f,
  ~ p8_h9_all_text_valid f -> p8_h9_normalize_form f = None.
Proof.
  intros f Malformed. destruct (p8_h9_normalize_form f) as [result|] eqn:Result;
    [|reflexivity].
  apply p8_h9_normalize_valid_representative in Result as [Valid Related].
  exfalso. apply Malformed, (proj2 (p8_h9_rearranged_all_text_valid _ _ Related)).
  now apply p8_h9_valid_form_all_text_valid.
Qed.

Example p8_h9_normalize_text_inventory_keeps_repeated_non_ascii :
  let key := [195; 169] in
  let prefix_extension := [195; 169; 0] in
  let value := P8D2Ordered (P8D2Cons (P8D2Atom key)
    (P8D2Cons (P8D2Atom key) P8D2Nil)) in
  let unsorted := P8D2Record (P8D2FieldCons prefix_extension value
    (P8D2FieldCons key (P8D2Atom []) P8D2FieldNil)) in
  let sorted := P8D2Record (P8D2FieldCons key (P8D2Atom [])
    (P8D2FieldCons prefix_extension value P8D2FieldNil)) in
  p8_h9_normalize_form unsorted = Some sorted /\
  p8_h9_form_texts unsorted = [prefix_extension; key; key; key; []] /\
  p8_h9_form_texts sorted = [key; []; prefix_extension; key; key] /\
  Permutation (p8_h9_form_texts unsorted) (p8_h9_form_texts sorted).
Proof.
  cbv zeta. do 3 (split; [reflexivity|]).
  now apply p8_h9_normalize_text_inventory.
Qed.

End P8H9NormalizationTextInventory.

Print Assumptions p8_h9_member_texts_flat_map.
Print Assumptions p8_h9_field_texts_flat_map.
Print Assumptions p8_h9_rearranged_text_inventory_mutual.
Print Assumptions p8_h9_rearranged_text_inventory.
Print Assumptions p8_h9_normalize_text_inventory.
Print Assumptions p8_h9_rearranged_all_text_valid.
Print Assumptions p8_h9_valid_form_all_text_valid.
Print Assumptions p8_h9_valid_members_all_text_valid.
Print Assumptions p8_h9_valid_fields_all_text_valid.
Print Assumptions p8_h9_normalize_refuses_malformed_text.
Print Assumptions p8_h9_normalize_text_inventory_keeps_repeated_non_ascii.

Section P8H9NormalizationDomainFactors.

(* Separate text acceptance from the recursive uniqueness obligations.
   Only unordered siblings are compared modulo rearrangement. Record keys
   remain attached to their values and are compared for exact equality. *)
Fixpoint p8_h9_collision_free_form (f : P8D2Form) : Prop :=
  match f with
  | P8D2Atom _ => True
  | P8D2Ordered xs => p8_h9_collision_free_members xs
  | P8D2Unordered xs =>
      p8_h9_collision_free_members xs /\
      StronglySorted (fun x y => ~ p8_h9_rearranged x y)
        (p8_h9_normalizer_members xs)
  | P8D2Record xs =>
      p8_h9_collision_free_fields xs /\
      NoDup (map fst (p8_h9_normalizer_fields xs))
  end
with p8_h9_collision_free_members (xs : P8D2Forms) : Prop :=
  match xs with
  | P8D2Nil => True
  | P8D2Cons x tail =>
      p8_h9_collision_free_form x /\ p8_h9_collision_free_members tail
  end
with p8_h9_collision_free_fields (xs : P8D2Fields) : Prop :=
  match xs with
  | P8D2FieldNil => True
  | P8D2FieldCons _ x tail =>
      p8_h9_collision_free_form x /\ p8_h9_collision_free_fields tail
  end.

Fixpoint p8_h9_normalizable_form_factors (f : P8D2Form) {struct f} :
  p8_h9_normalizable_form f <->
  p8_h9_all_text_valid f /\ p8_h9_collision_free_form f
with p8_h9_normalizable_members_factors (xs : P8D2Forms) {struct xs} :
  p8_h9_normalizable_children xs <->
  p8_h9_all_member_text_valid xs /\ p8_h9_collision_free_members xs
with p8_h9_normalizable_fields_factors (xs : P8D2Fields) {struct xs} :
  p8_h9_normalizable_values xs <->
  p8_h9_all_field_text_valid xs /\ p8_h9_collision_free_fields xs.
Proof.
  - destruct f as [bytes|xs|xs|xs].
    + unfold p8_h9_all_text_valid. cbn. rewrite Forall_cons_iff.
      split; [intro Valid; repeat constructor; exact Valid|tauto].
    + exact (p8_h9_normalizable_members_factors xs).
    + unfold p8_h9_all_text_valid.
      change (p8_h9_normalizable_children xs /\
        StronglySorted (fun x y => ~ p8_h9_rearranged x y)
          (p8_h9_normalizer_members xs) <->
        p8_h9_all_member_text_valid xs /\
        (p8_h9_collision_free_members xs /\
          StronglySorted (fun x y => ~ p8_h9_rearranged x y)
            (p8_h9_normalizer_members xs))).
      rewrite (p8_h9_normalizable_members_factors xs). tauto.
    + unfold p8_h9_all_text_valid.
      change (p8_h9_normalizable_values xs /\
        NoDup (map fst (p8_h9_normalizer_fields xs)) <->
        p8_h9_all_field_text_valid xs /\
        (p8_h9_collision_free_fields xs /\
          NoDup (map fst (p8_h9_normalizer_fields xs)))).
      rewrite (p8_h9_normalizable_fields_factors xs). tauto.
  - destruct xs as [|x tail].
    + split; [intro; split; constructor|intro; exact I].
    + unfold p8_h9_all_member_text_valid at 1.
      cbn.
      rewrite Forall_app.
      change (p8_h9_normalizable_form x /\ p8_h9_normalizable_children tail <->
        (p8_h9_all_text_valid x /\ p8_h9_all_member_text_valid tail) /\
        (p8_h9_collision_free_form x /\ p8_h9_collision_free_members tail)).
      rewrite (p8_h9_normalizable_form_factors x),
        (p8_h9_normalizable_members_factors tail). tauto.
  - destruct xs as [|key x tail].
    + split; [intro; split; constructor|intro; exact I].
    + unfold p8_h9_all_field_text_valid at 1.
      cbn.
      rewrite Forall_cons_iff, Forall_app.
      change (p8_d2_text_valid key = true /\ p8_h9_normalizable_form x /\
        p8_h9_normalizable_values tail <->
        (p8_d2_text_valid key = true /\
          p8_h9_all_text_valid x /\ p8_h9_all_field_text_valid tail) /\
        (p8_h9_collision_free_form x /\ p8_h9_collision_free_fields tail)).
      rewrite (p8_h9_normalizable_form_factors x),
        (p8_h9_normalizable_fields_factors tail). tauto.
Qed.

Theorem p8_h9_normalize_refusal_on_valid_text : forall f,
  p8_h9_all_text_valid f ->
  (p8_h9_normalize_form f = None <-> ~ p8_h9_collision_free_form f).
Proof.
  intros f Text. rewrite p8_h9_normalize_refusal_iff,
    p8_h9_normalizable_form_factors. tauto.
Qed.

Example p8_h9_normalize_refuses_collision_with_valid_prefix_keys :
  let key := [195; 169] in
  let extended_key := [195; 169; 0] in
  let a := P8D2Atom key in
  let b := P8D2Atom extended_key in
  let left := P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil)) in
  let right := P8D2Unordered (P8D2Cons b (P8D2Cons a P8D2Nil)) in
  let form := P8D2Record (P8D2FieldCons key
    (P8D2Unordered (P8D2Cons left (P8D2Cons right P8D2Nil)))
    (P8D2FieldCons extended_key b P8D2FieldNil)) in
  p8_h9_all_text_valid form /\ ~ p8_h9_collision_free_form form /\
  p8_h9_normalize_form form = None.
Proof.
  cbv zeta.
  split; [unfold p8_h9_all_text_valid; cbn; repeat constructor|].
  split; [|reflexivity].
  cbn. intros [[[_ Distinct] _] _].
  inversion Distinct as [|head tail Tail Fresh].
  apply (Forall_inv Fresh).
  apply p8_h9_rearranged_unordered_permutation. cbn. apply perm_swap.
Qed.

Example p8_h9_normalize_refuses_malformed_without_collision :
  let form := P8D2Record (P8D2FieldCons [195; 169]
    (P8D2Ordered (P8D2Cons (P8D2Atom [195]) P8D2Nil)) P8D2FieldNil) in
  p8_h9_collision_free_form form /\ ~ p8_h9_all_text_valid form /\
  p8_h9_normalize_form form = None.
Proof.
  cbv zeta. split.
  - cbn. repeat constructor. tauto.
  - split; [|reflexivity].
    unfold p8_h9_all_text_valid. cbn. intro Valid.
    apply Forall_inv_tail, Forall_inv in Valid. discriminate.
Qed.

End P8H9NormalizationDomainFactors.

Print Assumptions p8_h9_normalizable_form_factors.
Print Assumptions p8_h9_normalizable_members_factors.
Print Assumptions p8_h9_normalizable_fields_factors.
Print Assumptions p8_h9_normalize_refusal_on_valid_text.
Print Assumptions p8_h9_normalize_refuses_collision_with_valid_prefix_keys.
Print Assumptions p8_h9_normalize_refuses_malformed_without_collision.

Section P8H9CollisionFreeTextMap.

Context (transform : list nat -> list nat).
Hypothesis InjectiveText :
  forall x y, transform x = transform y -> x = y.

(* This concerns the uniqueness obligations even when some text is malformed.
   Injectivity alone suffices: the order and validity of the images may change. *)
Local Lemma p8_h9_unordered_distinct_injective_text_map : forall members,
  StronglySorted (fun x y => ~ p8_h9_rearranged x y)
    (map (p8_h9_map_text transform) members) <->
  StronglySorted (fun x y => ~ p8_h9_rearranged x y) members.
Proof.
  induction members as [|head tail IH]; cbn.
  - split; intro; constructor.
  - split; intro Distinct; inversion Distinct as [|? ? Rest Head];
      constructor; try now apply IH.
    + rewrite Forall_forall in Head |- *.
      intros other Present Related.
      apply (Head (p8_h9_map_text transform other)).
      * now apply in_map.
      * now apply p8_h9_rearranged_text_map.
    + rewrite Forall_forall in Head |- *.
      intros mapped Present Related.
      apply in_map_iff in Present as [other [Same Present]].
      subst mapped. apply (Head _ Present).
      now apply (p8_h9_rearranged_injective_text_map transform InjectiveText).
Qed.

Local Lemma p8_h9_record_keys_injective_text_map : forall fields,
  NoDup (map fst
    (p8_h9_normalizer_fields (p8_h9_map_field_text transform fields))) <->
  NoDup (map fst (p8_h9_normalizer_fields fields)).
Proof.
  intro fields. rewrite p8_h9_normalizer_fields_map.
  replace (map fst (map (p8_h9_map_entry_text transform)
    (p8_h9_normalizer_fields fields))) with
    (map transform (map fst (p8_h9_normalizer_fields fields))) by
    (rewrite !map_map; reflexivity).
  generalize (map fst (p8_h9_normalizer_fields fields)) as keys.
  intro keys. induction keys as [|key tail IH]; cbn.
  - split; intro; constructor.
  - rewrite !NoDup_cons_iff, IH.
    split; intros [Fresh Rest]; split; try exact Rest.
    + intro Same. apply Fresh. now apply in_map.
    + intro Same. apply in_map_iff in Same as [other [Equal Present]].
      apply InjectiveText in Equal. now subst other.
Qed.

Fixpoint p8_h9_collision_free_form_injective_text_map (f : P8D2Form)
    {struct f} :
  p8_h9_collision_free_form (p8_h9_map_text transform f) <->
  p8_h9_collision_free_form f
with p8_h9_collision_free_members_injective_text_map (xs : P8D2Forms)
    {struct xs} :
  p8_h9_collision_free_members (p8_h9_map_member_text transform xs) <->
  p8_h9_collision_free_members xs
with p8_h9_collision_free_fields_injective_text_map (xs : P8D2Fields)
    {struct xs} :
  p8_h9_collision_free_fields (p8_h9_map_field_text transform xs) <->
  p8_h9_collision_free_fields xs.
Proof.
  - destruct f as [bytes|xs|xs|xs]; cbn.
    + reflexivity.
    + apply p8_h9_collision_free_members_injective_text_map.
    + rewrite (p8_h9_collision_free_members_injective_text_map xs),
        p8_h9_normalizer_members_map, p8_h9_unordered_distinct_injective_text_map.
      reflexivity.
    + rewrite (p8_h9_collision_free_fields_injective_text_map xs),
        p8_h9_record_keys_injective_text_map. reflexivity.
  - destruct xs as [|x tail]; cbn; [reflexivity|].
    rewrite (p8_h9_collision_free_form_injective_text_map x),
      (p8_h9_collision_free_members_injective_text_map tail). reflexivity.
  - destruct xs as [|key value tail]; cbn; [reflexivity|].
    rewrite (p8_h9_collision_free_form_injective_text_map value),
      (p8_h9_collision_free_fields_injective_text_map tail). reflexivity.
Qed.

End P8H9CollisionFreeTextMap.

Example p8_h9_injective_text_map_can_invalidate_distinct_fields :
  let prefix := [195; 169] in
  let extended := [195; 169; 0] in
  let value := P8D2Ordered (P8D2Cons (P8D2Atom prefix) P8D2Nil) in
  let form := P8D2Record (P8D2FieldCons prefix value
    (P8D2FieldCons extended value P8D2FieldNil)) in
  let mapped := p8_h9_map_text (cons 128) form in
  p8_h9_all_text_valid form /\
  p8_h9_collision_free_form mapped /\
  ~ p8_h9_all_text_valid mapped.
Proof.
  cbv zeta.
  split; [unfold p8_h9_all_text_valid; cbn; repeat constructor|].
  split.
  - assert (forall x y : list nat, 128 :: x = 128 :: y -> x = y) as Injective.
    { intros x y Same. now inversion Same. }
    apply (proj2 (p8_h9_collision_free_form_injective_text_map
      (cons 128) Injective _)).
    cbn. split; [tauto|].
    constructor; [intros [Same|[]]; discriminate|].
    constructor; [tauto|constructor].
  - unfold p8_h9_all_text_valid. cbn. intro Valid.
    apply Forall_inv in Valid. discriminate.
Qed.

Print Assumptions p8_h9_unordered_distinct_injective_text_map.
Print Assumptions p8_h9_record_keys_injective_text_map.
Print Assumptions p8_h9_collision_free_form_injective_text_map.
Print Assumptions p8_h9_collision_free_members_injective_text_map.
Print Assumptions p8_h9_collision_free_fields_injective_text_map.
Print Assumptions p8_h9_injective_text_map_can_invalidate_distinct_fields.

Section P8H9NormalizeInjectiveTextMap.

Context (transform : list nat -> list nat).
Hypothesis InjectiveText :
  forall x y, transform x = transform y -> x = y.
Hypothesis TextValidity :
  forall bytes, p8_d2_text_valid (transform bytes) = p8_d2_text_valid bytes.

Local Fixpoint p8_h9_map_form_texts (f : P8D2Form) {struct f} :
  p8_h9_form_texts (p8_h9_map_text transform f) =
    map transform (p8_h9_form_texts f)
with p8_h9_map_member_texts (xs : P8D2Forms) {struct xs} :
  p8_h9_member_texts (p8_h9_map_member_text transform xs) =
    map transform (p8_h9_member_texts xs)
with p8_h9_map_field_texts (xs : P8D2Fields) {struct xs} :
  p8_h9_field_texts (p8_h9_map_field_text transform xs) =
    map transform (p8_h9_field_texts xs).
Proof.
  - destruct f; cbn; try reflexivity;
      first [apply p8_h9_map_member_texts | apply p8_h9_map_field_texts].
  - destruct xs as [|x tail]; cbn; [reflexivity|].
    now rewrite map_app, (p8_h9_map_form_texts x), (p8_h9_map_member_texts tail).
  - destruct xs as [|key value tail]; cbn; [reflexivity|].
    now rewrite map_app, (p8_h9_map_form_texts value), (p8_h9_map_field_texts tail).
Qed.

Theorem p8_h9_normalizable_injective_text_map : forall f,
  p8_h9_normalizable_form (p8_h9_map_text transform f) <->
  p8_h9_normalizable_form f.
Proof.
  intro f. rewrite !p8_h9_normalizable_form_factors,
    (p8_h9_collision_free_form_injective_text_map transform InjectiveText f).
  unfold p8_h9_all_text_valid. rewrite p8_h9_map_form_texts, Forall_map.
  assert (Text : Forall (fun bytes => p8_d2_text_valid (transform bytes) = true)
      (p8_h9_form_texts f) <->
      Forall (fun bytes => p8_d2_text_valid bytes = true) (p8_h9_form_texts f)).
  { rewrite !Forall_forall. split; intros Valid bytes Present.
    - specialize (Valid bytes Present). now rewrite TextValidity in Valid.
    - rewrite TextValidity. now apply Valid. }
  now rewrite Text.
Qed.

Theorem p8_h9_normalize_refusal_injective_text_map : forall f,
  p8_h9_normalize_form (p8_h9_map_text transform f) = None <->
  p8_h9_normalize_form f = None.
Proof.
  intro f. now rewrite !p8_h9_normalize_refusal_iff,
    p8_h9_normalizable_injective_text_map.
Qed.

(* Mapping can change the order of valid keys or siblings. Re-normalizing
   the mapped representative restores the canonical order of the image. *)
Theorem p8_h9_normalize_injective_text_map_renormalizes : forall f,
  p8_h9_normalize_form (p8_h9_map_text transform f) =
  match p8_h9_normalize_form f with
  | Some representative =>
      p8_h9_normalize_form (p8_h9_map_text transform representative)
  | None => None
  end.
Proof.
  intro f. destruct (p8_h9_normalize_form f) as [representative|] eqn:Result.
  - apply p8_h9_normalize_rearranged, p8_h9_rearranged_text_map.
    now apply p8_h9_normalize_form_rearranges.
  - now apply p8_h9_normalize_refusal_injective_text_map.
Qed.

(* Equality of canonical forms is invariant even when less-than and
   greater-than are exchanged by the mapping. *)
Theorem p8_h9_compare_normalized_eq_injective_text_map : forall x y,
  p8_h9_compare_normalized (p8_h9_map_text transform x)
    (p8_h9_map_text transform y) = Some Eq <->
  p8_h9_compare_normalized x y = Some Eq.
Proof.
  intros x y. now rewrite !p8_h9_compare_normalized_eq_iff,
    p8_h9_normalizable_injective_text_map,
    (p8_h9_rearranged_injective_text_map transform InjectiveText).
Qed.

End P8H9NormalizeInjectiveTextMap.

(* Swap two valid UTF-8 streams, one a proper prefix of the other. The
   mapped record must be normalized again to bring its keys into order. *)
Example p8_h9_swap_non_ascii_prefix_reorders_nested_normal_form :
  let prefix := [195; 169] in
  let extended := [195; 169; 0] in
  let transform := fun bytes =>
    if list_eq_dec Nat.eq_dec bytes prefix then extended
    else if list_eq_dec Nat.eq_dec bytes extended then prefix else bytes in
  let atom := P8D2Atom prefix in
  let nested := P8D2Ordered (P8D2Cons (P8D2Atom extended) P8D2Nil) in
  let original := P8D2Record (P8D2FieldCons prefix atom
    (P8D2FieldCons extended nested P8D2FieldNil)) in
  let swapped := p8_h9_map_text transform original in
  let expected := P8D2Record
    (P8D2FieldCons prefix (P8D2Ordered (P8D2Cons atom P8D2Nil))
      (P8D2FieldCons extended (P8D2Atom extended) P8D2FieldNil)) in
  p8_h9_normalize_form original = Some original /\
  p8_d2_valid_form swapped = false /\
  p8_h9_normalize_form swapped = Some expected /\
  p8_h9_compare_normalized swapped expected = Some Eq.
Proof. vm_compute. repeat split. Qed.

Print Assumptions p8_h9_map_form_texts.
Print Assumptions p8_h9_map_member_texts.
Print Assumptions p8_h9_map_field_texts.
Print Assumptions p8_h9_normalizable_injective_text_map.
Print Assumptions p8_h9_normalize_refusal_injective_text_map.
Print Assumptions p8_h9_normalize_injective_text_map_renormalizes.
Print Assumptions p8_h9_compare_normalized_eq_injective_text_map.
Print Assumptions p8_h9_swap_non_ascii_prefix_reorders_nested_normal_form.

Section P8H9NormalizeTextInjectionOnValidStreams.

Context (transform : list nat -> list nat).
Hypothesis TextValidity :
  forall bytes, p8_d2_text_valid (transform bytes) = p8_d2_text_valid bytes.
Hypothesis InjectiveOnValid :
  forall x y, p8_d2_text_valid x = true -> p8_d2_text_valid y = true ->
    transform x = transform y -> x = y.

(* Keep malformed streams unchanged to get a globally injective map.
   Every accepted form has the same image with either text map. *)
Local Definition p8_h9_guard_invalid_text (bytes : list nat) : list nat :=
  if p8_d2_text_valid bytes then transform bytes else bytes.

Local Lemma p8_h9_guard_text_validity : forall bytes,
  p8_d2_text_valid (p8_h9_guard_invalid_text bytes) = p8_d2_text_valid bytes.
Proof.
  intro bytes. unfold p8_h9_guard_invalid_text.
  now destruct (p8_d2_text_valid bytes) eqn:Valid; rewrite ?TextValidity, Valid.
Qed.

Local Lemma p8_h9_guard_text_injective : forall x y,
  p8_h9_guard_invalid_text x = p8_h9_guard_invalid_text y -> x = y.
Proof.
  intros x y Equal.
  pose proof (f_equal p8_d2_text_valid Equal) as Validity.
  rewrite !p8_h9_guard_text_validity in Validity.
  unfold p8_h9_guard_invalid_text in Equal. rewrite <- Validity in Equal.
  destruct (p8_d2_text_valid x) eqn:Valid; [|exact Equal].
  apply (InjectiveOnValid x y Valid); [now rewrite <- Validity|exact Equal].
Qed.

Local Fixpoint p8_h9_guard_form_agrees (f : P8D2Form) {struct f} :
  p8_h9_all_text_valid f ->
  p8_h9_map_text p8_h9_guard_invalid_text f = p8_h9_map_text transform f
with p8_h9_guard_members_agree (xs : P8D2Forms) {struct xs} :
  p8_h9_all_member_text_valid xs ->
  p8_h9_map_member_text p8_h9_guard_invalid_text xs =
  p8_h9_map_member_text transform xs
with p8_h9_guard_fields_agree (xs : P8D2Fields) {struct xs} :
  p8_h9_all_field_text_valid xs ->
  p8_h9_map_field_text p8_h9_guard_invalid_text xs =
  p8_h9_map_field_text transform xs.
Proof.
  - destruct f as [bytes|xs|xs|xs]; intro Valid; cbn.
    + unfold p8_h9_all_text_valid in Valid.
      unfold p8_h9_guard_invalid_text. now rewrite (Forall_inv Valid).
    + now rewrite (p8_h9_guard_members_agree xs Valid).
    + now rewrite (p8_h9_guard_members_agree xs Valid).
    + now rewrite (p8_h9_guard_fields_agree xs Valid).
  - destruct xs as [|x tail]; intro Valid; cbn; [reflexivity|].
    unfold p8_h9_all_member_text_valid in Valid. cbn in Valid.
    apply Forall_app in Valid as [Head Tail].
    now rewrite (p8_h9_guard_form_agrees x Head), (p8_h9_guard_members_agree tail Tail).
  - destruct xs as [|key x tail]; intro Valid; cbn; [reflexivity|].
    unfold p8_h9_all_field_text_valid in Valid. cbn in Valid.
    apply Forall_cons_iff in Valid as [Key Valid].
    apply Forall_app in Valid as [Value Tail].
    unfold p8_h9_guard_invalid_text at 1.
    now rewrite Key, (p8_h9_guard_form_agrees x Value),
      (p8_h9_guard_fields_agree tail Tail).
Qed.

Local Lemma p8_h9_all_text_valid_map_iff : forall mapText f,
  (forall bytes, p8_d2_text_valid (mapText bytes) = p8_d2_text_valid bytes) ->
  (p8_h9_all_text_valid (p8_h9_map_text mapText f) <-> p8_h9_all_text_valid f).
Proof.
  intros mapText f Preserves.
  unfold p8_h9_all_text_valid.
  rewrite p8_h9_map_form_texts, Forall_map, !Forall_forall.
  split; intros Valid bytes Present; specialize (Valid bytes Present);
    now rewrite Preserves in *.
Qed.

Local Lemma p8_h9_normalize_guarded_text_agrees : forall f,
  p8_h9_normalize_form (p8_h9_map_text p8_h9_guard_invalid_text f) =
  p8_h9_normalize_form (p8_h9_map_text transform f).
Proof.
  intro f.
  assert (Accepted : forall mapText representative,
    (forall bytes, p8_d2_text_valid (mapText bytes) = p8_d2_text_valid bytes) ->
    p8_h9_normalize_form (p8_h9_map_text mapText f) = Some representative ->
    p8_h9_all_text_valid f).
  { intros mapText representative Preserves Normalizes.
    assert (Domain : p8_h9_normalizable_form (p8_h9_map_text mapText f)).
    { apply p8_h9_normalize_form_domain. now exists representative. }
    apply (proj1 (p8_h9_all_text_valid_map_iff mapText f Preserves)).
    exact (proj1 (proj1 (p8_h9_normalizable_form_factors _) Domain)). }
  destruct (p8_h9_normalize_form (p8_h9_map_text p8_h9_guard_invalid_text f))
    as [guarded|] eqn:Guarded.
  - rewrite (p8_h9_guard_form_agrees f
      (Accepted _ _ p8_h9_guard_text_validity Guarded)) in Guarded.
    now rewrite Guarded.
  - destruct (p8_h9_normalize_form (p8_h9_map_text transform f))
      as [mapped|] eqn:Mapped; [|reflexivity].
    rewrite (p8_h9_guard_form_agrees f (Accepted _ _ TextValidity Mapped)),
      Mapped in Guarded. discriminate.
Qed.

Theorem p8_h9_normalize_refusal_injective_on_valid_text : forall f,
  p8_h9_normalize_form (p8_h9_map_text transform f) = None <->
  p8_h9_normalize_form f = None.
Proof.
  intro f. rewrite <- p8_h9_normalize_guarded_text_agrees.
  now apply p8_h9_normalize_refusal_injective_text_map;
    [apply p8_h9_guard_text_injective | apply p8_h9_guard_text_validity].
Qed.

Theorem p8_h9_normalize_injective_on_valid_text_renormalizes : forall f,
  p8_h9_normalize_form (p8_h9_map_text transform f) =
  match p8_h9_normalize_form f with
  | Some representative =>
      p8_h9_normalize_form (p8_h9_map_text transform representative)
  | None => None
  end.
Proof.
  intro f. rewrite <- p8_h9_normalize_guarded_text_agrees.
  rewrite (p8_h9_normalize_injective_text_map_renormalizes _
    p8_h9_guard_text_injective p8_h9_guard_text_validity).
  destruct (p8_h9_normalize_form f); [apply p8_h9_normalize_guarded_text_agrees|reflexivity].
Qed.

Theorem p8_h9_compare_normalized_eq_injective_on_valid_text : forall x y,
  p8_h9_compare_normalized (p8_h9_map_text transform x)
    (p8_h9_map_text transform y) = Some Eq <->
  p8_h9_compare_normalized x y = Some Eq.
Proof.
  intros x y.
  assert (Compare : p8_h9_compare_normalized (p8_h9_map_text transform x)
      (p8_h9_map_text transform y) =
    p8_h9_compare_normalized (p8_h9_map_text p8_h9_guard_invalid_text x)
      (p8_h9_map_text p8_h9_guard_invalid_text y)).
  { unfold p8_h9_compare_normalized. now rewrite !p8_h9_normalize_guarded_text_agrees. }
  rewrite Compare.
  now apply p8_h9_compare_normalized_eq_injective_text_map;
    [apply p8_h9_guard_text_injective | apply p8_h9_guard_text_validity].
Qed.

End P8H9NormalizeTextInjectionOnValidStreams.

Example p8_h9_nonmonotone_valid_injection_collapses_only_malformed :
  let key := [195; 169] in
  let extended := [195; 169; 0] in
  let transform := fun bytes =>
    if p8_d2_text_valid bytes then
      if list_eq_dec Nat.eq_dec bytes key then extended
      else if list_eq_dec Nat.eq_dec bytes extended then key else bytes
    else [128] in
  let value := fun bytes => P8D2Ordered (P8D2Cons (P8D2Atom bytes) P8D2Nil) in
  let record := fun bytes => P8D2Record
    (P8D2FieldCons key (value key)
      (P8D2FieldCons extended (value bytes) P8D2FieldNil)) in
  let expected := P8D2Record
    (P8D2FieldCons key (value key)
      (P8D2FieldCons extended (value extended) P8D2FieldNil)) in
  transform [254] = transform [255] /\
  p8_d2_valid_form (p8_h9_map_text transform (record extended)) = false /\
  p8_h9_normalize_form (p8_h9_map_text transform (record extended)) = Some expected /\
  p8_h9_normalize_form (p8_h9_map_text transform (record [254])) = None /\
  p8_h9_normalize_form (p8_h9_map_text transform (record [255])) = None.
Proof. vm_compute. repeat split. Qed.

Print Assumptions p8_h9_guard_text_validity.
Print Assumptions p8_h9_guard_text_injective.
Print Assumptions p8_h9_guard_form_agrees.
Print Assumptions p8_h9_guard_members_agree.
Print Assumptions p8_h9_guard_fields_agree.
Print Assumptions p8_h9_all_text_valid_map_iff.
Print Assumptions p8_h9_normalize_guarded_text_agrees.
Print Assumptions p8_h9_normalize_refusal_injective_on_valid_text.
Print Assumptions p8_h9_normalize_injective_on_valid_text_renormalizes.
Print Assumptions p8_h9_compare_normalized_eq_injective_on_valid_text.
Print Assumptions p8_h9_nonmonotone_valid_injection_collapses_only_malformed.

Section P8H9SubtreeReplacement.

(* The hole is a form position. A field frame fixes the key as well as
   every sibling, so filling the hole cannot change its key attachment. *)
Inductive p8_h9_form_context : Type :=
| P8H9Hole : p8_h9_form_context
| P8H9OrderedAt : p8_h9_member_context -> p8_h9_form_context
| P8H9UnorderedAt : p8_h9_member_context -> p8_h9_form_context
| P8H9RecordAt : p8_h9_field_context -> p8_h9_form_context
with p8_h9_member_context : Type :=
| P8H9MemberHere : p8_h9_form_context -> P8D2Forms -> p8_h9_member_context
| P8H9MemberAfter : P8D2Form -> p8_h9_member_context -> p8_h9_member_context
with p8_h9_field_context : Type :=
| P8H9FieldHere :
    list nat -> p8_h9_form_context -> P8D2Fields -> p8_h9_field_context
| P8H9FieldAfter :
    list nat -> P8D2Form -> p8_h9_field_context -> p8_h9_field_context.

Fixpoint p8_h9_fill_form (ctx : p8_h9_form_context) (f : P8D2Form) : P8D2Form :=
  match ctx with
  | P8H9Hole => f
  | P8H9OrderedAt members => P8D2Ordered (p8_h9_fill_members members f)
  | P8H9UnorderedAt members => P8D2Unordered (p8_h9_fill_members members f)
  | P8H9RecordAt fields => P8D2Record (p8_h9_fill_fields fields f)
  end
with p8_h9_fill_members (ctx : p8_h9_member_context) (f : P8D2Form) : P8D2Forms :=
  match ctx with
  | P8H9MemberHere here tail => P8D2Cons (p8_h9_fill_form here f) tail
  | P8H9MemberAfter head rest => P8D2Cons head (p8_h9_fill_members rest f)
  end
with p8_h9_fill_fields (ctx : p8_h9_field_context) (f : P8D2Form) : P8D2Fields :=
  match ctx with
  | P8H9FieldHere key here tail => P8D2FieldCons key (p8_h9_fill_form here f) tail
  | P8H9FieldAfter key value rest =>
      P8D2FieldCons key value (p8_h9_fill_fields rest f)
  end.

(* Raw comparison reaches the hole through equal prefixes. On a tie it
   compares identical suffixes, even if the shared context is malformed. *)
Fixpoint p8_h9_compare_filled_form (ctx : p8_h9_form_context) {struct ctx} :
  forall x y,
    p8_d2_compare_form (p8_h9_fill_form ctx x) (p8_h9_fill_form ctx y) =
    p8_d2_compare_form x y
with p8_h9_compare_filled_members (ctx : p8_h9_member_context) {struct ctx} :
  forall x y,
    p8_d2_compare_forms (p8_h9_fill_members ctx x) (p8_h9_fill_members ctx y) =
    p8_d2_compare_form x y
with p8_h9_compare_filled_fields (ctx : p8_h9_field_context) {struct ctx} :
  forall x y,
    p8_d2_compare_fields (p8_h9_fill_fields ctx x) (p8_h9_fill_fields ctx y) =
    p8_d2_compare_form x y.
Proof.
  - destruct ctx; intros x y; cbn.
    + reflexivity.
    + apply p8_h9_compare_filled_members.
    + apply p8_h9_compare_filled_members.
    + apply p8_h9_compare_filled_fields.
  - destruct ctx as [here tail | head rest]; intros x y; cbn.
    + rewrite (p8_h9_compare_filled_form here x y).
      destruct (p8_d2_compare_form x y); cbn;
        auto using p8_h9_compare_forms_reflexive.
    + rewrite (p8_h9_compare_form_reflexive head).
      apply p8_h9_compare_filled_members.
  - destruct ctx as [key here tail | key head rest]; intros x y; cbn;
      rewrite (p8_h9_compare_bytes_reflexive key).
    + rewrite (p8_h9_compare_filled_form here x y).
      destruct (p8_d2_compare_form x y); cbn;
        auto using p8_h9_compare_fields_reflexive.
    + rewrite (p8_h9_compare_form_reflexive head).
      apply p8_h9_compare_filled_fields.
Qed.

(* Equal subtree normalization results are interchangeable, including
   refusal and collisions discovered later in an enclosing collection. *)
Fixpoint p8_h9_normalize_filled_form (ctx : p8_h9_form_context) {struct ctx} :
  forall x y, p8_h9_normalize_form x = p8_h9_normalize_form y ->
    p8_h9_normalize_form (p8_h9_fill_form ctx x) =
    p8_h9_normalize_form (p8_h9_fill_form ctx y)
with p8_h9_normalize_filled_members (ctx : p8_h9_member_context) {struct ctx} :
  forall x y, p8_h9_normalize_form x = p8_h9_normalize_form y ->
    p8_h9_normalize_children (p8_h9_fill_members ctx x) =
    p8_h9_normalize_children (p8_h9_fill_members ctx y)
with p8_h9_normalize_filled_fields (ctx : p8_h9_field_context) {struct ctx} :
  forall x y, p8_h9_normalize_form x = p8_h9_normalize_form y ->
    p8_h9_normalize_values (p8_h9_fill_fields ctx x) =
    p8_h9_normalize_values (p8_h9_fill_fields ctx y).
Proof.
  - destruct ctx as [|members|members|fields]; intros x y Normalized; cbn.
    + exact Normalized.
    + now rewrite (p8_h9_normalize_filled_members members x y Normalized).
    + now rewrite (p8_h9_normalize_filled_members members x y Normalized).
    + now rewrite (p8_h9_normalize_filled_fields fields x y Normalized).
  - destruct ctx as [here tail | head rest]; intros x y Normalized; cbn.
    + now rewrite (p8_h9_normalize_filled_form here x y Normalized).
    + now rewrite (p8_h9_normalize_filled_members rest x y Normalized).
  - destruct ctx as [key here tail | key head rest]; intros x y Normalized; cbn.
    + now rewrite (p8_h9_normalize_filled_form here x y Normalized).
    + now rewrite (p8_h9_normalize_filled_fields rest x y Normalized).
Qed.

Corollary p8_h9_normalize_filled_representative : forall ctx x result,
  p8_h9_normalize_form x = Some result ->
  p8_h9_normalize_form (p8_h9_fill_form ctx x) =
  p8_h9_normalize_form (p8_h9_fill_form ctx result).
Proof.
  intros ctx x result Normalized.
  apply p8_h9_normalize_filled_form.
  rewrite Normalized. symmetry.
  exact (p8_h9_normalize_idempotent x result Normalized).
Qed.

Example p8_h9_filled_record_compares_non_ascii_prefix_after_ties :
  let key := [195; 169] in
  let malformed := P8D2Atom [192; 128] in
  let ctx :=
    P8H9RecordAt (P8H9FieldAfter key malformed
      (P8H9FieldHere (key ++ [0])
        (P8H9OrderedAt (P8H9MemberAfter malformed
          (P8H9MemberHere P8H9Hole (P8D2Cons malformed P8D2Nil))))
        P8D2FieldNil)) in
  p8_d2_compare_form (p8_h9_fill_form ctx (P8D2Atom key))
    (p8_h9_fill_form ctx (P8D2Atom (key ++ [0]))) = Lt.
Proof. reflexivity. Qed.

Example p8_h9_filled_unordered_collision_survives_subtree_normalization :
  let x := P8D2Atom [195; 169] in
  let y := P8D2Atom [195; 169; 0] in
  let original := P8D2Unordered (P8D2Cons y (P8D2Cons x P8D2Nil)) in
  let normalized := P8D2Unordered (P8D2Cons x (P8D2Cons y P8D2Nil)) in
  let ctx := P8H9UnorderedAt
    (P8H9MemberAfter normalized (P8H9MemberHere P8H9Hole P8D2Nil)) in
  p8_h9_normalize_form original = Some normalized /\
  p8_h9_normalize_form (p8_h9_fill_form ctx original) = None /\
  p8_h9_normalize_form (p8_h9_fill_form ctx normalized) = None.
Proof. repeat split; reflexivity. Qed.

End P8H9SubtreeReplacement.

Print Assumptions p8_h9_compare_filled_form.
Print Assumptions p8_h9_compare_filled_members.
Print Assumptions p8_h9_compare_filled_fields.
Print Assumptions p8_h9_normalize_filled_form.
Print Assumptions p8_h9_normalize_filled_members.
Print Assumptions p8_h9_normalize_filled_fields.
Print Assumptions p8_h9_normalize_filled_representative.
Print Assumptions p8_h9_filled_record_compares_non_ascii_prefix_after_ties.
Print Assumptions p8_h9_filled_unordered_collision_survives_subtree_normalization.

Section P8H9SubtreeCancellation.

(* Successful normalization may move members and entries. Cancel the
   normalized siblings in the permutation before recursing into the hole. *)
Fixpoint p8_h9_normalize_filled_form_cancel
    (ctx : p8_h9_form_context) {struct ctx} :
  forall x y result,
    p8_h9_normalize_form (p8_h9_fill_form ctx x) = Some result ->
    p8_h9_normalize_form (p8_h9_fill_form ctx y) = Some result ->
    exists subtree,
      p8_h9_normalize_form x = Some subtree /\
      p8_h9_normalize_form y = Some subtree
with p8_h9_normalize_filled_members_cancel
    (ctx : p8_h9_member_context) {struct ctx} :
  forall x y left right,
    p8_h9_normalize_children (p8_h9_fill_members ctx x) = Some left ->
    p8_h9_normalize_children (p8_h9_fill_members ctx y) = Some right ->
    Permutation (p8_h9_normalizer_members left) (p8_h9_normalizer_members right) ->
    exists subtree,
      p8_h9_normalize_form x = Some subtree /\
      p8_h9_normalize_form y = Some subtree
with p8_h9_normalize_filled_fields_cancel
    (ctx : p8_h9_field_context) {struct ctx} :
  forall x y left right,
    p8_h9_normalize_values (p8_h9_fill_fields ctx x) = Some left ->
    p8_h9_normalize_values (p8_h9_fill_fields ctx y) = Some right ->
    Permutation (p8_h9_normalizer_fields left) (p8_h9_normalizer_fields right) ->
    exists subtree,
      p8_h9_normalize_form x = Some subtree /\
      p8_h9_normalize_form y = Some subtree.
Proof.
  - destruct ctx as [|members|members|fields]; intros x y result Left Right;
      cbn in Left, Right.
    + now exists result.
    + destruct (p8_h9_normalize_children (p8_h9_fill_members members x))
        as [children|] eqn:Children; [|discriminate].
      destruct (p8_h9_normalize_children (p8_h9_fill_members members y))
        as [other|] eqn:Other; [|discriminate].
      injection Left as <-. injection Right as <-.
      eapply (p8_h9_normalize_filled_members_cancel members);
        [exact Children|exact Other|reflexivity].
    + destruct (p8_h9_normalize_children (p8_h9_fill_members members x))
        as [children|] eqn:Children; [|discriminate].
      destruct (p8_h9_normalize_children (p8_h9_fill_members members y))
        as [other|] eqn:Other; [|discriminate].
      destruct (p8_h9_normalize_members_order children)
        as [sorted|] eqn:Sort; [|discriminate].
      destruct (p8_h9_normalize_members_order other)
        as [sorted'|] eqn:Sort'; [|discriminate].
      injection Left as <-. injection Right as <-.
      eapply (p8_h9_normalize_filled_members_cancel members);
        [exact Children|exact Other|].
      eapply Permutation_trans.
      * exact (p8_h9_normalize_members_order_rearranges _ _ Sort).
      * apply Permutation_sym. exact (p8_h9_normalize_members_order_rearranges _ _ Sort').
    + destruct (p8_h9_normalize_values (p8_h9_fill_fields fields x))
        as [entries|] eqn:Entries; [|discriminate].
      destruct (p8_h9_normalize_values (p8_h9_fill_fields fields y))
        as [other|] eqn:Other; [|discriminate].
      destruct (p8_h9_normalize_fields_order entries)
        as [sorted|] eqn:Sort; [|discriminate].
      destruct (p8_h9_normalize_fields_order other)
        as [sorted'|] eqn:Sort'; [|discriminate].
      injection Left as <-. injection Right as <-.
      eapply (p8_h9_normalize_filled_fields_cancel fields);
        [exact Entries|exact Other|].
      eapply Permutation_trans.
      * exact (p8_h9_normalize_fields_order_rearranges _ _ Sort).
      * apply Permutation_sym. exact (p8_h9_normalize_fields_order_rearranges _ _ Sort').
  - destruct ctx as [here tail|head rest]; intros x y left right Left Right Perm;
      cbn in Left, Right.
    + destruct (p8_h9_normalize_form (p8_h9_fill_form here x))
        as [first|] eqn:First; [|discriminate].
      destruct (p8_h9_normalize_form (p8_h9_fill_form here y))
        as [second|] eqn:Second; [|discriminate].
      destruct (p8_h9_normalize_children tail) as [suffix|]; [|discriminate].
      injection Left as <-. injection Right as <-. cbn in Perm.
      change (Permutation ([first] ++ p8_h9_normalizer_members suffix)
        ([second] ++ p8_h9_normalizer_members suffix)) in Perm.
      apply Permutation_app_inv_r in Perm.
      apply Permutation_length_1 in Perm. subst second.
      eapply (p8_h9_normalize_filled_form_cancel here); eassumption.
    + destruct (p8_h9_normalize_form head) as [first|]; [|discriminate].
      destruct (p8_h9_normalize_children (p8_h9_fill_members rest x))
        as [suffix|] eqn:Suffix; [|discriminate].
      destruct (p8_h9_normalize_children (p8_h9_fill_members rest y))
        as [other|] eqn:Other; [|discriminate].
      injection Left as <-. injection Right as <-. cbn in Perm.
      apply Permutation_cons_inv in Perm.
      eapply (p8_h9_normalize_filled_members_cancel rest); eassumption.
  - destruct ctx as [key here tail|key head rest];
      intros x y left right Left Right Perm; cbn in Left, Right;
      destruct (p8_d2_text_valid key); [|discriminate| |discriminate].
    + destruct (p8_h9_normalize_form (p8_h9_fill_form here x))
        as [first|] eqn:First; [|discriminate].
      destruct (p8_h9_normalize_form (p8_h9_fill_form here y))
        as [second|] eqn:Second; [|discriminate].
      destruct (p8_h9_normalize_values tail) as [suffix|]; [|discriminate].
      injection Left as <-. injection Right as <-. cbn in Perm.
      change (Permutation ([(key, first)] ++ p8_h9_normalizer_fields suffix)
        ([(key, second)] ++ p8_h9_normalizer_fields suffix)) in Perm.
      apply Permutation_app_inv_r in Perm.
      apply Permutation_length_1 in Perm. injection Perm as <-.
      eapply (p8_h9_normalize_filled_form_cancel here); eassumption.
    + destruct (p8_h9_normalize_form head) as [first|]; [|discriminate].
      destruct (p8_h9_normalize_values (p8_h9_fill_fields rest x))
        as [suffix|] eqn:Suffix; [|discriminate].
      destruct (p8_h9_normalize_values (p8_h9_fill_fields rest y))
        as [other|] eqn:Other; [|discriminate].
      injection Left as <-. injection Right as <-. cbn in Perm.
      apply Permutation_cons_inv in Perm.
      eapply (p8_h9_normalize_filled_fields_cancel rest); eassumption.
Qed.

(* For a successful fill, replacing the subtree keeps the result exactly
   when the replacement has the same normal form at the hole. *)
Theorem p8_h9_normalize_filled_result_iff : forall ctx x y result,
  p8_h9_normalize_form (p8_h9_fill_form ctx x) = Some result ->
  (p8_h9_normalize_form (p8_h9_fill_form ctx y) = Some result <->
   exists subtree,
     p8_h9_normalize_form x = Some subtree /\
     p8_h9_normalize_form y = Some subtree).
Proof.
  intros ctx x y result Left. split.
  - now apply p8_h9_normalize_filled_form_cancel.
  - intros [subtree [X Y]].
    rewrite <- (p8_h9_normalize_filled_form ctx x y (eq_trans X (eq_sym Y))).
    exact Left.
Qed.

Example p8_h9_normalize_filled_nested_sort_retains_subtree_identity :
  let a := P8D2Atom [195; 169] in
  let b := P8D2Atom [195; 169; 0] in
  let ctx :=
    P8H9RecordAt (P8H9FieldHere [195; 169; 0]
      (P8H9UnorderedAt (P8H9MemberAfter b (P8H9MemberHere P8H9Hole P8D2Nil)))
      (P8D2FieldCons [195; 169] b P8D2FieldNil)) in
  let result := P8D2Record (P8D2FieldCons [195; 169] b
    (P8D2FieldCons [195; 169; 0]
      (P8D2Unordered (P8D2Cons a (P8D2Cons b P8D2Nil))) P8D2FieldNil)) in
  p8_h9_normalize_form (p8_h9_fill_form ctx a) = Some result /\
  (forall replacement,
    p8_h9_normalize_form (p8_h9_fill_form ctx replacement) = Some result ->
    p8_h9_normalize_form replacement = Some a) /\
  p8_h9_normalize_form (p8_h9_fill_form ctx b) = None.
Proof.
  cbn zeta. split; [reflexivity|]. split; [|reflexivity].
  intros replacement Filled.
  destruct (p8_h9_normalize_filled_form_cancel _ replacement
    (P8D2Atom [195; 169]) _ Filled ltac:(reflexivity))
    as [subtree [Replaced Original]].
  cbn in Original. now injection Original as <-.
Qed.

End P8H9SubtreeCancellation.

Print Assumptions p8_h9_normalize_filled_form_cancel.
Print Assumptions p8_h9_normalize_filled_members_cancel.
Print Assumptions p8_h9_normalize_filled_fields_cancel.
Print Assumptions p8_h9_normalize_filled_result_iff.
Print Assumptions p8_h9_normalize_filled_nested_sort_retains_subtree_identity.

Section P8H9NumericStructuralOrder.

(* Use the D2 constructor shape with lists of Unicode code points at its
   text leaves. The source comparison inspects numbers directly. *)
Fixpoint p8_h9_compare_numeric_text (xs ys : list nat) {struct xs} : comparison :=
  match xs, ys with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: tail, y :: rest =>
      match Nat.compare x y with
      | Eq => p8_h9_compare_numeric_text tail rest
      | order => order
      end
  end.

Fixpoint p8_h9_compare_numeric_form (x y : P8D2Form) {struct x} : comparison :=
  match x, y with
  | P8D2Atom a, P8D2Atom b => p8_h9_compare_numeric_text a b
  | P8D2Ordered xs, P8D2Ordered ys => p8_h9_compare_numeric_members xs ys
  | P8D2Unordered xs, P8D2Unordered ys => p8_h9_compare_numeric_members xs ys
  | P8D2Record xs, P8D2Record ys => p8_h9_compare_numeric_fields xs ys
  | _, _ => Nat.compare (p8_d2_rank x) (p8_d2_rank y)
  end
with p8_h9_compare_numeric_members (xs ys : P8D2Forms) {struct xs} : comparison :=
  match xs, ys with
  | P8D2Nil, P8D2Nil => Eq
  | P8D2Nil, _ => Lt
  | _, P8D2Nil => Gt
  | P8D2Cons x tail, P8D2Cons y rest =>
      match p8_h9_compare_numeric_form x y with
      | Eq => p8_h9_compare_numeric_members tail rest
      | order => order
      end
  end
with p8_h9_compare_numeric_fields (xs ys : P8D2Fields) {struct xs} : comparison :=
  match xs, ys with
  | P8D2FieldNil, P8D2FieldNil => Eq
  | P8D2FieldNil, _ => Lt
  | _, P8D2FieldNil => Gt
  | P8D2FieldCons x value tail, P8D2FieldCons y value' rest =>
      match p8_h9_compare_numeric_text x y with
      | Eq =>
          match p8_h9_compare_numeric_form value value' with
          | Eq => p8_h9_compare_numeric_fields tail rest
          | order => order
          end
      | order => order
      end
  end.

Local Lemma p8_h9_numeric_text_compare_octet_values : forall xs ys,
  p8_h8_compare_scalar_values (map p8_h8_encode_scalar xs)
    (map p8_h8_encode_scalar ys) = p8_h9_compare_numeric_text xs ys.
Proof.
  induction xs as [|x tail IH]; intros [|y rest]; cbn [map
    p8_h8_compare_scalar_values p8_h9_compare_numeric_text]; try reflexivity.
  now rewrite !p8_h8_numeric_encoder_value, IH.
Qed.

Local Lemma p8_h9_numeric_text_encoded_valid : forall xs,
  forallb p8_unicode_scalar xs = true ->
  p8_d1_valid (map p8_h8_encode_scalar xs) = true.
Proof.
  induction xs as [|x tail IH]; intro Valid; [reflexivity|].
  cbn [forallb] in Valid. apply andb_true_iff in Valid as [Head Tail].
  change (p8_utf8_scalar_wellformed (p8_h8_encode_scalar x) &&
    p8_d1_valid (map p8_h8_encode_scalar tail) = true).
  now rewrite (p8_h8_numeric_encoder_wellformed x Head), (IH Tail).
Qed.

Theorem p8_h9_numeric_text_compare_utf8 : forall xs ys a b,
  p8_h9_encode_numeric_text xs = Some a ->
  p8_h9_encode_numeric_text ys = Some b ->
  p8_d2_compare_bytes a b = p8_h9_compare_numeric_text xs ys.
Proof.
  unfold p8_h9_encode_numeric_text.
  intros xs ys a b Left Right.
  destruct (forallb p8_unicode_scalar xs) eqn:VX; try discriminate.
  destruct (forallb p8_unicode_scalar ys) eqn:VY; try discriminate.
  inversion Left; inversion Right; subst.
  rewrite p8_h8_d1_stream_lex_numeric_compare.
  - apply p8_h9_numeric_text_compare_octet_values.
  - now apply p8_h9_numeric_text_encoded_valid.
  - now apply p8_h9_numeric_text_encoded_valid.
Qed.

Local Ltac p8_h9_invert_numeric_conversion left right :=
  repeat match goal with
  | H : context [option_map _ ?result] |- _ =>
      let Converted := fresh "Converted" in
      destruct result eqn:Converted; cbn [option_map] in H; try discriminate
  | H : context [match ?result with Some _ => _ | None => _ end] |- _ =>
      let Converted := fresh "Converted" in
      destruct result eqn:Converted; try discriminate
  end;
  inversion left; inversion right; subst; clear left right.

Fixpoint p8_h9_numeric_form_compare_utf8 (x : P8D2Form) {struct x} :
  forall y a b,
    p8_h9_encode_numeric_form x = Some a ->
    p8_h9_encode_numeric_form y = Some b ->
    p8_d2_compare_form a b = p8_h9_compare_numeric_form x y
with p8_h9_numeric_members_compare_utf8 (xs : P8D2Forms) {struct xs} :
  forall ys a b,
    p8_h9_convert_text_forms p8_h9_encode_numeric_text xs = Some a ->
    p8_h9_convert_text_forms p8_h9_encode_numeric_text ys = Some b ->
    p8_d2_compare_forms a b = p8_h9_compare_numeric_members xs ys
with p8_h9_numeric_fields_compare_utf8 (xs : P8D2Fields) {struct xs} :
  forall ys a b,
    p8_h9_convert_text_fields p8_h9_encode_numeric_text xs = Some a ->
    p8_h9_convert_text_fields p8_h9_encode_numeric_text ys = Some b ->
    p8_d2_compare_fields a b = p8_h9_compare_numeric_fields xs ys.
Proof.
  - intros y a b Left Right. unfold p8_h9_encode_numeric_form in Left, Right.
    destruct x, y; cbn [p8_h9_convert_text_form] in Left, Right;
      p8_h9_invert_numeric_conversion Left Right; cbn; try reflexivity.
    + now eapply p8_h9_numeric_text_compare_utf8.
    + now eapply p8_h9_numeric_members_compare_utf8.
    + now eapply p8_h9_numeric_members_compare_utf8.
    + now eapply p8_h9_numeric_fields_compare_utf8.
  - intros ys a b Left Right. destruct xs as [|x tail], ys as [|y rest];
      cbn [p8_h9_convert_text_forms] in Left, Right;
      p8_h9_invert_numeric_conversion Left Right; cbn; try reflexivity.
    erewrite p8_h9_numeric_form_compare_utf8 by eassumption.
    erewrite p8_h9_numeric_members_compare_utf8 by eassumption.
    reflexivity.
  - intros ys a b Left Right.
    destruct xs as [|key x tail], ys as [|key' y rest];
      cbn [p8_h9_convert_text_fields] in Left, Right;
      p8_h9_invert_numeric_conversion Left Right; cbn; try reflexivity.
    erewrite p8_h9_numeric_text_compare_utf8 by eassumption.
    erewrite p8_h9_numeric_form_compare_utf8 by eassumption.
    erewrite p8_h9_numeric_fields_compare_utf8 by eassumption.
    reflexivity.
Qed.

Example p8_h9_numeric_compare_nested_proper_prefix :
  let prefix := P8D2Ordered (P8D2Cons (P8D2Atom [128]) P8D2Nil) in
  let nested := fun text =>
    P8D2Record (P8D2FieldCons [233] prefix
      (P8D2FieldCons [233; 0]
        (P8D2Unordered (P8D2Cons prefix (P8D2Cons (P8D2Atom text) P8D2Nil)))
        P8D2FieldNil)) in
  p8_h9_compare_numeric_form (nested [233]) (nested [233; 0]) = Lt /\
  match p8_h9_encode_numeric_form (nested [233]),
        p8_h9_encode_numeric_form (nested [233; 0]) with
  | Some lhs, Some rhs => p8_d2_compare_form lhs rhs = Lt
  | _, _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Example p8_h9_numeric_compare_first_key_beats_value :
  let record := fun key value =>
    P8D2Record (P8D2FieldCons key (P8D2Atom value) P8D2FieldNil) in
  p8_h9_compare_numeric_form (record [128] [233]) (record [233] [128]) = Lt /\
  match p8_h9_encode_numeric_form (record [128] [233]),
        p8_h9_encode_numeric_form (record [233] [128]) with
  | Some lhs, Some rhs => p8_d2_compare_form lhs rhs = Lt
  | _, _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

End P8H9NumericStructuralOrder.

Print Assumptions p8_h9_numeric_text_compare_octet_values.
Print Assumptions p8_h9_numeric_text_encoded_valid.
Print Assumptions p8_h9_numeric_text_compare_utf8.
Print Assumptions p8_h9_numeric_form_compare_utf8.
Print Assumptions p8_h9_numeric_members_compare_utf8.
Print Assumptions p8_h9_numeric_fields_compare_utf8.
Print Assumptions p8_h9_numeric_compare_nested_proper_prefix.
Print Assumptions p8_h9_numeric_compare_first_key_beats_value.

Section P8H9NumericStrictOrder.

(* D2's pairwise predicates use structural comparison with lexicographic
   natural-number order at text leaves. They express strict order both on
   scalar lists and on UTF-8 byte lists. *)
Local Lemma p8_h9_numeric_text_compare_as_nat_lists : forall xs ys,
  p8_h9_compare_numeric_text xs ys = p8_d2_compare_bytes xs ys.
Proof. reflexivity. Qed.

Local Fixpoint p8_h9_numeric_form_compare_as_nat_lists (x : P8D2Form) {struct x} :
  forall y, p8_h9_compare_numeric_form x y = p8_d2_compare_form x y
with p8_h9_numeric_members_compare_as_nat_lists (xs : P8D2Forms) {struct xs} :
  forall ys, p8_h9_compare_numeric_members xs ys = p8_d2_compare_forms xs ys
with p8_h9_numeric_fields_compare_as_nat_lists (xs : P8D2Fields) {struct xs} :
  forall ys, p8_h9_compare_numeric_fields xs ys = p8_d2_compare_fields xs ys.
Proof.
  - intros y. destruct x, y; cbn; try reflexivity.
    + apply p8_h9_numeric_members_compare_as_nat_lists.
    + apply p8_h9_numeric_members_compare_as_nat_lists.
    + apply p8_h9_numeric_fields_compare_as_nat_lists.
  - intros ys. destruct xs as [|x tail], ys as [|y rest]; cbn; try reflexivity.
    now rewrite (p8_h9_numeric_form_compare_as_nat_lists x y),
      (p8_h9_numeric_members_compare_as_nat_lists tail rest).
  - intros ys. destruct xs as [|k x tail], ys as [|k' y rest]; cbn; try reflexivity.
    now rewrite (p8_h9_numeric_text_compare_as_nat_lists k k'),
      (p8_h9_numeric_form_compare_as_nat_lists x y),
      (p8_h9_numeric_fields_compare_as_nat_lists tail rest).
Qed.

Local Lemma p8_h9_numeric_all_later_members_utf8 : forall xs ys x y,
  p8_h9_convert_text_forms p8_h9_encode_numeric_text xs = Some ys ->
  p8_h9_encode_numeric_form x = Some y ->
  p8_d2_all_later_less y ys = p8_d2_all_later_less x xs.
Proof.
  induction xs as [|head tail IH]; intros ys x y Encoded Ex;
    cbn [p8_h9_convert_text_forms] in Encoded.
  - inversion Encoded. reflexivity.
  - destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text head)
      as [head'|] eqn:Head; try discriminate.
    destruct (p8_h9_convert_text_forms p8_h9_encode_numeric_text tail)
      as [tail'|] eqn:Tail; inversion Encoded; subst ys.
    cbn [p8_d2_all_later_less]. unfold p8_d2_less.
    rewrite (p8_h9_numeric_form_compare_utf8 x head y head' Ex Head).
    rewrite p8_h9_numeric_form_compare_as_nat_lists.
    now rewrite (IH tail' x y eq_refl Ex).
Qed.

Theorem p8_h9_numeric_strict_members_utf8 : forall xs ys,
  p8_h9_convert_text_forms p8_h9_encode_numeric_text xs = Some ys ->
  p8_d2_strict_members ys = p8_d2_strict_members xs.
Proof.
  induction xs as [|head tail IH]; intros ys Encoded;
    cbn [p8_h9_convert_text_forms] in Encoded.
  - inversion Encoded. reflexivity.
  - destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text head)
      as [head'|] eqn:Head; try discriminate.
    destruct (p8_h9_convert_text_forms p8_h9_encode_numeric_text tail)
      as [tail'|] eqn:Tail; inversion Encoded; subst ys.
    cbn [p8_d2_strict_members].
    now rewrite (p8_h9_numeric_all_later_members_utf8 tail tail' head head' Tail Head),
      (IH tail' eq_refl).
Qed.

Local Lemma p8_h9_numeric_all_later_keys_utf8 : forall xs ys key key',
  p8_h9_convert_text_fields p8_h9_encode_numeric_text xs = Some ys ->
  p8_h9_encode_numeric_text key = Some key' ->
  p8_d2_all_later_keys key' ys = p8_d2_all_later_keys key xs.
Proof.
  induction xs as [|k value tail IH]; intros ys key key' Encoded Ek;
    cbn [p8_h9_convert_text_fields] in Encoded.
  - inversion Encoded. reflexivity.
  - destruct (p8_h9_encode_numeric_text k) as [k'|] eqn:Key; try discriminate.
    destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text value)
      as [value'|] eqn:Value; try discriminate.
    destruct (p8_h9_convert_text_fields p8_h9_encode_numeric_text tail)
      as [tail'|] eqn:Tail; inversion Encoded; subst ys.
    cbn [p8_d2_all_later_keys]. unfold p8_d2_key_less.
    rewrite (p8_h9_numeric_text_compare_utf8 key k key' k' Ek Key).
    rewrite p8_h9_numeric_text_compare_as_nat_lists.
    now rewrite (IH tail' key key' eq_refl Ek).
Qed.

Theorem p8_h9_numeric_strict_keys_utf8 : forall xs ys,
  p8_h9_convert_text_fields p8_h9_encode_numeric_text xs = Some ys ->
  p8_d2_strict_keys ys = p8_d2_strict_keys xs.
Proof.
  induction xs as [|k value tail IH]; intros ys Encoded;
    cbn [p8_h9_convert_text_fields] in Encoded.
  - inversion Encoded. reflexivity.
  - destruct (p8_h9_encode_numeric_text k) as [k'|] eqn:Key; try discriminate.
    destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text value)
      as [value'|] eqn:Value; try discriminate.
    destruct (p8_h9_convert_text_fields p8_h9_encode_numeric_text tail)
      as [tail'|] eqn:Tail; inversion Encoded; subst ys.
    cbn [p8_d2_strict_keys].
    now rewrite (p8_h9_numeric_all_later_keys_utf8 tail tail' k k' Tail Key),
      (IH tail' eq_refl).
Qed.

End P8H9NumericStrictOrder.

Print Assumptions p8_h9_numeric_text_compare_as_nat_lists.
Print Assumptions p8_h9_numeric_form_compare_as_nat_lists.
Print Assumptions p8_h9_numeric_members_compare_as_nat_lists.
Print Assumptions p8_h9_numeric_fields_compare_as_nat_lists.
Print Assumptions p8_h9_numeric_all_later_members_utf8.
Print Assumptions p8_h9_numeric_strict_members_utf8.
Print Assumptions p8_h9_numeric_all_later_keys_utf8.
Print Assumptions p8_h9_numeric_strict_keys_utf8.

Section P8H9NumericNormalization.

Local Definition p8_h9_conversion_value (result : option (list nat)) : list nat :=
  match result with Some text => text | None => [] end.

(* Checked conversion agrees with the corresponding total leaf map on
   successful inputs. The default is unreachable in that case. *)
Local Fixpoint p8_h9_successful_conversion_maps_form
  (convert : list nat -> option (list nat)) (x : P8D2Form) {struct x} :
  forall y, p8_h9_convert_text_form convert x = Some y ->
    p8_h9_map_text (fun text => p8_h9_conversion_value (convert text)) x = y
with p8_h9_successful_conversion_maps_members
  (convert : list nat -> option (list nat)) (xs : P8D2Forms) {struct xs} :
  forall ys, p8_h9_convert_text_forms convert xs = Some ys ->
    p8_h9_map_member_text (fun text => p8_h9_conversion_value (convert text)) xs = ys
with p8_h9_successful_conversion_maps_fields
  (convert : list nat -> option (list nat)) (xs : P8D2Fields) {struct xs} :
  forall ys, p8_h9_convert_text_fields convert xs = Some ys ->
    p8_h9_map_field_text (fun text => p8_h9_conversion_value (convert text)) xs = ys.
Proof.
  - intros y Encoded. destruct x as [text|xs|xs|xs];
      cbn [p8_h9_convert_text_form] in Encoded; cbn [p8_h9_map_text].
    + destruct (convert text) eqn:Text; inversion Encoded; subst.
      reflexivity.
    + destruct (p8_h9_convert_text_forms convert xs) eqn:Members;
        inversion Encoded; subst.
      now rewrite (p8_h9_successful_conversion_maps_members _ _ _ Members).
    + destruct (p8_h9_convert_text_forms convert xs) eqn:Members;
        inversion Encoded; subst.
      now rewrite (p8_h9_successful_conversion_maps_members _ _ _ Members).
    + destruct (p8_h9_convert_text_fields convert xs) eqn:Fields;
        inversion Encoded; subst.
      now rewrite (p8_h9_successful_conversion_maps_fields _ _ _ Fields).
  - intros ys Encoded. destruct xs as [|x tail];
      cbn [p8_h9_convert_text_forms] in Encoded; cbn [p8_h9_map_member_text].
    + now inversion Encoded.
    + destruct (p8_h9_convert_text_form convert x) eqn:Head; try discriminate.
      destruct (p8_h9_convert_text_forms convert tail) eqn:Tail;
        inversion Encoded; subst.
      now rewrite (p8_h9_successful_conversion_maps_form _ _ _ Head),
        (p8_h9_successful_conversion_maps_members _ _ _ Tail).
  - intros ys Encoded. destruct xs as [|k value tail];
      cbn [p8_h9_convert_text_fields] in Encoded; cbn [p8_h9_map_field_text].
    + now inversion Encoded.
    + destruct (convert k) eqn:Key; try discriminate.
      destruct (p8_h9_convert_text_form convert value) eqn:Value; try discriminate.
      destruct (p8_h9_convert_text_fields convert tail) eqn:Tail;
        inversion Encoded; subst.
      now rewrite (p8_h9_successful_conversion_maps_form _ _ _ Value),
        (p8_h9_successful_conversion_maps_fields _ _ _ Tail).
Qed.

Theorem p8_h9_numeric_rearrangement_utf8 : forall x y a b,
  p8_h9_encode_numeric_form x = Some a ->
  p8_h9_encode_numeric_form y = Some b ->
  (p8_h9_rearranged x y <-> p8_h9_rearranged a b).
Proof.
  intros x y a b Left Right. split; intro Related.
  - pose proof (p8_h9_rearranged_text_map
      (fun text => p8_h9_conversion_value (p8_h9_encode_numeric_text text)) x y Related) as Mapped.
    now rewrite (p8_h9_successful_conversion_maps_form _ _ _ Left),
      (p8_h9_successful_conversion_maps_form _ _ _ Right) in Mapped.
  - apply p8_h9_d2_numeric_text_roundtrip in Left, Right.
    pose proof (p8_h9_rearranged_text_map
      (fun text => p8_h9_conversion_value (p8_h9_decode_numeric_text text)) a b Related) as Mapped.
    now rewrite (p8_h9_successful_conversion_maps_form _ _ _ Left),
      (p8_h9_successful_conversion_maps_form _ _ _ Right) in Mapped.
Qed.

(* Scalar legality is enforced separately by the codec. These predicates
   express only the recursive pairwise order required of a result. *)
Fixpoint p8_h9_numeric_ordered_form (x : P8D2Form) : bool :=
  match x with
  | P8D2Atom _ => true
  | P8D2Ordered xs => p8_h9_numeric_ordered_members xs
  | P8D2Unordered xs => p8_d2_strict_members xs && p8_h9_numeric_ordered_members xs
  | P8D2Record xs => p8_d2_strict_keys xs && p8_h9_numeric_ordered_fields xs
  end
with p8_h9_numeric_ordered_members (xs : P8D2Forms) : bool :=
  match xs with
  | P8D2Nil => true
  | P8D2Cons x tail => p8_h9_numeric_ordered_form x &&
      p8_h9_numeric_ordered_members tail
  end
with p8_h9_numeric_ordered_fields (xs : P8D2Fields) : bool :=
  match xs with
  | P8D2FieldNil => true
  | P8D2FieldCons _ value tail => p8_h9_numeric_ordered_form value &&
      p8_h9_numeric_ordered_fields tail
  end.

Local Lemma p8_h9_numeric_utf8_text_valid : forall text bytes,
  p8_h9_encode_numeric_text text = Some bytes -> p8_d2_text_valid bytes = true.
Proof.
  intros text bytes Encoded.
  unfold p8_h9_encode_numeric_text in Encoded.
  destruct (forallb p8_unicode_scalar text) eqn:Valid; inversion Encoded; subst.
  unfold p8_d2_text_valid.
  now rewrite p8_d1_stream_roundtrip by now apply p8_h9_numeric_text_encoded_valid.
Qed.

Fixpoint p8_h9_numeric_ordered_form_utf8 (x : P8D2Form) {struct x} :
  forall a, p8_h9_encode_numeric_form x = Some a ->
    p8_d2_valid_form a = p8_h9_numeric_ordered_form x
with p8_h9_numeric_ordered_members_utf8 (xs : P8D2Forms) {struct xs} :
  forall ys, p8_h9_convert_text_forms p8_h9_encode_numeric_text xs = Some ys ->
    p8_d2_valid_forms ys = p8_h9_numeric_ordered_members xs
with p8_h9_numeric_ordered_fields_utf8 (xs : P8D2Fields) {struct xs} :
  forall ys, p8_h9_convert_text_fields p8_h9_encode_numeric_text xs = Some ys ->
    p8_d2_valid_fields ys = p8_h9_numeric_ordered_fields xs.
Proof.
  - intros a Encoded. unfold p8_h9_encode_numeric_form in Encoded.
    destruct x as [text|xs|xs|xs]; cbn [p8_h9_convert_text_form] in Encoded.
    + destruct (p8_h9_encode_numeric_text text) eqn:Text; inversion Encoded; subst.
      exact (p8_h9_numeric_utf8_text_valid _ _ Text).
    + destruct (p8_h9_convert_text_forms p8_h9_encode_numeric_text xs)
        eqn:Members; inversion Encoded; subst.
      exact (p8_h9_numeric_ordered_members_utf8 _ _ Members).
    + destruct (p8_h9_convert_text_forms p8_h9_encode_numeric_text xs)
        eqn:Members; inversion Encoded; subst. cbn.
      now rewrite (p8_h9_numeric_strict_members_utf8 _ _ Members),
        (p8_h9_numeric_ordered_members_utf8 _ _ Members).
    + destruct (p8_h9_convert_text_fields p8_h9_encode_numeric_text xs)
        eqn:Fields; inversion Encoded; subst. cbn.
      now rewrite (p8_h9_numeric_strict_keys_utf8 _ _ Fields),
        (p8_h9_numeric_ordered_fields_utf8 _ _ Fields).
  - intros ys Encoded. destruct xs as [|x tail];
      cbn [p8_h9_convert_text_forms] in Encoded.
    + now inversion Encoded.
    + destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text x)
        eqn:Head; try discriminate.
      destruct (p8_h9_convert_text_forms p8_h9_encode_numeric_text tail)
        eqn:Tail; inversion Encoded; subst. cbn.
      now rewrite (p8_h9_numeric_ordered_form_utf8 _ _ Head),
        (p8_h9_numeric_ordered_members_utf8 _ _ Tail).
  - intros ys Encoded. destruct xs as [|k value tail];
      cbn [p8_h9_convert_text_fields] in Encoded.
    + now inversion Encoded.
    + destruct (p8_h9_encode_numeric_text k) eqn:Key; try discriminate.
      destruct (p8_h9_convert_text_form p8_h9_encode_numeric_text value)
        eqn:Value; try discriminate.
      destruct (p8_h9_convert_text_fields p8_h9_encode_numeric_text tail)
        eqn:Tail; inversion Encoded; subst. cbn.
      now rewrite (p8_h9_numeric_utf8_text_valid _ _ Key),
        (p8_h9_numeric_ordered_form_utf8 _ _ Value),
        (p8_h9_numeric_ordered_fields_utf8 _ _ Tail).
Qed.

(* Normalization is specified on numeric forms by allowed rearrangement
   and recursive order. This relation does not call the byte normalizer. *)
Theorem p8_h9_numeric_normalization_utf8 : forall x y a b,
  p8_h9_encode_numeric_form x = Some a ->
  p8_h9_encode_numeric_form y = Some b ->
  (p8_h9_normalize_form a = Some b <->
    p8_h9_numeric_ordered_form y = true /\ p8_h9_rearranged x y).
Proof.
  intros x y a b Left Right.
  rewrite p8_h9_normalize_valid_representative,
    (p8_h9_numeric_ordered_form_utf8 y b Right),
    (p8_h9_numeric_rearrangement_utf8 x y a b Left Right).
  reflexivity.
Qed.

Theorem p8_h9_numeric_normalization_domain_utf8 : forall x a,
  p8_h9_encode_numeric_form x = Some a ->
  ((exists b, p8_h9_normalize_form a = Some b) <->
    exists y b, p8_h9_encode_numeric_form y = Some b /\
      p8_h9_numeric_ordered_form y = true /\ p8_h9_rearranged x y).
Proof.
  intros x a Encoded. split.
  - intros [b Normal]. pose proof Normal as Valid.
    apply p8_h9_normalize_form_sound in Valid.
    destruct (p8_h9_d2_valid_form_has_unique_numeric_preimage _ Valid)
      as [y [Ey _]].
    exists y, b. split; [exact Ey|].
    now apply (p8_h9_numeric_normalization_utf8 x y a b Encoded Ey).
  - intros [y [b [Ey Normal]]]. exists b.
    now apply (p8_h9_numeric_normalization_utf8 x y a b Encoded Ey).
Qed.

End P8H9NumericNormalization.

Print Assumptions p8_h9_successful_conversion_maps_form.
Print Assumptions p8_h9_successful_conversion_maps_members.
Print Assumptions p8_h9_successful_conversion_maps_fields.
Print Assumptions p8_h9_numeric_rearrangement_utf8.
Print Assumptions p8_h9_numeric_utf8_text_valid.
Print Assumptions p8_h9_numeric_ordered_form_utf8.
Print Assumptions p8_h9_numeric_ordered_members_utf8.
Print Assumptions p8_h9_numeric_ordered_fields_utf8.
Print Assumptions p8_h9_numeric_normalization_utf8.
Print Assumptions p8_h9_numeric_normalization_domain_utf8.

Section P8H9NumericCanonicalComparison.

(* A scalar representative is encodable, recursively ordered, and an
   allowed rearrangement of the input. This specification uses no byte
   comparison or normalization. *)
Definition p8_h9_numeric_normal_form (source result : P8D2Form) : Prop :=
  (exists encoded, p8_h9_encode_numeric_form result = Some encoded) /\
  p8_h9_numeric_ordered_form result = true /\
  p8_h9_rearranged source result.

Local Lemma p8_h9_numeric_preimage_of_normalized : forall source bytes result,
  p8_h9_encode_numeric_form source = Some bytes ->
  p8_h9_normalize_form bytes = Some result ->
  exists canonical,
    p8_h9_encode_numeric_form canonical = Some result /\
    p8_h9_numeric_normal_form source canonical.
Proof.
  intros source bytes result Encoded Normal.
  pose proof (p8_h9_normalize_form_sound _ _ Normal) as Valid.
  destruct (p8_h9_d2_valid_form_has_unique_numeric_preimage _ Valid)
    as [canonical [Canonical _]].
  exists canonical. split; [exact Canonical|].
  split; [now exists result|].
  now apply (p8_h9_numeric_normalization_utf8 source canonical bytes result
    Encoded Canonical).
Qed.

Theorem p8_h9_numeric_normal_form_unique : forall source bytes result,
  p8_h9_encode_numeric_form source = Some bytes ->
  p8_h9_normalize_form bytes = Some result ->
  exists! canonical, p8_h9_numeric_normal_form source canonical.
Proof.
  intros source bytes result Encoded Normal.
  destruct (p8_h9_numeric_preimage_of_normalized _ _ _ Encoded Normal)
    as [canonical [Canonical NormalForm]].
  exists canonical. split; [exact NormalForm|].
  intros other [[other_bytes Other] OrderedAndRearranged].
  apply (p8_h9_numeric_normalization_utf8 source other bytes other_bytes
    Encoded Other) in OrderedAndRearranged.
  rewrite Normal in OrderedAndRearranged. inversion OrderedAndRearranged; subst.
  apply p8_h9_d2_numeric_text_roundtrip in Canonical, Other.
  now rewrite Canonical in Other; inversion Other.
Qed.

Theorem p8_h9_numeric_canonical_compare_utf8 : forall left right a b order,
  p8_h9_encode_numeric_form left = Some a ->
  p8_h9_encode_numeric_form right = Some b ->
  (p8_h9_compare_normalized a b = Some order <->
    exists x y, p8_h9_numeric_normal_form left x /\
      p8_h9_numeric_normal_form right y /\
      p8_h9_compare_numeric_form x y = order).
Proof.
  intros left right a b order Left Right. unfold p8_h9_compare_normalized.
  split.
  - destruct (p8_h9_normalize_form a) as [a'|] eqn:NA; try discriminate.
    destruct (p8_h9_normalize_form b) as [b'|] eqn:NB; try discriminate.
    intro Compared. injection Compared as Order.
    destruct (p8_h9_numeric_preimage_of_normalized _ _ _ Left NA)
      as [x [X NormalX]].
    destruct (p8_h9_numeric_preimage_of_normalized _ _ _ Right NB)
      as [y [Y NormalY]].
    exists x, y. split; [exact NormalX|]. split; [exact NormalY|].
    now rewrite <- (p8_h9_numeric_form_compare_utf8 x y a' b' X Y).
  - intros [x [y [[[a' X] NormalX] [[[b' Y] NormalY] Order]]]].
    apply (p8_h9_numeric_normalization_utf8 left x a a' Left X) in NormalX.
    apply (p8_h9_numeric_normalization_utf8 right y b b' Right Y) in NormalY.
    now rewrite NormalX, NormalY, (p8_h9_numeric_form_compare_utf8 x y a' b' X Y),
      Order.
Qed.

Corollary p8_h9_numeric_canonical_compare_refusal : forall left right a b,
  p8_h9_encode_numeric_form left = Some a ->
  p8_h9_encode_numeric_form right = Some b ->
  (p8_h9_compare_normalized a b = None <->
    ~ (exists x y, p8_h9_numeric_normal_form left x /\
        p8_h9_numeric_normal_form right y)).
Proof.
  intros left right a b Left Right.
  destruct (p8_h9_compare_normalized a b) as [order|] eqn:Compared.
  - split; [discriminate|]. intro NoPair. exfalso. apply NoPair.
    apply (p8_h9_numeric_canonical_compare_utf8 left right a b order Left Right)
      in Compared as [x [y [NormalX [NormalY _]]]].
    now exists x, y.
  - split; [|reflexivity]. intros _ [x [y [NormalX NormalY]]].
    assert (Success : p8_h9_compare_normalized a b =
        Some (p8_h9_compare_numeric_form x y)).
    { apply (p8_h9_numeric_canonical_compare_utf8 left right a b _ Left Right).
      now exists x, y. }
    congruence.
Qed.

Example p8_h9_numeric_canonical_compare_nested_permutation :
  let prefix := P8D2Ordered (P8D2Cons (P8D2Atom [128]) P8D2Nil) in
  let members := fun x y => P8D2Unordered (P8D2Cons x (P8D2Cons y P8D2Nil)) in
  let record := fun value => P8D2Record (P8D2FieldCons [233] prefix
    (P8D2FieldCons [233; 0] value P8D2FieldNil)) in
  let short := P8D2Atom [128] in
  let long := P8D2Atom [128; 0] in
  let left := record (members long short) in
  let right := record (members short long) in
  p8_h9_compare_numeric_form left right = Gt /\
  match p8_h9_encode_numeric_form left, p8_h9_encode_numeric_form right with
  | Some a, Some b => p8_h9_compare_normalized a b = Some Eq
  | _, _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

End P8H9NumericCanonicalComparison.

Print Assumptions p8_h9_numeric_preimage_of_normalized.
Print Assumptions p8_h9_numeric_normal_form_unique.
Print Assumptions p8_h9_numeric_canonical_compare_utf8.
Print Assumptions p8_h9_numeric_canonical_compare_refusal.
Print Assumptions p8_h9_numeric_canonical_compare_nested_permutation.
