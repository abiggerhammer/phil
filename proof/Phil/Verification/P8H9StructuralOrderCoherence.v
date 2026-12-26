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
