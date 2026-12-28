From Stdlib Require Import Lists.List Strings.String ZArith Bool.Bool Lia.
From Phil.Surface Require Import ClosedU32TraversalAgreement ClosedU32SiteTransport.
Import ListNotations.
Open Scope Z_scope.

Local Abbreviation child := traversalChild.
Local Abbreviation atSite site := (u32TransportResult (u32PlaceAt site)).
Local Abbreviation sum := (TraverseBinary TraverseAdd).

Local Definition binaryResult p op left right value :=
  {| traversalNumber := value; traversalAlias := None;
     traversalEvents := traversalEvents left ++ traversalEvents right ++
       [TraverseCalc p (child p LeftOperand) (child p RightOperand) op
         (traversalNumber left) (traversalNumber right) value] |}.

Local Lemma checked_binary env p op a b left right :
  traversalExpression env (child p LeftOperand) a = TraverseSuccess left ->
  traversalExpression env (child p RightOperand) b = TraverseSuccess right ->
  let x := traversalNumber left in let y := traversalNumber right in
  let value := traversalMath op x y in
  traversalExpression env p (TraverseBinary op a b) =
    if traversalInRange value then TraverseSuccess (binaryResult p op left right value)
    else TraverseFailure (TraverseOperationRange p op x y value).
Proof.
  intros Ha Hb. cbn [traversalExpression].
  rewrite Ha. cbn [traversalThen]. rewrite Hb.
  cbn [traversalThen].
  now destruct (traversalInRange (traversalMath op (traversalNumber left) (traversalNumber right))).
Qed.

Local Lemma operand_at env e result :
  traversalExpression env (traversalStatement 0) e = TraverseSuccess result ->
  forall p, traversalExpression env p e = TraverseSuccess (atSite p result).
Proof.
  intros H p. now rewrite (u32_expression_place_at env e p 0), H.
Qed.

(* The common addend appears twice in the source. Its events retain their
   binding identities and are placed at each actual operand occurrence.
   Either addition can refuse before the subtraction is checked. *)
Theorem u32_common_offset_difference_exact env p ea eb ek ra rb rk :
  traversalExpression env (traversalStatement 0) ea = TraverseSuccess ra ->
  traversalExpression env (traversalStatement 0) eb = TraverseSuccess rb ->
  traversalExpression env (traversalStatement 0) ek = TraverseSuccess rk ->
  let a := traversalNumber ra in let b := traversalNumber rb in
  let k := traversalNumber rk in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let left := binaryResult lp TraverseAdd
    (atSite (child lp LeftOperand) ra) (atSite (child lp RightOperand) rk) (a + k) in
  let right := binaryResult rp TraverseAdd
    (atSite (child rp LeftOperand) rb) (atSite (child rp RightOperand) rk) (b + k) in
  traversalExpression env p (TraverseBinary TraverseSubtract (sum ea ek) (sum eb ek)) =
    if traversalInRange (a + k) then
      if traversalInRange (b + k) then
        if traversalInRange (a - b) then
          TraverseSuccess (binaryResult p TraverseSubtract left right (a - b))
        else TraverseFailure (TraverseOperationRange p TraverseSubtract
          (a + k) (b + k) (a - b))
      else TraverseFailure (TraverseOperationRange rp TraverseAdd b k (b + k))
    else TraverseFailure (TraverseOperationRange lp TraverseAdd a k (a + k)).
Proof.
  cbn zeta. intros Ha Hb Hk.
  pose proof (operand_at _ _ _ Ha) as HA.
  pose proof (operand_at _ _ _ Hb) as HB.
  pose proof (operand_at _ _ _ Hk) as HK.
  set (lp := child p LeftOperand).
  set (rp := child p RightOperand).
  pose proof (checked_binary env lp TraverseAdd ea ek _ _
    (HA (child lp LeftOperand)) (HK (child lp RightOperand))) as Hleft.
  pose proof (checked_binary env rp TraverseAdd eb ek _ _
    (HB (child rp LeftOperand)) (HK (child rp RightOperand))) as Hright.
  cbn [u32TransportResult traversalNumber traversalMath] in Hleft, Hright.
  destruct (traversalInRange (traversalNumber ra + traversalNumber rk)).
  - destruct (traversalInRange (traversalNumber rb + traversalNumber rk)).
    + rewrite (checked_binary env p TraverseSubtract _ _ _ _ Hleft Hright).
      cbn [binaryResult traversalNumber traversalMath].
      now replace (traversalNumber ra + traversalNumber rk -
                   (traversalNumber rb + traversalNumber rk))
        with (traversalNumber ra - traversalNumber rb) by lia.
    + eapply traversal_right_refusal; eassumption.
  - now apply traversal_left_refusal.
Qed.

(* If the unshifted difference fits, a checked right addition cannot be
   the first refusal. A left addition that fits also bounds the right. *)
Corollary u32_common_offset_fitting_difference_boundary env p ea eb ek ra rb rk :
  TraversalWellTyped env ->
  traversalExpression env (traversalStatement 0) ea = TraverseSuccess ra ->
  traversalExpression env (traversalStatement 0) eb = TraverseSuccess rb ->
  traversalExpression env (traversalStatement 0) ek = TraverseSuccess rk ->
  let a := traversalNumber ra in let b := traversalNumber rb in
  let k := traversalNumber rk in
  traversalInRange (a - b) = true ->
  (exists result, traversalExpression env p (TraverseBinary TraverseSubtract ea eb) =
    TraverseSuccess result /\ traversalNumber result = a - b) /\
  (if traversalInRange (a + k) then
     exists result, traversalExpression env p
       (TraverseBinary TraverseSubtract (sum ea ek) (sum eb ek)) =
       TraverseSuccess result /\ traversalNumber result = a - b
   else traversalExpression env p (TraverseBinary TraverseSubtract (sum ea ek) (sum eb ek)) =
     TraverseFailure (TraverseOperationRange (child p LeftOperand) TraverseAdd a k (a + k))).
Proof.
  cbn zeta. intros Henv Ha Hb Hk Hdiff.
  split.
  - rewrite (checked_binary env p TraverseSubtract ea eb _ _
      (operand_at _ _ _ Ha _) (operand_at _ _ _ Hb _)).
    cbn [u32TransportResult traversalNumber traversalMath].
    rewrite Hdiff. eexists. split; reflexivity.
  - rewrite (u32_common_offset_difference_exact _ _ _ _ _ _ _ _ Ha Hb Hk).
    destruct (traversalInRange (traversalNumber ra + traversalNumber rk)) eqn:Hleft;
      [|reflexivity].
    destruct (traversal_expression_typed _ _ _ _ Henv Hb) as [Hb_range _].
    destruct (traversal_expression_typed _ _ _ _ Henv Hk) as [Hk_range _].
    assert (Hright : traversalInRange (traversalNumber rb + traversalNumber rk) = true).
    { unfold traversalInRange in *.
      rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Hleft, Hdiff, Hb_range, Hk_range |- *.
      lia. }
    rewrite Hright, Hdiff. eexists. split; reflexivity.
Qed.

Open Scope string_scope.

Example u32_common_offset_left_overflow_despite_fitting_difference :
  let p := traversalStatement 0 in
  let a := TraverseNumber 4294967295 in let b := TraverseNumber 4294967294 in
  let k := TraverseNumber 2 in
  traversalLower traversalEmpty 0 [] []
    (TraverseBinary TraverseSubtract (sum a k) (sum b k)) =
    TraverseFailure (TraverseOperationRange (child p LeftOperand) TraverseAdd
      4294967295 2 4294967297) /\
  traversalLower traversalEmpty 0 [] [] (TraverseBinary TraverseSubtract a b) =
    TraverseSuccess
      [TraverseCalc p (child p LeftOperand) (child p RightOperand) TraverseSubtract
         4294967295 4294967294 1;
       TraverseReturn SyntheticRoot 1].
Proof. split; reflexivity. Qed.

Example u32_common_offset_right_overflow_before_negative_difference :
  let p := traversalStatement 0 in
  traversalReconstruct [] 0 []
    (TraverseBinary TraverseSubtract
      (sum (TraverseNumber 4294967294) (TraverseNumber 1))
      (sum (TraverseNumber 4294967295) (TraverseNumber 1))) =
    TraverseFailure (TraverseOperationRange (child p RightOperand) TraverseAdd
      4294967295 1 4294967296).
Proof. reflexivity. Qed.

Example u32_common_offset_two_reads_one_binding :
  let p := traversalStatement 1 in
  let lp := child p LeftOperand in let rp := child p RightOperand in
  let offset := {| traversalBinder := (0, 7)%nat;
                   traversalRhs := traversalStatement 0;
                   traversalRoot := NamedRoot "offset"; traversalValue := 1 |} in
  let k := TraverseGroup (TraverseName "offset") in
  traversalReconstruct [("offset", offset)] 1 []
    (TraverseBinary TraverseSubtract
      (sum (TraverseNumber 4294967294) k) (sum (TraverseNumber 2) k)) =
    TraverseSuccess
      [TraverseRead (child (child lp RightOperand) ThroughGroup) "offset" offset;
       TraverseCalc lp (child lp LeftOperand) (child lp RightOperand) TraverseAdd
         4294967294 1 4294967295;
       TraverseRead (child (child rp RightOperand) ThroughGroup) "offset" offset;
       TraverseCalc rp (child rp LeftOperand) (child rp RightOperand) TraverseAdd 2 1 3;
       TraverseCalc p lp rp TraverseSubtract 4294967295 3 4294967292;
       TraverseReturn SyntheticRoot 4294967292].
Proof. reflexivity. Qed.

Print Assumptions u32_common_offset_difference_exact.
Print Assumptions u32_common_offset_fitting_difference_boundary.
