From Stdlib Require Import List Bool Arith.
Import ListNotations.

(* A finite conditional record-projection model. Natural numbers stand for
   already resolved nominal, binder and type identities. *)
Inductive mode := Shared | Owned.
Scheme Equality for mode.

Record field := Field {
  label : nat;
  field_mode : mode;
  field_type : nat;
  destination : option nat
}.

Definition selected (f : field) : option (nat * nat * mode * nat) :=
  match destination f with
  | None => None
  | Some target => Some (label f, target, field_mode f, field_type f)
  end.

Fixpoint bindings (schema : list field) : list (nat * nat * mode * nat) :=
  match schema with
  | [] => []
  | f :: rest =>
      match selected f with
      | Some v => v :: bindings rest
      | None => bindings rest
      end
  end.

Record metadata := Meta {
  binder : nat;
  binding_mode : mode;
  binding_type : nat;
  byte_subject : option nat
}.

Definition restore (item : nat * nat * mode * nat) : metadata :=
  let '(_, target, m, ty) := item in
  Meta target m ty (match m with Owned => Some target | Shared => None end).

Record subject := Subject {
  declaration : nat;
  revision : nat;
  original_owner : nat;
  fields : list field;
  returned : nat;
  return_type : nat
}.

Record frame := Frame {
  gamma : list metadata;
  affine : list metadata;
  delta : list metadata;
  loans : list nat;
  events : list nat;
  ordinal : nat;
  endpoint : option nat
}.

Record initial := Initial {
  actual_declaration : nat;
  actual_revision : nat;
  actual_owner : nat;
  original_frame : frame
}.

Record postlet := Postlet {
  installed : list metadata;
  carried : frame
}.

Fixpoint owns (target ty : nat) (entries : list metadata) : bool :=
  match entries with
  | [] => false
  | Meta id m t shape :: rest =>
      (Nat.eqb target id && mode_beq m Owned && Nat.eqb ty t &&
        match shape with Some id' => Nat.eqb id' target | None => false end)
      || owns target ty rest
  end.

Definition plan := list (nat * nat * mode * nat).
Definition entry_eqb (x y : nat * nat * mode * nat) : bool :=
  let '(l, a, m, t) := x in
  let '(l', a', m', t') := y in
  Nat.eqb l l' && Nat.eqb a a' && mode_beq m m' && Nat.eqb t t'.

Fixpoint plan_eqb (x y : plan) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => entry_eqb a b && plan_eqb x' y'
  | _, _ => false
  end.

Lemma entry_eqb_sound : forall x y, entry_eqb x y = true -> x = y.
Proof.
  intros [[[l a] m] t] [[[l' a'] m'] t'] H.
  unfold entry_eqb in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[L A] M] T].
  apply Nat.eqb_eq in L; apply Nat.eqb_eq in A; apply Nat.eqb_eq in T.
  subst l' a' t'; destruct m, m'; simpl in M; congruence.
Qed.

Lemma rec02b_exact_ordered_plan : forall x y,
  plan_eqb x y = true -> x = y.
Proof.
  induction x as [|a xs IH]; intros [|b ys] H; simpl in H; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H as [E R].
    apply entry_eqb_sound in E; apply IH in R; now subst.
Qed.

Definition matches (s : subject) (pre : initial) : bool :=
  Nat.eqb (declaration s) (actual_declaration pre) &&
  Nat.eqb (revision s) (actual_revision pre) &&
  Nat.eqb (original_owner s) (actual_owner pre).

(* [native] carries only the observed native successor plan, conditional on
   the actual trusted source association and typed native operation. Metadata
   is constructed field by field from the checked plan in this model. *)
Definition step (s : subject) (pre : initial) (supplied : plan)
    (native : option plan) : option postlet :=
  let exact := bindings (fields s) in
  match native with
  | Some actual =>
      if matches s pre && plan_eqb supplied exact && plan_eqb actual exact
      then Some (Postlet (map restore exact) (original_frame pre))
      else None
  | None => None
  end.

Inductive receipt :=
| LetRefusal (before : initial)
| TerminalRefusal (before : initial) (after : postlet)
| Returned (before : initial) (after : postlet) (ty : nat).

Definition run (s : subject) (pre : initial) (supplied : plan)
    (native : option plan) (terminal : bool) : receipt :=
  match step s pre supplied native with
  | None => LetRefusal pre
  | Some next =>
      if terminal && owns (returned s) (return_type s) (installed next)
      then Returned pre next (return_type s)
      else TerminalRefusal pre next
  end.

Lemma rec02b_exact_initial : forall s fr,
  matches s (Initial (declaration s) (revision s) (original_owner s) fr) = true.
Proof. intros; unfold matches; simpl; now rewrite !Nat.eqb_refl. Qed.

Lemma rec02b_native_refusal_keeps_prefix : forall s pre proposed terminal,
  run s pre proposed None terminal = LetRefusal pre.
Proof. reflexivity. Qed.

Lemma rec02b_plan_refusal_keeps_prefix : forall s pre proposed native terminal,
  plan_eqb proposed (bindings (fields s)) = false ->
  run s pre proposed native terminal = LetRefusal pre.
Proof.
  intros s pre proposed [actual|] terminal H; unfold run, step; [|reflexivity].
  rewrite H, andb_false_r. reflexivity.
Qed.

Lemma rec02b_success_restores_fields_and_frame : forall s pre proposed native next,
  step s pre proposed native = Some next ->
  installed next = map restore (bindings (fields s)) /\ carried next = original_frame pre.
Proof.
  intros s pre proposed [actual|] next H; unfold step in H; [|discriminate].
  destruct (matches s pre && plan_eqb proposed (bindings (fields s))
    && plan_eqb actual (bindings (fields s))); inversion H; subst; auto.
Qed.

Lemma rec02b_owned_shape_uses_destination : forall label_id target ty,
  restore (label_id, target, Owned, ty) = Meta target Owned ty (Some target).
Proof. reflexivity. Qed.

Lemma rec02b_terminal_refusal_keeps_postlet : forall s pre proposed native next,
  step s pre proposed native = Some next ->
  run s pre proposed native false = TerminalRefusal pre next.
Proof. intros; unfold run; now rewrite H. Qed.

Lemma rec02b_return_uses_checked_type : forall s pre proposed native next ty,
  run s pre proposed native true = Returned pre next ty ->
  step s pre proposed native = Some next /\ ty = return_type s.
Proof.
  intros s pre proposed native next ty H; unfold run in H.
  destruct (step s pre proposed native) as [actual|]; [|discriminate].
  destruct (owns (returned s) (return_type s) (installed actual));
    inversion H; subst; auto.
Qed.

Print Assumptions rec02b_exact_ordered_plan.
Print Assumptions rec02b_exact_initial.
Print Assumptions rec02b_native_refusal_keeps_prefix.
Print Assumptions rec02b_plan_refusal_keeps_prefix.
Print Assumptions rec02b_success_restores_fields_and_frame.
Print Assumptions rec02b_owned_shape_uses_destination.
Print Assumptions rec02b_terminal_refusal_keeps_postlet.
Print Assumptions rec02b_return_uses_checked_type.
