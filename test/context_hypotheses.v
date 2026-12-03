From QuickChick Require Import QuickChick.

(* quickchick keeps every hypothesis connected to the goal, however the
   context is ordered, and reports the hypotheses it drops. *)
Inductive R : nat -> nat -> Prop :=
| R0 : forall y, R 0 y.
Inductive Q : nat -> Prop :=
| Q1 : Q 1.
QuickChick Derive Checker for (Q y).
QuickChick Derive Generator for (fun y => R x y).

(* H2 is introduced after H1, but only H1 links y to the goal. The test must
   still check H2: its checker for Q appears in the generated helpers. *)
Lemma later_hypothesis : forall x y, R x y -> Q y -> x = 0.
Proof.
  intros x y H1 H2.
  quickchick 3.
  match goal with
  | h := ?body |- _ => lazymatch body with context [Q] => idtac end
  | _ => fail "the hypothesis Q y was dropped"
  end.
Abort.

(* A hypothesis about other variables is dropped, with a warning. *)
Lemma unrelated : forall x z : nat, z < 0 -> x = x.
Proof.
  intros x z H.
  Set Warnings "+quickchick-dropped-hypothesis".
  Fail quickchick 3.
  Set Warnings "-quickchick-dropped-hypothesis".
  quickchick 3.
Abort.
