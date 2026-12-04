From QuickChick Require Import QuickChick.

(* Schedule search is configured with Rocq options. Pruning is exact, so
   turning it off selects the same schedules. *)
Inductive le' : nat -> nat -> Prop :=
| le_n' : forall n, le' n n
| le_S' : forall n m, le' n m -> le' n (S m).
Unset QuickChick Pruning.
QuickChick Derive Checker for (le' n m).
Set QuickChick Pruning.
Example unpruned_checker : @decOpt (le' 2 4) _ 10 = Some true.
Proof. reflexivity. Qed.

(* Searches that cannot prune stop at a candidate limit, with a warning. *)
Inductive between : nat -> nat -> nat -> Prop :=
| Between : forall a b c, le' a b -> le' b c -> between a b c.
Section Limit.
Local Unset QuickChick Pruning.
Local Set QuickChick Max Candidates 1.
Set Warnings "+quickchick-candidate-limit".
Fail QuickChick Derive Generator for (fun b => between a b c).
Set Warnings "-quickchick-candidate-limit".
QuickChick Derive Generator for (fun b => between a b c).
End Limit.

(* The old debug command still works, with a deprecation warning. *)
Set Warnings "+deprecated-quickchick-debug-command".
Fail QuickChickDebug Debug On.
Set Warnings "-deprecated-quickchick-debug-command".
QuickChickDebug Debug On.
Unset QuickChick Debug.
