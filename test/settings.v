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

(* The old debug command still works, with a deprecation warning. *)
Set Warnings "+deprecated-quickchick-debug-command".
Fail QuickChickDebug Debug On.
Set Warnings "-deprecated-quickchick-debug-command".
QuickChickDebug Debug On.
Unset QuickChick Debug.
