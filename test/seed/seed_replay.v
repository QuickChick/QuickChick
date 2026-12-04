From QuickChick Require Import QuickChick.
From Coq Require Import List String ExtrOcamlNatInt.
Import ListNotations.

(* A failing property in an extracted test program. Run twice with the same
   QUICKCHICK_SEED, it must find the same counterexample and report the seed
   (see the rules in test/seed/dune). *)
Definition short (l : list nat) := negb (Nat.leb 3 (List.length l)).

Definition main := runTests [ qc "short" short ].

Extraction "seed_replay.ml" main.
