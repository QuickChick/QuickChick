(* QuickChick's settings are Rocq options, so they live in the file, follow
   sections, Local/Export and Undo, and are seen by the build. [QuickChick
   Pruning] and [QuickChick Max Candidates] are meant for users; the [QuickChick Debug] options
   trace, check and switch off parts of the engine for development and
   validation. *)

let key l = "QuickChick" :: l
let debug_key l = key ("Debug" :: l)

(* Score-based pruning of schedule search (exact; on by default). *)
let pruning = Compat.bool_option (key ["Pruning"]) true

(* Candidates per constructor for searches that cannot prune (pruning off,
   cardinality, Rocq scorers without a proved bound); 0 for no limit. *)
let max_candidates = Compat.int_option (key ["Max"; "Candidates"]) 1000

(* Plugin debug output (formerly [QuickChickDebug Debug On]). *)
let debug = Compat.bool_option (key ["Debug"]) false

(* Tracing. *)
let trace = Compat.bool_option (debug_key ["Trace"]) false
let trace_bounds = Compat.bool_option (debug_key ["Bounds"]) false
let trace_constructor = Compat.string_option (debug_key ["Trace"; "Constructor"])
let trace_relation = Compat.string_option (debug_key ["Trace"; "Relation"])
let ties = Compat.int_option (debug_key ["Ties"]) 0
let selection_log = Compat.string_option (debug_key ["Selection"; "Log"])
let groups_log = Compat.string_option (debug_key ["Groups"; "Log"])

(* Checking modes. *)
let verify_pruning = Compat.bool_option (debug_key ["Verify"; "Pruning"]) false
let verify_groups = Compat.bool_option (debug_key ["Verify"; "Groups"]) false
let pruning_baseline = Compat.bool_option (debug_key ["Pruning"; "Baseline"]) false
let check_caches = Compat.bool_option (debug_key ["Check"; "Caches"]) false

(* Switches that only disable a speed-up, plus the search limits. *)
let groups = Compat.bool_option (debug_key ["Groups"]) true
let memo_sharing = Compat.bool_option (debug_key ["Memo"; "Sharing"]) true
let context_replay = Compat.bool_option (debug_key ["Context"; "Replay"]) true
let lazy_theorem_scoring = Compat.bool_option (debug_key ["Lazy"; "Theorem"; "Scoring"]) true
let fixed_point = Compat.bool_option (debug_key ["Fixed"; "Point"]) true
let fixed_point_rounds = Compat.int_option (debug_key ["Fixed"; "Point"; "Rounds"]) 10

let swap_reduction_option = Compat.bool_option (debug_key ["Swap"; "Reduction"]) true
(* Diagnostics compare against the unreduced search by suspending it. *)
let swap_reduction_suspended = ref false
let swap_reduction () = swap_reduction_option () && not !swap_reduction_suspended
