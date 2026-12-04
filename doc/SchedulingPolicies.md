# Schedule selection and scoring

A derived generator, enumerator or checker runs one *schedule* per
constructor: an order in which to produce, match and check the constructor's
variables and premises. QuickChick enumerates the possible schedules of each
constructor, scores them with the selected *scorer*, and generates code from
the best one. This document describes the scorers, how to write one in Rocq,
and how the search stays exact and bounded.

## Search

For each constructor, the scheduler repeatedly picks the next premise to
schedule and commits its steps. A positive premise produces all of its
eligible unbound outputs; a premise whose arguments are all bound becomes a
check. Orders that differ only by swapping two independent premises are
explored once (`Unset QuickChick Debug Swap Reduction.` disables this
reduction).

Selection is exact: the chosen schedule is the best under the scorer among
all candidates, and among equal scores the first one found wins. Candidate
identifiers follow search order, so ties are deterministic. Two mechanisms
keep the search bounded.

- **Score pruning.** A partial schedule is cut when its bound shows that no
  completion can beat the best complete schedule found so far. Because the
  earlier candidate wins ties, cutting on "no better than the incumbent" does
  not change the selection. Pruning is on by default. Scorers without a bound
  (cardinality, and Rocq scorers that do not prove theirs) search
  exhaustively up to 1,000 candidates per constructor (`Set QuickChick Max
  Candidates n.`, 0 for no limit); the limit applies only to them. Reaching
  it is reported by the warning `quickchick-candidate-limit`.
- **Independent groups.** Premises that share no unbound variables form
  separate groups, searched on their own. Combining group scores can reverse a
  local preference (a maximum absorbs a lead that a sum keeps), so each group
  keeps every schedule that is not dominated, and the combinations of these
  are ranked as ordinary candidates. With pruning on, a constructor with one
  group is pruned and one with several is searched group by group.

Each dependency derivation (a mode of another relation called by a schedule)
is a search of its own, with its own incumbent, and its result is memoized.

## Choosing a scorer

`QuickChick Scorer <name>.` (or `QC Scorer <name>.`) selects the scorer for
the derivations that follow in the file. The choice follows undo and
backtracking and is not exported to importing files; a prepared `quickchick`
test keeps the schedules it was prepared with. An unknown name is an error
listing the scorers.

| Scorer | Ranks by |
| --- | --- |
| `density_then_vars` (default; also `density`) | density, then fewer uses of bound variables |
| `density_counts_then_vars` | density, then fewer steps at each worse density, then variable uses |
| `density_only` | density |
| `vars_then_density` | variable uses, then density |
| `vars_only` | variable uses |
| `budget_aware` | Specimen's six-field BudgetAware score |
| `cardinality` (experimental) | filters by acceptance class |
| any constant of type `SchedulingPolicy.policy` | that policy (see below) |

**Density.** Each step has a grade: in ascending order Checking,
Backtracking, Neutral, Partial and Total. A producer's density is its lowest
step grade and higher is better; a checker's or enumerator's is its highest
step grade and lower is better. A call to another relation takes the grade
of that relation's mode, derived on demand. *Variable uses* counts how often
already bound variables are read, which favours schedules that produce
values rather than test them.

**BudgetAware.** `budget_aware` extends Specimen's completed score. Its
fields, compared lexicographically, are incomplete guesses, selectivity,
density, fabrication, locality, input-check dependencies and variable
dependencies. Incomplete guesses, which Specimen does not have, count the
values a checker or enumerator guesses from a type whose enumeration is not
complete, so that the size bound can cut the guess short and the answer be
unknown; they include those of the enumerators a schedule uses. Fabrication
counts every guess. A relation's score, as a caller sees it, is the worst
over its input-pattern coverage leaves of the best score among each leaf's
constructors, since one call follows one leaf (Specimen sums over leaves).
An uncovered leaf, a recursive call, or a dependency that is not yet derived
scores Partial. A schedule the score cannot represent (one
with a `let` step) is an error rather than a fallback.

**Cardinality** (experimental) reads a schedule as a query plan. Counts are
growth classes in the size bound (`1 < fin < poly < exp`). Each filter (a
check, a refutable match on a produced value, or a producer given generated
inputs) has an acceptance class: what it admits over what reaches it. The
score counts filters with acceptance `1/exp`, then `1/poly`, then unknown,
then constant; fewer is better. It has no pruning bound, and its scores can
depend on which other modes the search has already derived.

## Writing a scorer in Rocq

A scorer is a value of `QuickChick.SchedulingPolicy.policy`
(`src/SchedulingPolicy.v`). It chooses its own score type, scores the steps
of a candidate, combines them into a schedule score (seeing the whole
schedule if it wants), and compares scores; lower is better.
`doc/ScoringDemo.v` is a complete example.

`QC Scorer my_policy.` extracts the policy to OCaml, compiles it with
`ocamlfind ocamlopt`, and loads it into the plugin, so scoring runs as native
code. The compiled object is cached in `$XDG_CACHE_HOME/quickchick/scorers`
(by default `~/.cache/quickchick/scorers`), keyed by the extracted code and
the plugin. Because the cached code is loaded and run, the directory must
belong to the current user and be writable only by them; QuickChick creates
it that way and refuses a directory that is not.

**Views.** The policy sees each candidate's steps with their sources, grades
and patterns, the constructor's locals and inputs, and the state of each
dependency a step calls: `Completed` with its score under the same policy (a
relation's score is computed by the policy's `score_leaf` and
`score_inductive` over its coverage leaves), `InProgress`, `SuppliedInstance`
when an instance in context provides it, or `Pending`. Local identifiers are
stable throughout a derivation.

**Grouping.** `policy_grouping` declares how the score combines over
independent groups: a unit, a combine function, and the comparison as a
lexicographic list of fields, each `Additive` (a sum) or `Extremal` (a
maximum or minimum). The plugin trusts these laws; declaring a maximum
`Additive` is unsound. With `policy_grouping := None` each constructor is
searched jointly.

**Pruning.** A policy is pruned with its `lower_bound` when
`policy_bound_sound` proves the bound admissible: no complete schedule below
a search node scores better than the bound at that node (`bound_admissible`).
A search node lists its committed steps (each with its grade and whether that
grade is final), the remaining premises, how many of them must become
positive checks, and the variable uses every completion still incurs. The
schedule below may be scored in a context that knows more, since a pending
dependency may have completed meanwhile, so a step scorer must score an
unknown dependency no worse than any completed one. A proof that uses axioms,
such as an admitted lemma, still enables pruning, with a warning. Without a
proof the policy is searched unpruned, under the candidate limit
(`QuickChick Max Candidates`).

`src/SchedulingPolicyLaws.v` builds policies with these proofs:

- `fold_policy M f floor kind` combines step scores in an ordered monoid `M`
  (`nat_max` and `nat_sum` are provided). Its bound combines the committed
  steps' scores and, once per forced check, an optional `floor` that every
  positive check reaches.
- `spec_step_scorer` builds a step scorer that reads only the specification;
  `dependency_step_scorer` one that also reads the completed score of the
  dependency a step calls.
- `lex_policy p q` compares two policies lexicographically, and `uses_policy`
  counts variable uses with a bound that includes the node's future uses.

`test/compiled_density.v` writes the default density ranking as such a
policy. On a large typing relation it selects exactly what the built-in does,
with the same pruning, in about twice the time: the cost is quoting each
search node into the policy's view types.

## Pruning bounds

The built-in bounds are computed from a node's committed steps. Density uses
the committed grades plus Checking for each forced check. BudgetAware scores
the committed steps with unresolved dependencies at their best. Both add a
look-ahead for variable uses: a variable a committed step binds counts once
in each remaining positive premise that mentions it, and an unbound variable
that is a bare argument of k remaining premises counts k - 1 times, since
only one of them can produce it. A dependency's grade enters a bound only
when its derivation read no provisional grade; otherwise the bound uses the
best possible grade, which keeps it admissible.

`test/proofs/` proves these bounds admissible and the cuts exact, for a
model of the OCaml code: `DensityPrefixBound.v` for every density ranking,
`BudgetAwarePrefixBound.v` for BudgetAware, and `DensityLookahead.v` for the
look-ahead. Their premises are that committed steps and forced checks keep
their grades in every completion, a variable is produced at most once, and
outputs are unbound when a premise is scheduled.
`Set QuickChick Debug Verify Pruning.` checks every bound against every
completed descendant at run time; `test/pruning_verify` and
`test/pruning_verify_budget` run in that mode. `Unset QuickChick Pruning.`
turns pruning off.

## Dependencies and the memo

A relation mode derived during a derivation is memoized with its schedule,
grade and score. An entry whose derivation read no provisional grade from
outside itself is shared by every candidate of the top-level derivation.
Other entries depend on what was in progress when they were derived; such an
entry is recorded with the entries it read and replayed wherever those reads
see the same values. A candidate's score therefore does not depend on which
candidates were scored before it.

Modes that call each other form cycles: a mode's search may need the score
of a mode still being derived further up. It then reads a placeholder for
that mode, and the mode at the bottom of the cycle is its root. While the root
is in progress, each mode of the cycle is derived once and shared by every
candidate. When the root completes, the cycle is solved as a fixed point:
the root is derived again, each in-progress mode now reading the grade and
score its previous round computed, until a round reproduces every grade and
score its readers saw. BudgetAware's counts can grow without bound around a
cycle; a count that grows is seeded as unbounded for the next round, and
later rounds recompute it, so it settles at its exact value or stays
unbounded when nothing cheaper exists. Cycles that do not settle within ten
rounds (`Set QuickChick Debug Fixed Point Rounds n.`) keep their last round
and are reported by the warning `quickchick-fixed-point-unsettled`; the
derived code is still correct. With `Set QuickChick Debug Trace.` each round
prints how many modes it re-derived and which changed;
`Unset QuickChick Debug Fixed Point.` turns cycle solving off.

Theorem schedules are ranked by the active scorer. BudgetAware and compiled
policies score a theorem schedule as a generator of the hypotheses' values;
cardinality ranks theorems by density. In `quickchick n i`, `n` is the test
size and `i` a schedule index, counted from 0 for the best; indices range over
the grouped combinations, and an out-of-range index is an error.
`quickchick_schedules` lists the candidates with their scores in that order.

Under the density family, `quickchick n i` scores candidates lazily: it keeps
the `i+1` best scored so far, and once the grades seen so far show a
candidate cannot beat the `i+1`-th of them, its remaining dependencies are not
derived. Index 0 keeps only the incumbent. BudgetAware and compiled policies,
and the listing, score every candidate. With
`Set QuickChick Debug Verify Pruning.` the lazy ranking is checked against
scoring every candidate.

## Constructor weights

Derived generators choose among constructors by weight. By default a base
constructor has weight 1 and a recursive one the current size.
`QuickChickWeights [(C, 3); (D, size)]` overrides this per constructor, with a
number or `size`, which means the current size plus one. Enumerators and
checkers do not use weights. A weight is looked up by the constructor's name
and is not substituted through functor application.

## Diagnostics

Schedule selection has two user settings: `Unset QuickChick Pruning.` turns
pruning off, and `Set QuickChick Max Candidates n.` changes the candidate
limit of searches that do not prune. The `QuickChick Debug` options below are for developing
and validating the engine; none is needed in normal use. Like other Rocq
options they can be `Local` or `#[export]` and follow sections and Undo.

| Option | Effect |
| --- | --- |
| `Set QuickChick Debug.` | Print the plugin's debug output (formerly `QuickChickDebug Debug On`). |
| `Set QuickChick Debug Trace.` | Report each selection (policy, candidate count, identifier, score), fixed-point rounds and cardinality counts. |
| `Set QuickChick Debug Bounds.` | With the trace, report every bound and leaf score. |
| `Set QuickChick Debug Trace Constructor "C".` | Print the score of every candidate schedule for constructor `C`. |
| `Set QuickChick Debug Trace Relation "R".` | Print the BudgetAware scores of every candidate for relation `R`. |
| `Set QuickChick Debug Ties n.` | Report up to `n` ties among the best candidates (0, the default, for none). |
| `Set QuickChick Debug Selection Log "file".` | Append one line per selected constructor schedule. |
| `Set QuickChick Debug Verify Pruning.` | Check bounds against completed schedules instead of cutting. |
| `Set QuickChick Debug Verify Groups.` | Also run the joint search and fail if the best score differs. |
| `Set QuickChick Debug Groups Log "file".` | With group verification, append one line per verified constructor. |
| `Set QuickChick Debug Check Caches.` | Recheck cached instance answers and recursive requests. |
| `Set QuickChick Debug Fixed Point Rounds n.` | Change the round limit for cycles (default 10). |
| `Unset QuickChick Debug Groups.` | Search all premises jointly. |
| `Unset QuickChick Debug Swap Reduction.` | Explore swap-equivalent orderings separately. |
| `Unset QuickChick Debug Memo Sharing.`, `Unset QuickChick Debug Context Replay.` | Disable memo sharing or contextual replay. |
| `Unset QuickChick Debug Lazy Theorem Scoring.` | Score every theorem candidate. |
| `Unset QuickChick Debug Fixed Point.` | Turn cycle solving off. |

To apply an option to every file of a run, load QuickChick first on the
command line, for example
`coqc -rfrom QuickChick QuickChick -set "QuickChick Debug Verify Pruning" ...`;
without the `-rfrom`, the option does not exist yet when `-set` is read.
