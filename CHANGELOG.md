# Changelog
All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](http://keepachangelog.com/en/1.0.0/)
and this project adheres to [Semantic Versioning](http://semver.org/spec/v2.0.0.html).

## [Unreleased]

Major 3.0 release of QuickChick. Generators, enumerators and checkers for
inductive relations are now built from schedules: QuickChick searches the
orders in which a constructor's premises can be generated or checked and
picks the best one. See the [migration guide](doc/3.0Migration.md).

### Added
- `quickchick` generates values that satisfy the goal's hypotheses, instead
  of generating arbitrary values and filtering them. It derives what it
  needs; generated tests and helpers stay local to the proof.
  + `quickchick n i` runs schedule `i` at size `n`; `quickchick_schedules`
    lists the schedules best first.
  + Counterexamples are shrunk. A shrunk value that breaks a hypothesis is
    discarded.
  + Hypotheses that do not mention the goal's variables are dropped, with
    the warning `quickchick-dropped-hypothesis`.
- Choose how schedules are scored with `QuickChick Scorer <name>`
  (`density`, the default, `budget_aware` or `cardinality`). Scorers can
  also be written in Rocq; see `doc/SchedulingPolicies.md`.
- `QuickChick Derive Explain <class> for <target>` prints the schedule
  chosen for each constructor.
- Derive for more relations:
  + fixed or repeated inputs, `(le' 2 y)`, `(R x x)`;
  + outputs out of order, `(fun '(y, x) => R x y)`;
  + function calls, `match` and `if` in conclusions;
  + function-valued arguments, such as a typing context `nat -> ty`;
  + premises defined by functions, such as `List.In`;
  + definitions that name a relation, `Definition Step := R`.
- Derive a missing `Dec_Eq` instance when an equality check needs one.
  Instances QuickChick derives on its own are reported by the warning
  `quickchick-derived-instance`.
- Derive `Show`, `Shrink` and `Arbitrary` for records and `Variant`s
  (#155, #285), and for types with explicit parameters.
- Derive generators for mutual types where only some members have a base
  constructor.
- A failing test prints its seed; set `QUICKCHICK_SEED` to that number to
  replay it.
- `QuickChick Extract Dir "path"` (or `QC Extract Dir`).
- Bare `Derive` again, opt-in with `From QuickChick Require Import
  LegacyDerive`.
- `Dec` instances for `P <-> Q`, `True` and `False`.
- Options `QuickChick Pruning` and `QuickChick Max Candidates`, and
  `QuickChick Debug ...` options for tracing.

### Changed
- Rename `QCDerive` to `QuickChick Derive`, with the short form `QC Derive`.
  `QC` and `Scorer` are now keywords.
- `QuickChickDebug Debug On` is deprecated; use `Set QuickChick Debug`.
- Test programs are compiled with `ocamlfind ocamlopt` unless `QCInclude`
  is used, which makes each test start about five times faster.

### Removed
- The old derivation engine and the `using` clauses of derivation commands.
- Generation of correctness proofs for derived instances. The semantic
  definitions and lemmas remain; `tutorials/DerivingProofs.v` shows how to
  write proofs by hand.
- The `Makefile` build; `make` now runs `dune`.

### Fixed
- Testing inside modules and on properties of applied functors.
- Relations with the same name in different modules are no longer
  confused (#311).
- Goals about `List.In` and other functions no longer crash `quickchick` (#109).
- A missing `Show` instance is reported instead of a kernel anomaly.
- Unsupported goals and premises give a clear error instead of an anomaly.
- Shrinking stops after `maxShrinks` successful shrinks (#293).
- `forAllShrinkNonDet n` retries a discarded shrink up to `n` times (#372).
- Commands keep working when the implicit arguments of `sampleGen`, `show`
  or `quickCheck` are changed (#351).

### Compatibility
- Support Coq 8.15 to 8.20 and Rocq 9.0 and 9.1.

## [2.2.0] - 2026-05-26

- Remove `Derive` in favor of `QCDerive` to avoid clash with Stdlib and Equations

## [2.1.0] - 2025-02-28

- Add compatibility with Rocq 9.
- Extend deriving for simple mutually inductive types.
- Fix a file system race that could happen when multiple `QuickChick` commands
  run in the same directory.

## [2.0.5] - 2024-12-05

- Fix `mycppo` script for Windows.

## [2.0.4] - 2024-09-18

- Add compatibility with Coq 8.20.
- Fix exponential blow up in derived generators and other deriving bugs.
- Rename `Derive` command to `QuickChickDerive` to disambiguate from Equation's `Derive` command.

## [2.0.3] - 2024-04-05

- Add compatiblity with Coq 8.19
- Improve robustness of `QuickChick` by generating truly unique temporary directories
- Resolve extraction warnings:
    + Avoid extraction-opaque-accessed by not depending on `Qed` reflection lemmas.
    + Make `StringOT.compare` and `AsciiOT.compare` `Defined` instead of `Qed`
    + Disable extraction-reserved-identifier

## [2.0.2] - 2024-01-04

## [2.0.1] - 2023-10-08

- Add compatibility with Coq 8.18

## [2.0.0] - 2022-04-13

Major 2.0 Release of QuickChick

- Introduce the notion of `Producer`, a typeclass that abstracts both generators and enumerators.
- No longer support a Monad instance for `G (option A)`. 
- bind notation for optional generators can be obtained by importing `BindOptNotation`,
  `x <-- c1 ;; c2` with a double arrow, resolving typeclass resolution issues.
- Include support for deriving checkers for inductive relations based on 
  [PLDI 2022](https://lemonidas.github.io/pdf/ComputingCorrectly.pdf). 
  
  `Derive Checker for (P x1 x2 ... xn)` 
  
  Defines an instance of the `DecOpt` typeclass that can be access using `??` notation.
- Introduce an enumeration monad `E`, with the same API as generators. Automatic 
  type-based enumerators for an inductive `T` can be derived using `Derive` notation:
  
  `Derive EnumSized for T.`
  
- Introduce the `EnumSizedSuchThat` typeclass for constrained enumeration, similar to 
  `GenSizedSuchThat`. Include support for deriving enumerators for inductive relations based on 
  [PLDI 2022](https://lemonidas.github.io/pdf/ComputingCorrectly.pdf). 
  
  `Derive EnumSizedSuchThat for (fun y => P x1 ... xn y xm ...).`
  
- Introduce convenient notation for deriving constrained generators:

  `Derive Generator for (fun y => P x1 x2 ... y ... xm ...)`
  
- Introduce a mechanism for [Merging Inductive Relations](https://lemonidas.github.io/pdf/MergingInductiveRelations.pdf).

  `Merge P with Q as R.`

- No longer support Coq 8.13 and 8.14

## [1.6.5] - 2022-04-13

- Support Coq 8.17
- No longer support Coq 8.11 and 8.12

## [1.6.4] - 2022-08-14

- Future proofing (internal changes, resolve warnings, keep up with the times)

## [1.6.3] - 2022-05-25

- Add `-use-ocamlfind` to invocations of `ocamlbuild`
- Add `--root=.` to invocations of `dune`, fixing tests using Dune
  without a `dune-project` file

## [1.6.2] - 2022-04-08
- Fix Windows compatibility: pass on environment when running test executable
  This fixes QuickChick in a Coq Platform "compiled from source" environment. (issue #269)

## [1.6.1] - 2022-03-03
- Add Windows compatibility
- Improve extraction of `randomRNat`, `randomRInt`, `randomRN` by using
  `Random.State.full_int` instead of `Random.State.int`.

## [1.6.0]
- Remove all dependency on perl (replaced with cppo (OCaml preprocessor) at compile time; awk at runtime).
- Added more informative error messages when tests fail to compile or throw exceptions.
- Fixed inefficient extraction of Nat arithmetic; this previously caused tests to run in time quadratic in the number of generated test cases.
- Added `RelDec` instance for `eq`.

## [1.5.1]
- Support Coq 8.11 to 8.14.

## [1.5.0]
- Support Coq 8.13.
- No longer support Coq 8.12.

## [1.4.0]
### Added
- Support Coq 8.12.

### Removed
- No longer support Coq 8.11.

## [1.3.2] - 2020-07-11
### Added
- `QCInclude` command to replace `Declare ML Module`.

### Fixed
- Sound extraction of `modn`.

### Changed
- `Decimal.int` no longer depend on an external file for extraction.

## [1.3.1] - 2020-04-06
### Changed
- Add `-cflags -w -3` to `ocamlbuild` for running extracted code.
  This silences the warning from using the deprecated `Pervasives` functions
  until it's fixed by Coq (Issue #11359).
- Rename `src/unify.ml` to `src/unifyQC.ml` to avoid clashing with the
  Coq module of the same name.

### Removed
- Remove our own reliance on `Pervasives`.
  This will enforce OCaml >= 4.07 going forward,
  but it's marked for deprecation anyways.

### Fixed
- Declare all scopes before using them.
- Fix most remaining warnings during compilation.
- Fix compatibility with ExtLib monad notations.

## [1.3.0] - 2020-03-19
### Added
- Support Coq 8.11.

### Removed
- No longer support Coq 8.10.

## [1.2.1] - 2020-04-09
Backport some fixes in [1.3.1] to Coq 8.10.
These changes are not included in [1.3.0].
### Fixed
- Fix most remaining warnings during compilation.
- Fix compatibility with ExtLib monad notations.

## [1.2.0] - 2020-01-30
### Added
- Support Coq 8.10.

### Removed
- No longer support Coq 8.9.

### Fixed
- `div`, `divn`, and `modn` no longer throw `Division_by_zero` exceptions.

## [1.1.0] - 2019-04-19
### Added
- Support Coq 8.9.

### Removed
- No longer support Coq 8.8.

### Fixed
- Examples use new generator combinators.
- Determine C source files with `*.c` rather than `*c`.
- Derive instances properly regardless of interpretation scope.

### Deprecated
- `-exclude` option in `quickChickTool` is deprecated. Use `-include` instead.

## [1.0.2] - 2018-08-22
### Added
- Functor and Applicative instances for generators.
- Decidable equivalence between `unit`s.
- `-N` option to modify max success in `quickChickTool`.
- Collect labels for discarded tests.
- `quickChickTool` takes Python and Solidity files.

### Changed
- Rename `BasicInterface` to `QuickChickInterface`.
- Rename `Eq` to `Dec_Eq`.
- Separate generator interface from implementation.

### Deprecated
- `elements`  is deprecated in favor of `elems_`.
- `oneof`     is deprecated in favor of `oneOf_`.
- `frequency` is deprecated in favor of `freq_`.

### Fixed
- Show lists with elements separated by `;` rather than `,`.

## [1.0.1] - 2018-06-13
### Added
- Support Coq 8.8
- `-include` option for `quickChickTool`.
- Highlighted success message for `quickChickTool`.
- Checker combinator `whenFail'`.
- Tagged mutants.
- Line number information of mutants.

### Fixed
- OPAM dependencies.

### Removed
- No longer support Coq 8.7

## [1.0.0] - 2018-04-06
### Added
- OPAM package `coq-quickchick` on [coq-released](https://coq.inria.fr/opam/www/).

[1.6.5]: https://github.com/QuickChick/QuickChick/compare/v1.6.4...v1.6.5
[1.6.4]: https://github.com/QuickChick/QuickChick/compare/v1.6.3...v1.6.4
[1.6.3]: https://github.com/QuickChick/QuickChick/compare/v1.6.2...v1.6.3
[1.6.2]: https://github.com/QuickChick/QuickChick/compare/v1.6.1...v1.6.2
[1.6.1]: https://github.com/QuickChick/QuickChick/compare/v1.6.0...v1.6.1
[1.6.0]: https://github.com/QuickChick/QuickChick/compare/v1.5.1...v1.6.0
[1.5.1]: https://github.com/QuickChick/QuickChick/compare/v1.5.0...v1.5.1
[1.5.0]: https://github.com/QuickChick/QuickChick/compare/v1.4.0...v1.5.0
[1.4.0]: https://github.com/QuickChick/QuickChick/compare/v1.3.2...v1.4.0
[1.3.2]: https://github.com/QuickChick/QuickChick/compare/v1.3.1...v1.3.2
[1.3.1]: https://github.com/QuickChick/QuickChick/compare/v1.3.0...v1.3.1
[1.3.0]: https://github.com/QuickChick/QuickChick/compare/v1.2.1...v1.3.0
[1.2.1]: https://github.com/QuickChick/QuickChick/compare/v1.2.0...v1.2.1
[1.2.0]: https://github.com/QuickChick/QuickChick/compare/v1.1.0...v1.2.0
[1.1.0]: https://github.com/QuickChick/QuickChick/compare/v1.0.2...v1.1.0
[1.0.2]: https://github.com/QuickChick/QuickChick/compare/v1.0.1...v1.0.2
[1.0.1]: https://github.com/QuickChick/QuickChick/compare/v1.0.0...v1.0.1
[1.0.0]: https://github.com/QuickChick/QuickChick/compare/itp-2015-final...v1.0.0
