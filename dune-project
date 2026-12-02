(lang dune 3.21)
(using rocq 0.11)
(using menhir 2.0)
(name coq-quickchick)
(version dev)

(generate_opam_files false) ; disable for one QuickChick release then drop coq-simple-io

(source (github QuickChick/QuickChick))
(license MIT)
(authors
  "Leonidas Lampropoulos"
  "Zoe Paraskevopoulou"
  "Maxime Denes"
  "Catalin Hritcu"
  "Benjamin Pierce"
  "Li-yao Xia"
  "Arthur Azevedo de Amorim"
  "Yishuai Li"
  "Antal Spector-Zabusky")
(maintainers "leonidas@umd.edu")

(package
 (name coq-quickchick)
 (synopsis "Randomized Property-Based Testing for Coq")
 (description
  "A library for property-based testing in Coq.

  - Combinators for testable properties and random generators.
  - QuickChick plugin for running tests in a Coq session.
  - Includes a mutation testing tool.")
 (depends
  (ocaml (>= 4.07))
  (menhir :build)
  (cppo (and :build (>= 1.6.8)))
  (coq (>= 8.15~))
  coq-ext-lib
  coq-mathcomp-ssreflect
  rocq-simple-io
  ocamlfind
  ocamlbuild)
)
