# spec-in-iris

First-class continuation-passing specifications for [Iris](https://iris-project.org/) in Rocq,
based on [`proposal.md`](proposal.md) by
[Max Vistrup](https://plf.inf.ethz.ch/people/person-detail.html?persid=317592).

```coq
Record spec (Λ : language) (Σ : gFunctors) := Spec {
  spec_car :> (val Λ → iProp Σ) → iProp Σ
}.

Definition has_spec s E e S : iProp Σ :=
  (∀ Φ : val Λ → iProp Σ, S Φ -∗ WP e @ s; E {{ Φ }})%I.
```

Ordinary Iris triples are recovered as:

```coq
has_spec s E e (spec_require P (spec_ensure Q))
  ⊣⊢ (P -∗ WP e @ s; E {{ Q }}).
```

## Build

Requires Rocq 9.2 and Iris 4.5 (see [`rocq-spec-in-iris.opam`](rocq-spec-in-iris.opam)).

```sh
opam install . --deps-only --with-test
dune build @all @runtest
```

Run `scripts/ci.sh` for source checks, build and tests, and `opam lint`.

## Contents

- **Core** ([`spec.v`](theories/spec.v), [`has_spec.v`](theories/has_spec.v), [`notation.v`](theories/notation.v), [`proofmode.v`](theories/proofmode.v)) — combinators, refinement, WP rules, surface syntax, and proof-mode tactics
- **Persistence and Texan triples** ([`persistent.v`](theories/persistent.v), [`texan.v`](theories/texan.v)) — `□ has_spec` and equivalence with Iris Texan triples for non-values
- **Updates** ([`updates.v`](theories/updates.v), [`translation.v`](theories/translation.v), [`counterexamples.v`](theories/counterexamples.v)) — update-aware refinement, `ensure` translation, and counterexamples
- **Logical atomicity** ([`atomic.v`](theories/atomic.v)) — `atomic_wp` embedding, invariants, and suffix composition
- **Examples and tests** ([`examples/`](examples/), [`tests/`](tests/)) — HeapLang examples (read/write, sequential client, atomic FAA) and regression tests
