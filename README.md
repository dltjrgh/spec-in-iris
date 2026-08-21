# CPS Specifications in Iris

`spec-in-iris` is a small Iris library for writing compositional program
specifications as continuation-passing proposition transformers.

## A specification first

The surface language keeps resource flow visible in the specification itself.
This example describes a HeapLang program that either writes a new value or
reads the old one:

```coq
Context `{!heapGS Σ}.

Definition heap_read_or_write_spec
    (c : val) (l : loc) (new : val) : spec heap_lang Σ :=
  SPEC
    require b : bool, ⌜c = #b⌝;
    require old : val, l ↦ old;
    if b then
      ensure r,
        ⌜r = #()⌝ ∗ l ↦ new
    else
      ensure r,
        ⌜r = old⌝ ∗ l ↦ old
  END.
```

`require` supplies resources to the program; `ensure` returns resources to its
client. The specification may quantify over values, branch, and compose with
other specifications. `JUDGMENT ... END` connects it to a program, while
`iApplySpec` and `iSpecBind` support proof-mode use and sequential composition.
The complete proof is in
[`examples/read_or_write.v`](theories/examples/read_or_write.v).

The CPS semantics recovers the ordinary Iris triple exactly:

```coq
has_spec s E e (spec_require P (spec_ensure Q))
  ⊣⊢
(P -∗ WP e @ s; E {{ Q }}).
```

Specifications also support refinement, equivalence, framing, and exact
embeddings of logically atomic triples.

## Library

| Module | Purpose |
| --- | --- |
| [`spec/spec.v`](theories/spec/spec.v) | CPS specifications, combinators, refinement, and algebraic laws |
| [`spec/rules.v`](theories/spec/rules.v) | `has_spec` and its structural, WP, bind, frame, value, and pure rules |
| [`spec/atomic.v`](theories/spec/atomic.v) | Logically atomic specifications and atomic composition |
| [`spec/proofmode.v`](theories/spec/proofmode.v) | Proof-mode instances, `iApplySpec`, and `iSpecBind` |
| [`spec/notation.v`](theories/spec/notation.v) | `SPEC ... END` and `JUDGMENT ... END` syntax |

The package installs these five modules and
[`prelude/options.v`](theories/prelude/options.v). HeapLang
[`examples`](theories/examples/) and [`tests`](theories/tests/) stay in the
repository and are checked but not installed.

## Building

The supported versions are Rocq 9.2.x and `rocq-iris` 4.5.x. From the local
opam switch for this repository:

```sh
opam exec --switch=. -- make deps
opam exec --switch=. -- make
```

`make deps` installs build and test dependencies. `make` builds the public
library, and `make install` installs only the modules listed above.

## Checks

```sh
opam exec --switch=. -- make check
```

This builds all 14 library, example, and test modules and runs the style,
kernel, assumptions, package, documentation-link, and staged-install checks.
`make test` is an alias for the same command.
