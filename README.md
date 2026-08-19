# CPS Specifications in Iris

## Status

All required goals in [`proposal.md`](proposal.md), including the optional
logically atomic specifications goal, are complete. Post-baseline maintenance
only reorganizes, renames, packages, and documents the checked development; the
mapping from the frozen baseline is recorded in [`COMPLETION.md`](COMPLETION.md).

## Core idea

A specification is an Iris proposition transformer in continuation-passing
style:

```coq
Record spec (Λ : language) (Σ : gFunctors) := Spec {
  spec_car :> (val Λ → iProp Σ) → iProp Σ
}.

Definition has_spec
    (s : stuckness) (E : coPset)
    (e : expr Λ) (S : spec Λ Σ) : iProp Σ :=
  (∀ Φ, S Φ -∗ WP e @ s; E {{ Φ }})%I.
```

`spec_require P S` supplies a resource to the remainder of a specification,
while `spec_ensure Q` passes the promised result to the client continuation.
`spec_exists` packages dependent families, `spec_bind` composes specifications,
and `SpecMono` records continuation monotonicity. Refinement uses the stdpp
relation `S ⊑ T`, where `S` is the stronger specification, and `≡` is mutual
refinement.

The ordinary Iris triple is recovered exactly:

```coq
has_spec s E e (spec_require P (spec_ensure Q))
  ⊣⊢
(P -∗ WP e @ s; E {{ Q }}).
```

## Repository layout

```text
theories/prelude/options.v  project-wide Rocq and Iris options
theories/spec/              five public theory modules
theories/examples/          five HeapLang example modules
theories/tests/             DSL, proof-mode, and assumption audits
rocq-spec-in-iris.opam      package metadata and pinned constraints
_CoqProject                 tracked, hand-curated module order
```

## Theory modules

| Module | Responsibility |
| --- | --- |
| [`spec/spec.v`](theories/spec/spec.v) | CPS object, combinators, `SpecMono`, refinement/equivalence instances, and algebraic laws |
| [`spec/rules.v`](theories/spec/rules.v) | `has_spec`, structural and WP rules, bind/frame/value/pure transport, and `wp_*_via_spec` results |
| [`spec/atomic.v`](theories/spec/atomic.v) | Exact logically atomic embedding, mask monotonicity, and atomic suffix composition |
| [`spec/proofmode.v`](theories/spec/proofmode.v) | Iris proof-mode instances plus `iApplySpec` and `iSpecBind` |
| [`spec/notation.v`](theories/spec/notation.v) | The `SPEC ... END` and `JUDGMENT ... END` custom entries |

## Surface language

The custom entries expose dependent requirements, postconditions, and branches
without changing the underlying CPS semantics:

```coq
Definition heap_read_or_write_spec c l new : spec heap_lang Σ :=
  SPEC
    require b : bool, ⌜c = #b⌝;
    require old : val, l ↦ old;
    if b then
      ensure r, ⌜r = #()⌝ ∗ l ↦ new
    else
      ensure r, ⌜r = old⌝ ∗ l ↦ old
  END.
```

`JUDGMENT ... END` supports both general `has_spec` judgments and Hoare-style
notation. `iApplySpec` applies such judgments while keeping the CPS
continuation implicit; `iSpecBind` packages composition through a HeapLang
evaluation context.

## Atomic specifications

`spec_atomic` reifies Iris `atomic_wp` as a first-class CPS specification, and
`has_spec_atomic` proves the exact embedding. The library also provides mask
weakening and a reusable rule that moves a post-linearization suffix into a
private atomic postcondition. The examples cover primitive FAA, a retrying CAS
loop, shared and counted parallel clients, private postconditions, and a
non-empty private witness telescope. The frozen goal-by-goal progression is in
[`COMPLETION.md`](COMPLETION.md#optional-goal).

These results concern Iris partial correctness and logical atomicity. They make
no termination, lock-freedom, or wait-freedom claim.

## Examples

| Module | Coverage |
| --- | --- |
| [`examples/increment.v`](theories/examples/increment.v) | Load, store, add-one, sequential increment, refinement, and DSL surface |
| [`examples/read_or_write.v`](theories/examples/read_or_write.v) | Conditional read-or-write behavior through `spec_if` |
| [`examples/faa.v`](theories/examples/faa.v) | One atomic FAA specification shared by primitive FAA and a CAS-loop implementation |
| [`examples/faa_clients.v`](theories/examples/faa_clients.v) | Shared invariants, parallel calls, counted completion, and symmetry reuse |
| [`examples/faa_receipt.v`](theories/examples/faa_receipt.v) | Private receipt postconditions and fresh-location private witnesses |

## Building

Requirements are OCaml 4.14.2, Rocq 9.0.0,
`coq-iris.dev.2025-07-17.3.adf6beba`, and
`coq-iris-heap-lang.dev.2025-07-17.3.adf6beba`. Run these commands in a fresh checkout that does not yet contain a local
`_opam` switch:

```sh
opam switch create . ocaml-base-compiler.4.14.2 --no-install
eval "$(opam env --switch=. --set-switch)"
opam repository add --switch=. coq-released https://coq.inria.fr/opam/released
opam repository add --switch=. iris-dev git+https://gitlab.mpi-sws.org/iris/opam.git
make builddep
make -j"$(nproc)"
```

`_CoqProject` is tracked and lists every module explicitly. `Makefile.coq` is
the generated build artifact. If the dated iris-dev snapshot is no longer
published, pin both Iris packages to the certified source revision before
`make builddep`:

```sh
opam pin add --switch=. coq-iris \
  git+https://gitlab.mpi-sws.org/iris/iris.git#adf6beba --no-action
opam pin add --switch=. coq-iris-heap-lang \
  git+https://gitlab.mpi-sws.org/iris/iris.git#adf6beba --no-action
make builddep
```

## Tests and audits

`make` builds the three modules under `theories/tests/` together with the
library and examples. The main local checks are:

```sh
make clean && make -j"$(nproc)"
make validate
git grep -nE "(Admitted|admit|Abort|give_up)" -- theories
git grep -nE "^[[:space:]]*(Axiom|Parameter)[[:space:]]" -- theories
git grep -l "Print Assumptions" -- theories
```

`make validate` runs `rocqchk`. The final grep must name only
`theories/tests/assumptions.v`, whose header records the expected count of
closed-context audit results.

## Completion record

[`COMPLETION.md`](COMPLETION.md) is the frozen research completion record plus
a maintenance appendix. It maps baseline paths and theorem names to the
current layout and records the reproducibility and soundness audits.
