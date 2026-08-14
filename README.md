# CPS Specifications in Iris

## Status

The research goals in [`proposal.md`](proposal.md) are complete, including the
optional connection to logically atomic specifications. The development covers
the CPS specification object and its surface language, proof-mode support,
algebra and program rules, sequential HeapLang examples, and logically atomic
implementations and clients.

The goal-by-goal evidence, reproducibility audit, and frozen project boundary
are recorded in [`COMPLETION.md`](COMPLETION.md).

## Core idea

A specification is an Iris proposition transformer in continuation-passing
style:

```coq
Record spec := Spec {
  spec_predicate :> (val Λ → iProp Σ) → iProp Σ
}.

Definition has_spec
    (st : stuckness) (E : coPset)
    (e : expr Λ) (S : spec) : iProp Σ :=
  ∀ Φ, S Φ -∗ WP e @ st; E {{ Φ }}.
```

`require P S` supplies a resource to the rest of a specification, while
`ensure Q` turns the promised postcondition into the client's continuation.
`spec_exists` packages dependent families, so a witness selected before a
requirement remains available in later requirements and postconditions. The
ordinary Iris triple is recovered exactly by
`has_spec_require_ensure_iff`:

```coq
has_spec st E e (require P (ensure Q))
  ⊣⊢
(P -∗ WP e @ st; E {{ Q }}).
```

## Theory modules

| Area | Modules | Main entry points |
| --- | --- | --- |
| CPS foundation | [`spec_core.v`](theories/spec_core.v), [`spec_family.v`](theories/spec_family.v) | `spec`, `has_spec`, `require`, `ensure`, `spec_exists` |
| Structure and branching | [`spec_structural.v`](theories/spec_structural.v), [`spec_branch.v`](theories/spec_branch.v) | structural equivalences, dependent requirements, `spec_if` |
| Order and monotonicity | [`spec_refinement.v`](theories/spec_refinement.v), [`spec_monotone.v`](theories/spec_monotone.v) | `spec_refines`, `has_spec_refines`, `SpecMono` |
| Composition and standard rules | [`spec_bind.v`](theories/spec_bind.v), [`spec_algebra.v`](theories/spec_algebra.v), [`spec_frame.v`](theories/spec_frame.v), [`spec_pure.v`](theories/spec_pure.v) | bind, return and algebra laws, frame, pure execution |
| Surface language and proof mode | [`spec_dsl.v`](theories/spec_dsl.v), [`spec_judgment.v`](theories/spec_judgment.v), [`spec_proofmode.v`](theories/spec_proofmode.v), [`spec_tactics.v`](theories/spec_tactics.v) | `SPEC ... END`, `JUDGMENT ... END`, `iApplySpec` |
| Logically atomic connection | [`spec_atomic.v`](theories/spec_atomic.v), [`spec_atomic_bind.v`](theories/spec_atomic_bind.v) | `spec_atomic`, exact atomic-WP embedding, mask refinement, atomic suffix refinement |

## Surface language

The custom entries expose dependent requirements, postconditions, and branches
without changing the underlying semantics:

```coq
Definition heap_read_or_write_spec c l new : spec :=
  SPEC
    require b : bool, ⌜c = #b⌝;
    require old : val, l ↦ old;
    if b then
      ensure r, ⌜r = #()⌝ ∗ l ↦ new
    else
      ensure r, ⌜r = old⌝ ∗ l ↦ old
  END.
```

`JUDGMENT ... END` provides both general `has_spec` and Hoare-style notation.
The `iApplySpec` tactic applies a specification judgment through Iris proof-mode
instances, exposing dependent witnesses and requirements without making the
continuation `Φ` part of the client proof.

## Logically atomic specifications

`spec_atomic` reifies Iris `atomic_wp` as a CPS specification, and
`has_spec_atomic_iff` proves the exact embedding. The extension then establishes
continuation monotonicity and mask refinement before using the object in:

- a primitive atomic `FAA` judgment;
- a retrying CAS-loop implementation of FAA;
- a shared-invariant parallel client and an exact counted result;
- a general rule that moves an ordinary post-linearization suffix into an
  atomic private postcondition;
- a private receipt example; and
- a fresh-location example whose non-empty private telescope
  `TP := [tele p : loc]` returns `#p` and transfers `p ↦ #n` to the client.

These results concern Iris partial correctness and logical atomicity. Claims
about termination, lock-freedom, or wait-freedom are outside the certified
scope.

## Examples

| Example | Representative result |
| --- | --- |
| Load and store | [`heap_load_example.v`](theories/heap_load_example.v), [`heap_store_example.v`](theories/heap_store_example.v) |
| Sequential composition and refinement | [`heap_load_store_example.v`](theories/heap_load_store_example.v), [`heap_increment_example.v`](theories/heap_increment_example.v) |
| Surface syntax and branching | [`heap_increment_surface_example.v`](theories/heap_increment_surface_example.v), [`heap_read_or_write_surface_example.v`](theories/heap_read_or_write_surface_example.v) |
| Primitive and CAS-loop FAA | [`heap_faa_atomic_example.v`](theories/heap_faa_atomic_example.v), [`heap_cas_faa_atomic_example.v`](theories/heap_cas_faa_atomic_example.v) |
| Shared parallel clients | [`heap_cas_faa_shared_client.v`](theories/heap_cas_faa_shared_client.v), [`heap_cas_faa_counted_client.v`](theories/heap_cas_faa_counted_client.v) |
| Private postcondition and private witness | [`heap_cas_faa_private_post_example.v`](theories/heap_cas_faa_private_post_example.v), [`heap_cas_faa_private_witness_example.v`](theories/heap_cas_faa_private_witness_example.v) |

## Reproducible build

The checked-in opam metadata fixes Rocq 9.0.0 and
`coq-iris.dev.2025-07-17.3.adf6beba`; `spec-in-iris.opam.locked` also fixes the
transitive dependency graph.

Create a repository-local switch and install the locked dependencies:

```sh
opam switch create . ocaml-base-compiler.4.14.2 --no-install
opam repository add --switch=. coq-released https://coq.inria.fr/opam/released
opam repository add --switch=. iris-dev https://gitlab.mpi-sws.org/iris/opam.git
opam exec --switch=. -- make builddep
```

Build with the tools from that switch:

```sh
opam exec --switch=. -- make
```

For the clean certification build and soundness audit, see
[`COMPLETION.md`](COMPLETION.md#reproduction-and-audit). The hand-written
`Makefile` generates `_CoqProject` and `Makefile.coq`; both are ignored build
artifacts.

## Completion record

See [`COMPLETION.md`](COMPLETION.md). It maps every required and optional
proposal goal to checked artifacts and fixes the termination decision for this
research scope.
