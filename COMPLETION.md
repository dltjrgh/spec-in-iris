# Project Completion Record

Theory baseline: `a427a466fa26aaa85a9744131e4ca573dfdf44fd`

Completion record: the commit that adds this file with subject
`docs(project): certify completion of required and atomic goals`. Its SHA is
recoverable without a self-referential placeholder by running:

```sh
git log --diff-filter=A -1 --format=%H -- COMPLETION.md
```

Certified environment:

- Rocq: 9.0.0
- OCaml: 4.14.2
- Iris: `dev.2025-07-17.3.adf6beba`
- Locked dependencies: [`spec-in-iris.opam.locked`](spec-in-iris.opam.locked)

The baseline is the final theory commit. The completion-record commit adds only
this file and the README update; it does not add or change a theory definition,
semantic theorem, tactic, or example.

## Required goals

The goal text in the first column is copied from the `Goals` section of
[`proposal.md`](proposal.md).

| Proposal goal | Status | Primary artifact | Evidence |
| --- | --- | --- | --- |
| Define specifications (see above). | Complete | [`theories/spec_core.v`](theories/spec_core.v), [`theories/spec_family.v`](theories/spec_family.v) | `spec`, `has_spec`, `ensure`, `require`, `spec_exists`, `has_spec_require_ensure_iff`, `has_spec_dependent_require_ensure_iff` |
| Define `{ ... } ... { ... }`-style specifications and associated syntactic sugar. | Complete | [`theories/spec_judgment.v`](theories/spec_judgment.v) | `general_judgment_surface`, `hoare_judgment_surface`, `hoare_judgment_is_dsl`, `hoare_judgment_iff`, `dependent_judgment_surface`, `dependent_judgment_iff`, `JUDGMENT ... END` |
| Define tactics to apply `has_spec` assumptions (ideally without ever seeing the Φ). | Complete | [`theories/spec_proofmode.v`](theories/spec_proofmode.v), [`theories/spec_tactics.v`](theories/spec_tactics.v) | `into_forall_has_spec_exists`, `into_wand_has_spec_require`, `from_assumption_has_spec_ensure`, `iApplySpec`, `iApplySpec_hoare_judgment_smoke`, `iApplySpec_dependent_judgment_smoke` |
| Reformulate basic Iris proof-rules in the new language of specifications. | Complete | [`theories/spec_refinement.v`](theories/spec_refinement.v), [`theories/spec_bind.v`](theories/spec_bind.v), [`theories/spec_algebra.v`](theories/spec_algebra.v), [`theories/spec_frame.v`](theories/spec_frame.v), [`theories/spec_pure.v`](theories/spec_pure.v) | `spec_refines`, `has_spec_refines`, `has_spec_require_ensure_consequence`, `has_spec_bind_ctx`, `spec_ret`, `spec_bind_ret_l_equiv`, `spec_bind_ret_r_equiv`, `spec_bind_assoc_equiv`, `has_spec_of_val_ret`, `has_spec_frame`, `has_spec_pure_exec` |
| Define a domain-specific language for writing specifications. | Complete | [`theories/spec_dsl.v`](theories/spec_dsl.v), [`theories/spec_branch.v`](theories/spec_branch.v) | `SPEC ... END`, dependent and ordinary `require`, `ensure`, `spec_if`, `has_spec_programmed_dsl_iff`, `programmed_dsl_mono_smoke` |
| Apply this theory to various small examples. | Complete | [`theories/heap_load_example.v`](theories/heap_load_example.v), [`theories/heap_store_example.v`](theories/heap_store_example.v), [`theories/heap_load_store_example.v`](theories/heap_load_store_example.v), [`theories/heap_increment_example.v`](theories/heap_increment_example.v), and the surface examples | `has_spec_heap_load`, `has_spec_heap_store`, `has_spec_heap_writeback`, `heap_increment_composed_refines`, `has_spec_heap_increment`, `heap_increment_surface_judgment`, `heap_read_or_write_surface_judgment` |

The required development also includes explicit continuation monotonicity
(`SpecMono`), structural laws for `require` and `ensure`, specification
equivalence, frame preservation, value/return rules, composition through
language contexts, and pure-execution transport.

## Optional goal

| Proposal goal | Status | Primary artifact | Evidence |
| --- | --- | --- | --- |
| Connect the theory to logically atomic specifications. | Complete | [`theories/spec_atomic.v`](theories/spec_atomic.v), [`theories/spec_atomic_bind.v`](theories/spec_atomic_bind.v), and the atomic HeapLang examples | `spec_atomic`, `has_spec_atomic_iff`, `spec_atomic_spec_mono`, `spec_atomic_mask_refines`, `spec_bind_atomic_suffix_refines`, `heap_faa_atomic_judgment`, `heap_cas_faa_atomic_judgment`, `wp_heap_cas_faa_parallel_client`, `wp_heap_cas_faa_counted_client`, `heap_cas_faa_receipt_judgment`, `heap_cas_faa_alloc_receipt_judgment` |

The mechanically checked evidence follows this progression:

1. [`spec_atomic.v`](theories/spec_atomic.v) reifies Iris `atomic_wp` as
   `spec_atomic`; `has_spec_atomic_iff` is the exact embedding.
2. `spec_atomic_spec_mono`, `spec_atomic_mask_refines`, and
   `has_spec_atomic_mask_weaken` establish continuation and mask laws.
3. [`heap_faa_atomic_example.v`](theories/heap_faa_atomic_example.v) proves
   `heap_faa_atomic_judgment` for primitive FAA.
4. [`heap_cas_faa_atomic_example.v`](theories/heap_cas_faa_atomic_example.v)
   proves `heap_cas_faa_atomic_judgment_empty` for the retrying CAS loop and
   obtains `heap_cas_faa_atomic_judgment` by mask refinement.
5. [`heap_cas_faa_shared_client.v`](theories/heap_cas_faa_shared_client.v) and
   [`heap_cas_faa_counted_client.v`](theories/heap_cas_faa_counted_client.v)
   prove a shared-invariant parallel client and the exact final result
   `x + 2`, respectively.
6. [`spec_atomic_bind.v`](theories/spec_atomic_bind.v) proves the reusable
   `spec_bind_atomic_suffix_refines` and `has_spec_atomic_suffix_ctx` rules for
   moving an ordinary post-linearization suffix into a private atomic
   postcondition.
7. [`heap_cas_faa_private_post_example.v`](theories/heap_cas_faa_private_post_example.v)
   applies that rule in `heap_cas_faa_receipt_spec_via_bind_refines` and proves
   `heap_cas_faa_receipt_judgment` and its ordinary client.
8. [`heap_cas_faa_private_witness_example.v`](theories/heap_cas_faa_private_witness_example.v)
   uses the non-empty private telescope `TP := [tele p : loc]`. The suffix
   allocates a fresh `p`; `heap_cas_faa_alloc_receipt_bind_refines` transfers
   its existential witness into the target atomic specification, whose private
   postcondition is `Some (p ↦ #n)` and whose result is `#p`.
   `heap_cas_faa_alloc_receipt_judgment`,
   `wp_heap_cas_faa_alloc_receipt_client`, and
   `heap_cas_faa_alloc_receipt_spec_mono` check the judgment, ordinary client,
   and monotonicity.

This is more than a one-step embedding: it checks the path from the CPS atomic
object through a physical primitive, a retrying logically atomic
implementation, shared concurrent clients, exact functional results, private
postconditions, and a post-linearization private witness.

## Reproduction and audit

Verified on 2026-08-14 (UTC), starting from theory baseline
`a427a466fa26aaa85a9744131e4ca573dfdf44fd`.

### Installed versions

```sh
opam exec --switch=. -- rocq --version
opam list --switch=. --installed --columns=name,version coq coq-iris
```

Result: Rocq/coq 9.0.0, OCaml 4.14.2, and
`coq-iris.dev.2025-07-17.3.adf6beba`.

### Proof-placeholder audit

```sh
git grep -nE '\b(Admitted|admit)\b' -- theories
```

Result: no matches.

An additional search for `Abort`, `Admitted`, `admit`, `admit_no_check`, and
`give_up` in `theories/` also returned no matches.

### Project-defined global-assumption audit

```sh
git grep -nE '^[[:space:]]*(Axiom|Parameter)[[:space:]]' -- theories
```

Result: no matches. Section contexts and Iris type-class parameters remain
explicit theorem parameters; they are not project-level unproved declarations.
The `Print Assumptions` commands embedded in the development reported either
`Closed under the global context` or only the declared section/type-class
variables. No project-defined global axiom was reported. This audit does not
claim to remove the standard logical foundations of Rocq or Iris.

### Clean locked build

```sh
opam exec --switch=. -- make clean
opam exec --switch=. -- make
```

Result: both commands succeeded. The second command rebuilt every `.v` file,
including all embedded `Print Assumptions` checks, and exited with status 0.

## Certified scope

The completed scope is:

- CPS specification objects and `has_spec`;
- dependent specifications;
- refinement, equivalence, monotonicity, and algebra;
- the surface DSL, judgment notation, proof-mode instances, and `iApplySpec`;
- standard WP rules for consequence, bind, return, frame, and pure execution;
- sequential HeapLang examples and branching;
- the exact logically atomic embedding;
- mask and postcondition laws;
- primitive FAA and the CAS-loop FAA implementation;
- shared concurrent clients and an exact parallel result; and
- private postconditions and private telescope witnesses.

The following are intentionally outside the termination boundary:

- total correctness and termination;
- lock-freedom or wait-freedom;
- arbitrary-size parallel-client generalization;
- examples for every possible `TA`/`TB`/`TP` combination;
- a fully general private-witness refinement theorem;
- completeness of custom automation; and
- a production-quality packaged library release.

These are possible extension projects, not incomplete goals of
[`proposal.md`](proposal.md).

## Termination decision

All goals in [`proposal.md`](proposal.md), including the optional logically
atomic specifications goal, are complete.

At certification time:

- every required goal is `Complete`;
- the optional logically atomic goal is `Complete`;
- the clean build succeeds;
- no project proof placeholder or project-defined global axiom is present; and
- this completion record exists in the repository.

The research scope is therefore frozen at the theory baseline. No additional
specification constructor, proof rule, tactic, semantic theorem, or example is
part of this completion stage, and no further research stage is planned for
this project.
