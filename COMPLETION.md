# Project Completion Record

Theory baseline: `a427a466fa26aaa85a9744131e4ca573dfdf44fd`

Record status: the main record below is frozen at completion commit `933f497`.
Its paths and names describe theory baseline `a427a46`; use the README and the
post-baseline appendix for the maintained layout.

Baseline tree: [a427a466fa26aaa85a9744131e4ca573dfdf44fd](https://github.com/dltjrgh/spec-in-iris/tree/a427a466fa26aaa85a9744131e4ca573dfdf44fd)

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
- Locked dependencies: `spec-in-iris.opam.locked` at the baseline (removed during
  post-baseline maintenance; see the appendix)

The baseline is the final theory commit. The completion-record commit adds only
this file and the README update; it does not add or change a theory definition,
semantic theorem, tactic, or example.

## Required goals

The goal text in the first column is copied from the `Goals` section of
`proposal.md`.

| Proposal goal | Status | Primary artifact | Evidence |
| --- | --- | --- | --- |
| Define specifications (see above). | Complete | `theories/spec_core.v`, `theories/spec_family.v` | `spec`, `has_spec`, `ensure`, `require`, `spec_exists`, `has_spec_require_ensure_iff`, `has_spec_dependent_require_ensure_iff` |
| Define `{ ... } ... { ... }`-style specifications and associated syntactic sugar. | Complete | `theories/spec_judgment.v` | `general_judgment_surface`, `hoare_judgment_surface`, `hoare_judgment_is_dsl`, `hoare_judgment_iff`, `dependent_judgment_surface`, `dependent_judgment_iff`, `JUDGMENT ... END` |
| Define tactics to apply `has_spec` assumptions (ideally without ever seeing the Φ). | Complete | `theories/spec_proofmode.v`, `theories/spec_tactics.v` | `into_forall_has_spec_exists`, `into_wand_has_spec_require`, `from_assumption_has_spec_ensure`, `iApplySpec`, `iApplySpec_hoare_judgment_smoke`, `iApplySpec_dependent_judgment_smoke` |
| Reformulate basic Iris proof-rules in the new language of specifications. | Complete | `theories/spec_refinement.v`, `theories/spec_bind.v`, `theories/spec_algebra.v`, `theories/spec_frame.v`, `theories/spec_pure.v` | `spec_refines`, `has_spec_refines`, `has_spec_require_ensure_consequence`, `has_spec_bind_ctx`, `spec_ret`, `spec_bind_ret_l_equiv`, `spec_bind_ret_r_equiv`, `spec_bind_assoc_equiv`, `has_spec_of_val_ret`, `has_spec_frame`, `has_spec_pure_exec` |
| Define a domain-specific language for writing specifications. | Complete | `theories/spec_dsl.v`, `theories/spec_branch.v` | `SPEC ... END`, dependent and ordinary `require`, `ensure`, `spec_if`, `has_spec_programmed_dsl_iff`, `programmed_dsl_mono_smoke` |
| Apply this theory to various small examples. | Complete | `theories/heap_load_example.v`, `theories/heap_store_example.v`, `theories/heap_load_store_example.v`, `theories/heap_increment_example.v`, and the surface examples | `has_spec_heap_load`, `has_spec_heap_store`, `has_spec_heap_writeback`, `heap_increment_composed_refines`, `has_spec_heap_increment`, `heap_increment_surface_judgment`, `heap_read_or_write_surface_judgment` |

The required development also includes explicit continuation monotonicity
(`SpecMono`), structural laws for `require` and `ensure`, specification
equivalence, frame preservation, value/return rules, composition through
language contexts, and pure-execution transport.

## Optional goal

| Proposal goal | Status | Primary artifact | Evidence |
| --- | --- | --- | --- |
| Connect the theory to logically atomic specifications. | Complete | `theories/spec_atomic.v`, `theories/spec_atomic_bind.v`, and the atomic HeapLang examples | `spec_atomic`, `has_spec_atomic_iff`, `spec_atomic_spec_mono`, `spec_atomic_mask_refines`, `spec_bind_atomic_suffix_refines`, `heap_faa_atomic_judgment`, `heap_cas_faa_atomic_judgment`, `wp_heap_cas_faa_parallel_client`, `wp_heap_cas_faa_counted_client`, `heap_cas_faa_receipt_judgment`, `heap_cas_faa_alloc_receipt_judgment` |

The mechanically checked evidence follows this progression:

1. `spec_atomic.v` reifies Iris `atomic_wp` as
   `spec_atomic`; `has_spec_atomic_iff` is the exact embedding.
2. `spec_atomic_spec_mono`, `spec_atomic_mask_refines`, and
   `has_spec_atomic_mask_weaken` establish continuation and mask laws.
3. `heap_faa_atomic_example.v` proves
   `heap_faa_atomic_judgment` for primitive FAA.
4. `heap_cas_faa_atomic_example.v`
   proves `heap_cas_faa_atomic_judgment_empty` for the retrying CAS loop and
   obtains `heap_cas_faa_atomic_judgment` by mask refinement.
5. `heap_cas_faa_shared_client.v` and
   `heap_cas_faa_counted_client.v`
   prove a shared-invariant parallel client and the exact final result
   `x + 2`, respectively.
6. `spec_atomic_bind.v` proves the reusable
   `spec_bind_atomic_suffix_refines` and `has_spec_atomic_suffix_ctx` rules for
   moving an ordinary post-linearization suffix into a private atomic
   postcondition.
7. `heap_cas_faa_private_post_example.v`
   applies that rule in `heap_cas_faa_receipt_spec_via_bind_refines` and proves
   `heap_cas_faa_receipt_judgment` and its ordinary client.
8. `heap_cas_faa_private_witness_example.v`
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
`proposal.md`.

## Termination decision

All goals in `proposal.md`, including the optional logically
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

## Post-baseline maintenance (2026-08-19)

### Frozen scope

The frozen part of this record certifies the research content at theory
baseline `a427a466fa26aaa85a9744131e4ca573dfdf44fd` and completion commit
`933f4975e807b61102ec50628558d75bcb5211a3`. Later commits do not expand the
research boundary. They repair packaging metadata, reorganize files, adopt
Iris naming and type-class conventions, centralize tests, and update
documentation while preserving the proved statements.

### Packaging disclosure

The baseline opam metadata omitted the direct `coq-iris-heap-lang` dependency.
A fresh switch therefore could not reproduce the baseline build from that
metadata alone, even though the certification build succeeded in an already
provisioned switch. Commit `1cbd694` corrected the package metadata by adding
the exact HeapLang dependency and renaming the package to
`rocq-spec-in-iris`. The baseline proof audit remains valid because every
recorded theorem was compiled and checked in the installed certified switch;
the correction repairs fresh-switch reproducibility rather than a proof.

The duplicate `spec-in-iris.opam.locked` dependency list was removed. Exact
package constraints now live in `rocq-spec-in-iris.opam`, while the Actris-style
builddep package keeps those constraints installed without modifying the
repository-local `_opam` switch during this maintenance.

### Baseline artifact mapping

| Baseline artifact | Maintained artifact |
| --- | --- |
| `theories/spec_core.v`, `theories/spec_family.v` | `theories/spec/spec.v`; the `has_spec` judgment and rules are in `theories/spec/rules.v` |
| `theories/spec_structural.v`, `theories/spec_branch.v` | `theories/spec/spec.v` and `theories/spec/rules.v` |
| `theories/spec_refinement.v`, `theories/spec_monotone.v` | `theories/spec/spec.v`, `theories/spec/rules.v`, and `theories/tests/proofmode.v` |
| `theories/spec_bind.v` | pure bind theory in `theories/spec/spec.v`; program rules in `theories/spec/rules.v` |
| `theories/spec_algebra.v` | algebra in `theories/spec/spec.v`; WP/value rules in `theories/spec/rules.v` |
| `theories/spec_frame.v` | frame theory in `theories/spec/spec.v`; frame rules in `theories/spec/rules.v` |
| `theories/spec_pure.v` | `theories/spec/rules.v` |
| `theories/spec_dsl.v`, `theories/spec_judgment.v` | syntax in `theories/spec/notation.v`; regressions in `theories/tests/dsl.v` |
| `theories/spec_proofmode.v`, `theories/spec_tactics.v` | `theories/spec/proofmode.v`; smoke tests in `theories/tests/proofmode.v` and `theories/tests/dsl.v` |
| `theories/spec_atomic.v`, `theories/spec_atomic_bind.v` | `theories/spec/atomic.v` |
| `theories/heap_load_example.v`, `theories/heap_store_example.v`, `theories/heap_increment_example.v`, `theories/heap_increment_surface_example.v` | `theories/examples/increment.v` |
| `theories/heap_load_store_example.v` | removed as a writeback rehearsal subsumed by `theories/examples/increment.v` |
| `theories/heap_read_or_write_surface_example.v` | `theories/examples/read_or_write.v` |
| `theories/heap_faa_atomic_example.v`, `theories/heap_cas_faa_atomic_example.v` | `theories/examples/faa.v` |
| `theories/heap_cas_faa_shared_client.v`, `theories/heap_cas_faa_counted_client.v` | `theories/examples/faa_clients.v` |
| `theories/heap_cas_faa_private_post_example.v`, `theories/heap_cas_faa_private_witness_example.v` | `theories/examples/faa_receipt.v` |

### Baseline evidence-name mapping

| Baseline evidence | Maintained evidence |
| --- | --- |
| `spec`, `has_spec`, `spec_exists` | same names in `spec/spec.v` and `spec/rules.v` |
| `ensure`, `require` | `spec_ensure`, `spec_require` |
| `has_spec_require_ensure_iff` | `has_spec_require_ensure` |
| `has_spec_dependent_require_ensure_iff` | `has_spec_exists_require_ensure` |
| `general_judgment_surface`, `hoare_judgment_surface`, `hoare_judgment_is_dsl`, `hoare_judgment_iff` | same names in `tests/dsl.v` |
| `dependent_judgment_surface`, `dependent_judgment_iff`, `JUDGMENT ... END` | definitions/tests in `tests/dsl.v`; notation in `spec/notation.v` |
| `into_forall_has_spec_exists`, `into_wand_has_spec_require`, `from_assumption_has_spec_ensure` | same names in `spec/proofmode.v` |
| `iApplySpec` | same tactic in `spec/proofmode.v` |
| `iApplySpec_hoare_judgment_smoke`, `iApplySpec_dependent_judgment_smoke` | same names in `tests/dsl.v` |
| `spec_refines` | same transparent definition, exposed through `SqSubsetEq` as `⊑` |
| `has_spec_refines` | `has_spec_mono` with a Proper instance |
| `has_spec_require_ensure_consequence` | `has_spec_consequence` |
| `has_spec_bind_ctx`, `spec_ret`, `has_spec_frame` | same names |
| `spec_bind_ret_l_equiv`, `spec_bind_ret_r_equiv`, `spec_bind_assoc_equiv` | `spec_bind_ret_l`, `spec_bind_ret_r`, `spec_bind_assoc`, stated with `≡` |
| `has_spec_of_val_ret` | `has_spec_of_val` |
| `has_spec_pure_exec` | `has_spec_pure`, with `PureExec` as a type-class argument |
| `SPEC ... END`, dependent and ordinary `require`, `ensure`, `spec_if` | syntax unchanged; constants are `spec_require`, `spec_ensure`, and `spec_if` |
| `has_spec_programmed_dsl_iff` | `has_spec_programmed_dsl` in `tests/dsl.v` |
| `programmed_dsl_mono_smoke` | same name in `tests/dsl.v` |
| `has_spec_heap_load`, `has_spec_heap_store` | same names in `examples/increment.v` |
| `has_spec_heap_writeback` | removed with the subsumed writeback rehearsal |
| `heap_increment_composed_refines`, `has_spec_heap_increment`, `heap_increment_surface_judgment` | same names in `examples/increment.v` |
| `heap_read_or_write_surface_judgment` | same name in `examples/read_or_write.v` |
| `spec_atomic`, `spec_atomic_spec_mono`, `spec_bind_atomic_suffix_refines` | same names in `spec/atomic.v` |
| `has_spec_atomic_iff` | `has_spec_atomic` |
| `spec_atomic_mask_refines` | `spec_atomic_mask_mono` |
| `has_spec_atomic_mask_weaken`, `has_spec_atomic_suffix_ctx` | same names |
| `heap_faa_atomic_judgment`, `heap_cas_faa_atomic_judgment_empty`, `heap_cas_faa_atomic_judgment` | same names in `examples/faa.v` |
| `heap_cas_faa_atomic_spec_unfold` | subsumed by `heap_faa_atomic_spec_unfold`, generalized over the expression |
| `wp_heap_cas_faa_parallel_client`, `wp_heap_cas_faa_counted_client` | same names in `examples/faa_clients.v` |
| `heap_cas_faa_receipt_spec_via_bind_refines`, `heap_cas_faa_receipt_judgment` | same names in `examples/faa_receipt.v` |
| `heap_cas_faa_alloc_receipt_bind_refines`, `heap_cas_faa_alloc_receipt_judgment`, `wp_heap_cas_faa_alloc_receipt_client` | same names in `examples/faa_receipt.v` |
| `heap_cas_faa_alloc_receipt_spec_mono` | replaced by general `spec_atomic_mono_smoke` in `tests/proofmode.v` |

### Re-audit

The maintained tree was re-audited on 2026-08-19 UTC with Rocq 9.0.0 and the
same Iris snapshot:

```sh
make clean && make -j4
touch theories/tests/assumptions.v
make theories/tests/assumptions.vo
make style
make validate
git grep -nE "(Admitted|admit|Abort|give_up)" -- theories
git grep -nE "^[[:space:]]*(Axiom|Parameter)[[:space:]]" -- theories
git grep -l "Print Assumptions" -- theories
opam lint rocq-spec-in-iris.opam
```

The clean build and style gate passed without warnings. The placeholder and
project-defined global-assumption searches returned no matches. The centralized
assumption module emitted the expected 15 closed-context results, and it is the
only file containing `Print Assumptions`. `make validate` checked all 14
compiled modules with `rocqchk` and reported `Axioms: <none>`. The opam lint
also passed.

Centralizing the audit and adding whole-development `rocqchk` validation makes
the maintained audit strictly stronger than the baseline arrangement of
scattered print commands.
