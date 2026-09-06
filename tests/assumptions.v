(** Kernel-assumption snapshots for the public API and representative examples. *)
From spec_in_iris Require Import atomic has_spec persistent spec texan.
From spec_in_iris.examples Require Import faa read_or_write sequential_client.
From spec_in_iris.tests Require Import proofmode persistent sequential_client.
From spec_in_iris.prelude Require Import options.

Print Assumptions spec_bind_assoc.
Print Assumptions has_spec_require_ensure.
Print Assumptions has_spec_bind_ctx.
Print Assumptions spec_bind_atomic_suffix_refines.
Print Assumptions iApplySpec_dependent_smoke.
Print Assumptions read_or_write_correct.
Print Assumptions cas_faa_correct.
Print Assumptions cas_faa_receipt_correct.
Print Assumptions persistent_has_spec_require_ensure.
Print Assumptions texan_triple_to_persistent_has_spec_require_ensure.
Print Assumptions persistent_has_spec_require_ensure_texan.
Print Assumptions iApplySpec_persistent_require_ensure_smoke.
Print Assumptions iApplySpec_texan_smoke.
Print Assumptions persistent_has_spec_exists.
Print Assumptions texan_triple_family_to_persistent_has_spec_exists_require_ensure.
Print Assumptions persistent_has_spec_exists_require_ensure_texan_family.
Print Assumptions spec_in_iris.tests.persistent.persistent_dependent_reuse_smoke.
Print Assumptions
  spec_in_iris.examples.sequential_client.call_twice_correct.
Print Assumptions
  spec_in_iris.examples.sequential_client.call_twice_from_texan.
Print Assumptions
  spec_in_iris.examples.sequential_client.heap_counter_step_correct.
Print Assumptions
  spec_in_iris.tests.sequential_client.call_twice_allocated_smoke.
