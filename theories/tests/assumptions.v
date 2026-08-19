(** Central assumption audit.

Expected output: 15 occurrences of [Closed under the global context]. *)
From spec_in_iris.spec Require Import atomic notation.
From spec_in_iris.examples Require Import
  increment read_or_write faa faa_clients faa_receipt.
From spec_in_iris.tests Require Import dsl proofmode.
From spec_in_iris.prelude Require Import options.

Print Assumptions programmed_dsl_expands.
Print Assumptions hoare_judgment_iff.
Print Assumptions iApplySpec_dependent_judgment_smoke.
Print Assumptions has_spec_consequence.
Print Assumptions has_spec_bind_ctx.
Print Assumptions spec_bind_ret_l.
Print Assumptions spec_bind_ret_r.
Print Assumptions spec_bind_assoc.
Print Assumptions wp_pure_via_spec.
Print Assumptions heap_increment_surface_judgment.
Print Assumptions has_spec_atomic.
Print Assumptions spec_atomic_mask_mono.
Print Assumptions spec_bind_atomic_suffix_refines.
Print Assumptions wp_heap_cas_faa_counted_client.
Print Assumptions heap_cas_faa_alloc_receipt_judgment.
