From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris Require Import
  spec_core
  spec_dsl
  spec_judgment
  spec_tactics
  heap_load_example
  heap_store_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.

Local Open Scope bi_scope.

Section heap_read_or_write_surface_example.
  Context `{!heapGS Σ}.

  Definition heap_read_or_write
      (c : val)
      (l : loc)
      (new : val) : expr :=
    if: c then
      #l <- new
    else
      ! #l.

  Definition heap_read_or_write_spec
      (c : val)
      (l : loc)
      (new : val) : @spec heap_lang Σ :=
    SPEC
      require b : bool, ⌜c = #b⌝;
      require old : val, l ↦ old;
      if b then
        ensure r,
          ⌜r = #()⌝ ∗
          l ↦ new
      else
        ensure r,
          ⌜r = old⌝ ∗
          l ↦ old
    END.

  Lemma heap_read_or_write_surface_judgment
      (st : stuckness)
      (E : coPset)
      (c : val)
      (l : loc)
      (new : val) :
    ⊢ JUDGMENT
         heap_read_or_write c l new @ st; E satisfies
           use (heap_read_or_write_spec c l new)
       END.
  Proof.
    rewrite /heap_read_or_write_spec.
    rewrite spec_structural.has_spec_dependent_require_iff.
    iIntros (b) "%Hc".
    subst c.

    rewrite spec_structural.has_spec_dependent_require_iff.
    iIntros (old) "Hl".
    destruct b.

    - rewrite /spec_branch.spec_if /= spec_structural.has_spec_ensure_iff.
      rewrite /heap_read_or_write.
      wp_if_true.
      iApplySpec
        (has_spec_heap_store st E l new $! old with "Hl").

    - rewrite /spec_branch.spec_if /= spec_structural.has_spec_ensure_iff.
      rewrite /heap_read_or_write.
      wp_if_false.
      iApplySpec
        (has_spec_heap_load
           st E l (DfracOwn 1) $! old with "Hl").
  Qed.

  Lemma wp_heap_read_or_write_surface_client
      (st : stuckness)
      (E : coPset)
      (b : bool)
      (l : loc)
      (old new : val) :
    l ↦ old
      ⊢
    WP heap_read_or_write #b l new @ st; E
      {{ r,
         if b then
           ⌜r = #()⌝ ∗ l ↦ new
         else
           ⌜r = old⌝ ∗ l ↦ old }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (heap_read_or_write_surface_judgment
         st E (#b) l new $! b with "[]")
      as "Hspec"; first done.

    destruct b.
    - iApplySpec ("Hspec" $! old with "Hl").
    - iApplySpec ("Hspec" $! old with "Hl").
  Qed.
End heap_read_or_write_surface_example.

Print Assumptions heap_read_or_write_surface_judgment.
Print Assumptions wp_heap_read_or_write_surface_client.
