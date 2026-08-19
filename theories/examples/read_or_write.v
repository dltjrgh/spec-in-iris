(** A conditional HeapLang client exercising specification branching. *)
From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris.examples Require Import increment.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec.notation.


Section read_or_write.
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
      (new : val) : spec heap_lang Σ :=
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
      (s : stuckness)
      (E : coPset)
      (c : val)
      (l : loc)
      (new : val) :
    ⊢ JUDGMENT
         heap_read_or_write c l new @ s; E satisfies
           use (heap_read_or_write_spec c l new)
       END.
  Proof.
    rewrite /heap_read_or_write_spec.
    rewrite has_spec_exists_require.
    iIntros (b) "%Hc".
    subst c.

    rewrite has_spec_exists_require.
    iIntros (old) "Hl".
    destruct b.

    - rewrite /spec_if /= has_spec_ensure.
      rewrite /heap_read_or_write.
      wp_if_true.
      iApplySpec
        (has_spec_heap_store s E l new $! old with "Hl").

    - rewrite /spec_if /= has_spec_ensure.
      rewrite /heap_read_or_write.
      wp_if_false.
      iApplySpec
        (has_spec_heap_load
           s E l (DfracOwn 1) $! old with "Hl").
  Qed.

  Lemma wp_heap_read_or_write
      (s : stuckness)
      (E : coPset)
      (b : bool)
      (l : loc)
      (old new : val) :
    l ↦ old
      ⊢
    WP heap_read_or_write #b l new @ s; E
      {{ r,
         if b then
           ⌜r = #()⌝ ∗ l ↦ new
         else
           ⌜r = old⌝ ∗ l ↦ old }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (heap_read_or_write_surface_judgment
         s E (#b) l new $! b with "[]")
      as "Hspec"; first done.

    iSpecialize ("Hspec" $! old with "Hl").
    iDestruct (has_spec_if with "Hspec") as "Hspec".
    destruct b; iDestruct (has_spec_ensure with "Hspec") as "Hspec";
      iExact "Hspec".
  Qed.
End read_or_write.

Print Assumptions heap_read_or_write_surface_judgment.
Print Assumptions wp_heap_read_or_write.
