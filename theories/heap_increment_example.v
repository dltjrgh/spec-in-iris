From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris Require Import
  spec_core
  spec_family
  spec_monotone
  spec_refinement
  spec_proofmode
  spec_bind
  spec_algebra
  spec_frame
  spec_pure
  heap_load_example
  heap_store_example.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section heap_increment_example.
  Context `{!heapGS Σ}.

  Definition heap_add_one_spec
      (l : loc)
      (w : val) : @spec heap_lang Σ :=
    spec_exists
      (λ n : Z,
         require (⌜w = #n⌝)
           (spec_frame
              (l ↦ #n)
              (spec_ret #(n + 1)))).

  Lemma has_spec_heap_add_one
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (w : val) :
    ⊢ has_spec st E
         (w + #1)
         (heap_add_one_spec l w).
  Proof.
    rewrite /heap_add_one_spec has_spec_exists_iff.
    iIntros (n).

    rewrite spec_structural.has_spec_require_iff.
    iIntros "%Hw".
    subst w.

    iApply has_spec_frame.

    iStopProof.
    eapply has_spec_pure_to_val.
    - typeclasses eauto.
    - done.
  Qed.

  Definition heap_increment_rhs
      (l : loc) : expr :=
    ! #l + #1.

  Definition heap_increment
      (l : loc) : expr :=
    #l <- heap_increment_rhs l.

  Definition heap_increment_rhs_spec
      (l : loc) : @spec heap_lang Σ :=
    spec_bind
      (heap_load_spec l (DfracOwn 1))
      (λ w, heap_add_one_spec l w).

  Lemma has_spec_heap_increment_rhs
      (st : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec st E
         (heap_increment_rhs l)
         (heap_increment_rhs_spec l).
  Proof.
    rewrite /heap_increment_rhs /heap_increment_rhs_spec.

    change
      (⊢ has_spec st E
           (fill [BinOpLCtx PlusOp #1] (! #l))
           (spec_bind
              (heap_load_spec l (DfracOwn 1))
              (λ w, heap_add_one_spec l w))).

    iApply
      (has_spec_bind_ctx
         (fill [BinOpLCtx PlusOp #1])
         st E (! #l)
         (heap_load_spec l (DfracOwn 1))
         (λ w, heap_add_one_spec l w)).

    - iApply has_spec_heap_load.

    - iIntros (w).
      iApply has_spec_heap_add_one.
  Qed.

  Definition heap_increment_composed_spec
      (l : loc) : @spec heap_lang Σ :=
    spec_bind
      (heap_increment_rhs_spec l)
      (λ w, heap_store_spec l w).

  Lemma has_spec_heap_increment_composed
      (st : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec st E
         (heap_increment l)
         (heap_increment_composed_spec l).
  Proof.
    rewrite /heap_increment /heap_increment_composed_spec.

    change
      (⊢ has_spec st E
           (fill [StoreRCtx #l]
             (heap_increment_rhs l))
           (spec_bind
              (heap_increment_rhs_spec l)
              (λ w, heap_store_spec l w))).

    iApply
      (has_spec_bind_ctx
         (fill [StoreRCtx #l])
         st E
         (heap_increment_rhs l)
         (heap_increment_rhs_spec l)
         (λ w, heap_store_spec l w)).

    - iApply has_spec_heap_increment_rhs.

    - iIntros (w).
      iApply has_spec_heap_store.
  Qed.

  Definition heap_increment_spec
      (l : loc) : @spec heap_lang Σ :=
    spec_exists
      (λ n : Z,
         require (l ↦ #n)
           (ensure
              (λ r,
                 ⌜r = #()⌝ ∗
                 l ↦ #(n + 1)))).

  Lemma heap_increment_composed_refines
      (l : loc) :
    spec_refines
      (heap_increment_composed_spec l)
      (heap_increment_spec l).
  Proof.
    intros Φ.
    rewrite
      /heap_increment_composed_spec
      /heap_increment_rhs_spec
      /heap_increment_spec
      /heap_add_one_spec
      /spec_bind
      /heap_load_spec
      /heap_store_spec
      /spec_exists
      /require
      /ensure
      /spec_frame
      /spec_ret /=.

    iIntros "Hpublic".
    iDestruct "Hpublic" as (n) "[Hl HΦ]".

    iExists (#n).
    iSplitL "Hl"; first done.

    iIntros (w) "[%Hw Hl]".
    subst w.

    iExists n.
    iSplit; first done.

    iSplitL "Hl"; first done.
    iIntros "Hl".

    iExists (#n).
    iSplitL "Hl"; first done.

    iIntros (r) "Hr".
    iApply ("HΦ" $! r).
    iExact "Hr".
  Qed.

  Lemma has_spec_heap_increment
      (st : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec st E
         (heap_increment l)
         (heap_increment_spec l).
  Proof.
    iPoseProof
      (has_spec_heap_increment_composed st E l)
      as "Hcomposed".

    iApply (has_spec_refines with "Hcomposed").
    apply heap_increment_composed_refines.
  Qed.

  Lemma wp_heap_increment_via_has_spec
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (n : Z) :
    l ↦ #n
      ⊢
    WP heap_increment l @ st; E
      {{ r,
         ⌜r = #()⌝ ∗
         l ↦ #(n + 1) }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_increment st E l)
      as "-#Hinc".

    iSpecialize ("Hinc" $! n).
    iSpecialize ("Hinc" with "Hl").
    iExact "Hinc".
  Qed.

  Lemma heap_increment_composed_spec_mono_smoke
      (l : loc) :
    SpecMono
      (heap_increment_composed_spec l).
  Proof.
    unfold
      heap_increment_composed_spec,
      heap_increment_rhs_spec,
      heap_add_one_spec,
      heap_load_spec,
      heap_store_spec.
    typeclasses eauto.
  Qed.

End heap_increment_example.
