From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris Require Import heap_load_example heap_store_example.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section heap_load_store_example.
  Context `{!heapGS Σ}.

  Definition heap_writeback
      (l : loc) : expr :=
    #l <- ! #l.

  Definition heap_writeback_composed_spec
      (l : loc) : spec heap_lang Σ :=
    spec_bind
      (heap_load_spec l (DfracOwn 1))
      (λ v, heap_store_spec l v).

  Lemma has_spec_heap_writeback_composed
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec s E
         (heap_writeback l)
         (heap_writeback_composed_spec l).
  Proof.
    rewrite /heap_writeback /heap_writeback_composed_spec.

    change
      (⊢ has_spec s E
           (fill [StoreRCtx #l] (! #l))
           (spec_bind
              (heap_load_spec l (DfracOwn 1))
              (λ v, heap_store_spec l v))).

    iApply
      (has_spec_bind_ctx
         (fill [StoreRCtx #l])
         s E (! #l)
         (heap_load_spec l (DfracOwn 1))
         (λ v, heap_store_spec l v)).

    - iApply has_spec_heap_load.

    - iIntros (v).
      iApply has_spec_heap_store.
  Qed.

  Definition heap_writeback_spec
      (l : loc) : spec heap_lang Σ :=
    spec_exists
      (λ v : val,
         spec_require (l ↦ v)
           (spec_ensure
              (λ r,
                 ⌜r = #()⌝ ∗ l ↦ v))).

  Lemma heap_writeback_composed_refines
      (l : loc) :
    spec_refines
      (heap_writeback_composed_spec l)
      (heap_writeback_spec l).
  Proof.
    intros Φ.
    rewrite
      /heap_writeback_composed_spec
      /heap_writeback_spec
      /spec_bind
      /heap_load_spec
      /heap_store_spec
      /spec_exists
      /spec_require
      /spec_ensure /=.

    iIntros "Hpublic".
    iDestruct "Hpublic" as (v) "[Hl HΦ]".

    iExists v.
    iSplitL "Hl"; first done.

    iIntros (w) "[%Hw Hl]".
    subst w.

    iExists v.
    iSplitL "Hl"; first done.

    iIntros (r) "Hr".
    iApply ("HΦ" $! r).
    iExact "Hr".
  Qed.

  Lemma has_spec_heap_writeback
      (s : stuckness)
      (E : coPset)
      (l : loc) :
    ⊢ has_spec s E
         (heap_writeback l)
         (heap_writeback_spec l).
  Proof.
    iPoseProof
      (has_spec_heap_writeback_composed s E l)
      as "Hcomposed".

    iApply (has_spec_mono with "Hcomposed").
    apply heap_writeback_composed_refines.
  Qed.

  Lemma wp_heap_writeback
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (v : val) :
    l ↦ v
      ⊢
    WP heap_writeback l @ s; E
      {{ r,
         ⌜r = #()⌝ ∗ l ↦ v }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_writeback s E l)
      as "-#Hwriteback".

    iSpecialize ("Hwriteback" $! v).
    iSpecialize ("Hwriteback" with "Hl").
    iExact "Hwriteback".
  Qed.

  Lemma heap_writeback_composed_spec_mono_smoke
      (l : loc) :
    SpecMono
      (heap_writeback_composed_spec l).
  Proof.
    unfold
      heap_writeback_composed_spec,
      heap_load_spec,
      heap_store_spec.
    typeclasses eauto.
  Qed.

End heap_load_store_example.
