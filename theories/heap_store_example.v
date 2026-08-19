From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris Require Import
  spec_core
  spec_family
  spec_monotone
  spec_proofmode
  spec_frame.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section heap_store_example.
  Context `{!heapGS Σ}.

  Definition heap_store_spec
      (l : loc)
      (w : val) : @spec heap_lang Σ :=
    spec_exists
      (λ old : val,
         require (l ↦ old)
           (ensure
              (λ r,
                 ⌜r = #()⌝ ∗ l ↦ w))).

  Lemma has_spec_heap_store
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (w : val) :
    ⊢ has_spec st E
         (#l <- w)
         (heap_store_spec l w).
  Proof.
    rewrite /heap_store_spec has_spec_exists_iff.
    iIntros (old).

    rewrite has_spec_require_ensure_iff.
    iIntros "Hl".

    wp_store.
    iFrame.
    done.
  Qed.

  Lemma wp_heap_store_via_has_spec
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (old w : val) :
    l ↦ old
      ⊢
    WP (#l <- w) @ st; E
      {{ r,
         ⌜r = #()⌝ ∗ l ↦ w }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_store st E l w)
      as "-#Hstore".

    iSpecialize ("Hstore" $! old).
    iSpecialize ("Hstore" with "Hl").
    iExact "Hstore".
  Qed.

  Lemma wp_heap_store_frame_via_has_spec
      (st : stuckness)
      (E : coPset)
      (l : loc)
      (old w : val)
      (R : iProp Σ) :
    l ↦ old ∗ R
      ⊢
    WP (#l <- w) @ st; E
      {{ r,
         (⌜r = #()⌝ ∗ l ↦ w) ∗ R }}.
  Proof.
    iIntros "Hpre".

    iPoseProof
      (has_spec_heap_store st E l w)
      as "-#Hstore".

    iSpecialize ("Hstore" $! old).

    iPoseProof
      (has_spec_require_ensure_frame
         st E (#l <- w)
         (l ↦ old)
         R
         (λ r, ⌜r = #()⌝ ∗ l ↦ w)
         with "Hstore")
      as "Hstore".

    iSpecialize ("Hstore" with "Hpre").
    iExact "Hstore".
  Qed.

  Lemma heap_store_spec_mono_smoke
      (l : loc)
      (w : val) :
    SpecMono (heap_store_spec l w).
  Proof.
    unfold heap_store_spec.
    typeclasses eauto.
  Qed.

End heap_store_example.
