From iris.heap_lang Require Import lang proofmode notation.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section heap_load_example.
  Context `{!heapGS Σ}.

  Definition heap_load_spec
      (l : loc)
      (dq : dfrac) : spec heap_lang Σ :=
    spec_exists
      (λ v : val,
         spec_require (l ↦{dq} v)
           (spec_ensure
              (λ w,
                 ⌜w = v⌝ ∗ l ↦{dq} v))).

  Lemma has_spec_heap_load
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac) :
    ⊢ has_spec s E
         (! #l)
         (heap_load_spec l dq).
  Proof.
    rewrite /heap_load_spec has_spec_exists.
    iIntros (v).

    rewrite has_spec_require_ensure.
    iIntros "Hl".

    wp_load.
    iFrame.
    done.
  Qed.

  Lemma wp_heap_load
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac)
      (v : val) :
    l ↦{dq} v
      ⊢
    WP ! #l @ s; E
      {{ w,
         ⌜w = v⌝ ∗ l ↦{dq} v }}.
  Proof.
    iIntros "Hl".

    iPoseProof
      (has_spec_heap_load s E l dq)
      as "-#Hload".

    iSpecialize ("Hload" $! v).
    iSpecialize ("Hload" with "Hl").
    iExact "Hload".
  Qed.

  Lemma wp_heap_load_frame
      (s : stuckness)
      (E : coPset)
      (l : loc)
      (dq : dfrac)
      (v : val)
      (R : iProp Σ) :
    l ↦{dq} v ∗ R
      ⊢
    WP ! #l @ s; E
      {{ w,
         (⌜w = v⌝ ∗ l ↦{dq} v) ∗ R }}.
  Proof.
    iIntros "Hpre".

    iPoseProof
      (has_spec_heap_load s E l dq)
      as "-#Hload".

    iSpecialize ("Hload" $! v).

    iPoseProof
      (has_spec_require_ensure_frame
         s E (! #l)
         (l ↦{dq} v)
         R
         (λ w, ⌜w = v⌝ ∗ l ↦{dq} v)
         with "Hload")
      as "Hload".

    iSpecialize ("Hload" with "Hpre").
    iExact "Hload".
  Qed.

  Lemma heap_load_spec_mono_smoke
      (l : loc)
      (dq : dfrac) :
    SpecMono (heap_load_spec l dq).
  Proof.
    unfold heap_load_spec.
    typeclasses eauto.
  Qed.

End heap_load_example.
