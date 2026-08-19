From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris Require Import
  spec_core
  spec_atomic
  spec_judgment
  spec_tactics.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.
Local Open Scope bi_scope.

Section heap_faa_atomic_example.
  Context `{!heapGS Σ}.

  Definition heap_faa_atomic_spec
      (E : coPset)
      (l : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele])
      E
      (tele_app
         (λ n : Z,
            l ↦ #n))
      (tele_app
         (λ n : Z,
            tele_app
              (l ↦ #(n + k))))
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app
                (@None (iProp Σ)))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app #n))).

  Lemma heap_faa_atomic_spec_iff
      (E : coPset)
      (l : loc)
      (k : Z) :
    has_spec NotStuck ⊤
      (FAA #l #k)
      (heap_faa_atomic_spec E l k)
    ⊣⊢
    (<<{ ∀∀ n : Z, l ↦ #n }>>
        FAA #l #k @ E
      <<{ l ↦ #(n + k) | RET #n }>>).
  Proof.
    unfold heap_faa_atomic_spec.
    apply has_spec_atomic_iff.
  Qed.

  Lemma heap_faa_atomic_judgment
      (E : coPset)
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         FAA #l #k @ NotStuck; ⊤ satisfies
           use (heap_faa_atomic_spec E l k)
       END.
  Proof.
    rewrite heap_faa_atomic_spec_iff.
    iIntros (Φ) "AU".

    iMod "AU" as (n) "[Hl [_ Hclose]]".

    wp_faa.

    iMod ("Hclose" with "Hl") as "HΦ".
    iExact "HΦ".
  Qed.

  Lemma wp_heap_faa_atomic_client
      (E : coPset)
      (l : loc)
      (n k : Z) :
    l ↦ #n
    ⊢
    WP FAA #l #k
      {{ r,
         ⌜r = #n⌝ ∗
         l ↦ #(n + k) }}.
  Proof.
    iIntros "Hl".

    iApplySpec
      (heap_faa_atomic_judgment E l k).

    simpl.

    iAuIntro.
    iAaccIntro with "Hl".
    - iIntros "Hl".
      iModIntro.
      iExact "Hl".
    - iIntros "Hl".
      iModIntro.
      iSplit; first done.
      iExact "Hl".
  Qed.

  Print Assumptions heap_faa_atomic_spec_iff.
  Print Assumptions heap_faa_atomic_judgment.
  Print Assumptions wp_heap_faa_atomic_client.
End heap_faa_atomic_example.
