From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris Require Import
  spec_core
  spec_atomic
  spec_refinement
  spec_bind
  spec_atomic_bind
  spec_monotone
  spec_judgment
  spec_structural
  spec_tactics
  heap_faa_atomic_example
  heap_cas_faa_atomic_example.

Import spec_in_iris.spec_dsl.
Local Open Scope bi_scope.

Section heap_cas_faa_private_post_example.
  Context `{!heapGS Σ}.

  Definition heap_cas_faa_receipt : heap_lang.val :=
    λ: "l" "p" "k",
      let: "old" := heap_cas_faa "l" "k" in
      "p" <- "old";;
      "old".

  Definition heap_cas_faa_receipt_atomic_spec
      (E : coPset)
      (l p : loc)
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
         (λ n : Z,
            tele_app
              (tele_app
                (Some (p ↦ #n)))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app #n))).

  Definition heap_cas_faa_receipt_spec
      (E : coPset)
      (l p : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_core.require
      (p ↦ #())
      (heap_cas_faa_receipt_atomic_spec E l p k).

  Lemma heap_cas_faa_receipt_spec_via_bind_refines
      (E : coPset)
      (l p : loc)
      (k : Z) :
    spec_refines
      (spec_bind
         (heap_faa_atomic_spec E l k)
         (λ v,
            spec_core.require
              (p ↦ #())
              (spec_core.ensure
                (λ r,
                   ⌜r = v⌝ ∗
                   p ↦ v))))
      (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold
      heap_faa_atomic_spec,
      heap_cas_faa_receipt_spec,
      heap_cas_faa_receipt_atomic_spec.

    eapply
      (spec_bind_atomic_suffix_refines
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
            (λ n : Z,
               tele_app
                 (tele_app #n)))
         (p ↦ #())
         (λ v,
            p ↦ v)
         (λ v,
            v)).
  Qed.

  Lemma heap_cas_faa_receipt_spec_iff
      (E : coPset)
      (l p : loc)
      (k : Z) :
    has_spec NotStuck ⊤
      (heap_cas_faa_receipt #l #p #k)
      (heap_cas_faa_receipt_spec E l p k)
    ⊣⊢
    (p ↦ #() -∗
     <<{ ∀∀ n : Z, l ↦ #n }>>
       heap_cas_faa_receipt #l #p #k @ E
     <<{
       l ↦ #(n + k) |
       RET #n;
       p ↦ #n
     }>>).
  Proof.
    rewrite
      /heap_cas_faa_receipt_spec
      spec_structural.has_spec_require_iff.
    rewrite
      /heap_cas_faa_receipt_atomic_spec
      has_spec_atomic_iff.
    done.
  Qed.

  Lemma heap_cas_faa_receipt_judgment
      (E : coPset)
      (l p : loc)
      (k : Z) :
    ⊢ JUDGMENT
         heap_cas_faa_receipt #l #p #k
           @ NotStuck; ⊤ satisfies
         use (heap_cas_faa_receipt_spec E l p k)
       END.
  Proof.
    rewrite heap_cas_faa_receipt_spec_iff.
    iIntros "Hp" (Φ) "AU".

    rewrite /heap_cas_faa_receipt.
    wp_pures.
    wp_bind (heap_cas_faa #l #k).

    iApplySpec
      (heap_cas_faa_atomic_judgment E l k).

    simpl.
    iAuIntro.
    iPoseProof (aupd_aacc with "AU") as "Hacc".
    iApply (atomic_acc_wand with "[Hp] Hacc").

    iSplit.
    - iIntros "AU'".
      iFrame.
    - iIntros (n) "Hprivate".
      wp_store.
      iApply ("Hprivate" with "Hp").
  Qed.

  Lemma wp_heap_cas_faa_receipt_client
      (E : coPset)
      (l p : loc)
      (n k : Z) :
    l ↦ #n ∗ p ↦ #()
    ⊢
    WP heap_cas_faa_receipt #l #p #k
      {{ r,
         ⌜r = #n⌝ ∗
         l ↦ #(n + k) ∗
         p ↦ #n }}.
  Proof.
    iIntros "[Hl Hp]".

    iApplySpec
      (heap_cas_faa_receipt_judgment
         E l p k with "Hp").

    simpl.
    iAuIntro.
    iAaccIntro with "Hl".
    - iIntros "Hl".
      iModIntro.
      iExact "Hl".
    - iIntros "Hl !>".
      iIntros "Hp".
      iSplit; first done.
      iFrame.
  Qed.

  Lemma heap_cas_faa_receipt_spec_mono
      (E : coPset)
      (l p : loc)
      (k : Z) :
    SpecMono
      (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold heap_cas_faa_receipt_spec.
    typeclasses eauto.
  Qed.

  Print Assumptions heap_cas_faa_receipt_spec_iff.
  Print Assumptions heap_cas_faa_receipt_spec_via_bind_refines.
  Print Assumptions heap_cas_faa_receipt_judgment.
  Print Assumptions wp_heap_cas_faa_receipt_client.
  Print Assumptions heap_cas_faa_receipt_spec_mono.
End heap_cas_faa_private_post_example.
