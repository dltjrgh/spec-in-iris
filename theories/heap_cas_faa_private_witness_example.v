From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris Require Import
  spec_core
  spec_atomic
  spec_refinement
  spec_bind
  spec_monotone
  spec_judgment
  spec_structural
  spec_tactics
  heap_faa_atomic_example
  heap_cas_faa_atomic_example.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.
Local Open Scope bi_scope.

Section heap_cas_faa_private_witness_example.
  Context `{!heapGS Σ}.

  Definition heap_cas_faa_alloc_receipt
      (l : loc)
      (k : Z) : heap_lang.expr :=
    ref (heap_cas_faa #l #k).

  Definition heap_cas_faa_alloc_receipt_spec
      (E : coPset)
      (l : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele p : loc])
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
                 (λ p : loc,
                    Some (p ↦ #n)))))
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app
                 (λ p : loc,
                    #p)))).

  Lemma heap_cas_faa_alloc_receipt_spec_iff
      (E : coPset)
      (l : loc)
      (k : Z) :
    has_spec NotStuck ⊤
      (heap_cas_faa_alloc_receipt l k)
      (heap_cas_faa_alloc_receipt_spec E l k)
    ⊣⊢
    atomic_wp
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele p : loc])
      (heap_cas_faa_alloc_receipt l k)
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
                 (λ p : loc,
                    Some (p ↦ #n)))))
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app
                 (λ p : loc,
                    #p)))).
  Proof.
    unfold heap_cas_faa_alloc_receipt_spec.
    apply has_spec_atomic_iff.
  Qed.

  Definition heap_alloc_receipt_suffix_spec
      (v : heap_lang.val) : @spec heap_lang Σ :=
    spec_core.ensure
      (λ r,
         ∃ p : loc,
           ⌜r = #p⌝ ∗
           p ↦ v).

  Lemma heap_alloc_receipt_suffix_judgment
      (v : heap_lang.val) :
    ⊢ has_spec NotStuck ⊤
        (ref (of_val v))
        (heap_alloc_receipt_suffix_spec v).
  Proof.
    rewrite
      /heap_alloc_receipt_suffix_spec
      spec_structural.has_spec_ensure_iff.

    wp_alloc p as "Hp".

    iExists p.
    iFrame.
    done.
  Qed.

  Definition heap_cas_faa_alloc_receipt_bind_spec
      (E : coPset)
      (l : loc)
      (k : Z) : @spec heap_lang Σ :=
    spec_bind
      (heap_faa_atomic_spec E l k)
      heap_alloc_receipt_suffix_spec.

  Lemma heap_cas_faa_alloc_receipt_bind_refines
      (E : coPset)
      (l : loc)
      (k : Z) :
    spec_refines
      (heap_cas_faa_alloc_receipt_bind_spec E l k)
      (heap_cas_faa_alloc_receipt_spec E l k).
  Proof.
    intros Φ.
    rewrite
      /heap_cas_faa_alloc_receipt_bind_spec
      /heap_faa_atomic_spec
      /heap_alloc_receipt_suffix_spec
      /heap_cas_faa_alloc_receipt_spec
      /spec_bind
      /spec_atomic
      /spec_core.ensure /=.

    iIntros "HAU".

    iAuIntro.
    iPoseProof (aupd_aacc with "HAU") as "Hacc".
    iApply (atomic_acc_wand with "[] Hacc").

    iSplit.
    - iIntros "HAU'".
      iExact "HAU'".
    - iIntros (n) "HK".
      iIntros (r) "Hsuffix".
      iDestruct "Hsuffix" as (p) "[%Hr Hp]".
      subst r.

      iApply ("HK" $! p with "Hp").
  Qed.

  Definition heap_alloc_receipt_ctx
      : heap_lang.expr → heap_lang.expr :=
    fill [AllocNRCtx #1].

  Lemma heap_cas_faa_alloc_receipt_judgment
      (E : coPset)
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         heap_cas_faa_alloc_receipt l k
           @ NotStuck; ⊤ satisfies
         use (heap_cas_faa_alloc_receipt_spec E l k)
       END.
  Proof.
    rewrite /heap_cas_faa_alloc_receipt.

    iPoseProof
      (has_spec_bind_ctx
         heap_alloc_receipt_ctx
         NotStuck ⊤
         (heap_cas_faa #l #k)
         (heap_faa_atomic_spec E l k)
         heap_alloc_receipt_suffix_spec
         with "[] []")
      as "Hbind".
    - iApply heap_cas_faa_atomic_judgment.
    - iIntros (v).
      iApply heap_alloc_receipt_suffix_judgment.

    - iApply (has_spec_refines with "Hbind").
      apply heap_cas_faa_alloc_receipt_bind_refines.
  Qed.

  Lemma wp_heap_cas_faa_alloc_receipt_client
      (E : coPset)
      (l : loc)
      (n k : Z) :
    l ↦ #n
    ⊢
    WP heap_cas_faa_alloc_receipt l k
      {{ r,
         ∃ p : loc,
           ⌜r = #p⌝ ∗
           l ↦ #(n + k) ∗
           p ↦ #n }}.
  Proof.
    iIntros "Hl".

    iApplySpec
      (heap_cas_faa_alloc_receipt_judgment
         E l k).

    simpl.
    iAuIntro.
    iAaccIntro with "Hl".
    - iIntros "Hl".
      iModIntro.
      iExact "Hl".
    - iIntros "Hl !>" (p) "Hp".
      iExists p.
      iFrame.
      done.
  Qed.

  Lemma heap_cas_faa_alloc_receipt_spec_mono
      (E : coPset)
      (l : loc)
      (k : Z) :
    SpecMono
      (heap_cas_faa_alloc_receipt_spec E l k).
  Proof.
    unfold heap_cas_faa_alloc_receipt_spec.
    typeclasses eauto.
  Qed.

  Print Assumptions heap_cas_faa_alloc_receipt_spec_iff.
  Print Assumptions heap_alloc_receipt_suffix_judgment.
  Print Assumptions heap_cas_faa_alloc_receipt_bind_refines.
  Print Assumptions heap_cas_faa_alloc_receipt_judgment.
  Print Assumptions wp_heap_cas_faa_alloc_receipt_client.
  Print Assumptions heap_cas_faa_alloc_receipt_spec_mono.
End heap_cas_faa_private_witness_example.
