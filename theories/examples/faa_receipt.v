(** Receipt-bearing FAA clients with private postconditions and private witnesses. *)
From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris.examples Require Import faa.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec.notation.

Section faa_receipt.
  Context `{!heapGS Σ}.

  Definition heap_cas_faa_receipt : heap_lang.val :=
    λ: "l" "p" "k",
      let: "old" := heap_cas_faa "l" "k" in
      "p" <- "old";;
      "old".

  Definition heap_cas_faa_receipt_ctx
      (p : loc) : heap_lang.expr → heap_lang.expr :=
    fill
      [AppRCtx
         (λ: "old",
            #p <- "old";;
            "old")%E].

  Definition heap_cas_faa_receipt_atomic_spec
      (E : coPset)
      (l p : loc)
      (k : Z) : spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele])
      E
      (heap_faa_pre l)
      (heap_faa_post l k)
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app
                (Some ((p ↦ #n)%I)))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app #n))).

  Definition heap_cas_faa_receipt_spec
      (E : coPset)
      (l p : loc)
      (k : Z) : spec heap_lang Σ :=
    spec_require
      ((p ↦ #())%I)
      (heap_cas_faa_receipt_atomic_spec E l p k).

  Lemma heap_cas_faa_receipt_spec_via_bind_refines
      (E : coPset)
      (l p : loc)
      (k : Z) :
    (spec_bind
         (heap_faa_atomic_spec E l k)
         (λ v,
            spec_require
              ((p ↦ #())%I)
              (spec_ensure
                (λ r, (⌜r = v⌝ ∗ (p ↦ v)%I)%I))))
    ⊑ heap_cas_faa_receipt_spec E l p k.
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
         (heap_faa_pre l)
         (heap_faa_post l k)
         (tele_app
            (λ n : Z,
               tele_app
                 (tele_app #n)))
         ((p ↦ #())%I)
         (λ v,
            (p ↦ v)%I)
         (λ v,
            v)).
  Qed.

  Lemma heap_cas_faa_receipt_suffix
      (p : loc)
      (v : heap_lang.val) :
    ⊢ has_spec NotStuck ⊤
        (heap_cas_faa_receipt_ctx p (of_val v))
        (spec_require
           ((p ↦ #())%I)
           (spec_ensure
              (λ r, (⌜r = v⌝ ∗ (p ↦ v)%I)%I))).
  Proof.
    rewrite has_spec_require_ensure.
    iIntros "Hp".

    rewrite /heap_cas_faa_receipt_ctx /=.
    wp_pures.
    wp_store.

    iFrame.
    done.
  Qed.

  Lemma heap_cas_faa_receipt_body_judgment
      (E : coPset)
      (l p : loc)
      (k : Z) :
    ⊢ has_spec NotStuck ⊤
        (heap_cas_faa_receipt_ctx
           p
           (heap_cas_faa #l #k))
        (heap_cas_faa_receipt_spec E l p k).
  Proof.
    unfold
      heap_cas_faa_receipt_spec,
      heap_cas_faa_receipt_atomic_spec.

    iPoseProof
      (has_spec_atomic_suffix_ctx
         (TA := [tele n : Z])
         (TB := [tele])
         (TP := [tele])
         (heap_cas_faa_receipt_ctx p)
         (heap_cas_faa #l #k)
         E
         (heap_faa_pre l)
         (heap_faa_post l k)
         (tele_app
            (λ n : Z,
               tele_app
                 (tele_app #n)))
         ((p ↦ #())%I)
         (λ v,
            (p ↦ v)%I)
         (λ v,
            v)) as "Hcompose".

    iSpecialize ("Hcompose" with "[] []").
    - iApply heap_cas_faa_atomic_judgment.
    - iIntros (v).
      iApply heap_cas_faa_receipt_suffix.
    - iExact "Hcompose".
  Qed.

  Lemma heap_cas_faa_receipt_spec_unfold
      (E : coPset)
      (l p : loc)
      (k : Z) :
    has_spec NotStuck ⊤
      (heap_cas_faa_receipt #l #p #k)
      (heap_cas_faa_receipt_spec E l p k)
    ⊣⊢
    ((p ↦ #())%I -∗
     <<{ ∀∀ n : Z, (l ↦ #n)%I }>>
       heap_cas_faa_receipt #l #p #k @ E
     <<{
       (l ↦ #(n + k))%I |
       RET #n;
       (p ↦ #n)%I
     }>>).
  Proof.
    rewrite
      /heap_cas_faa_receipt_spec
      has_spec_require.
    rewrite
      /heap_cas_faa_receipt_atomic_spec
      has_spec_atomic.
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
    iIntros (Φ) "Hspec".
    rewrite /heap_cas_faa_receipt.
    wp_pures.
    iApply (heap_cas_faa_receipt_body_judgment E l p k with "Hspec").
  Qed.

  Lemma wp_heap_cas_faa_receipt_client
      (E : coPset)
      (l p : loc)
      (n k : Z) :
    (l ↦ #n)%I ∗ (p ↦ #())%I
    ⊢
    WP heap_cas_faa_receipt #l #p #k
      {{ r,
         ⌜r = #n⌝ ∗
         (l ↦ #(n + k))%I ∗
         (p ↦ #n)%I }}.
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

  Print Assumptions heap_cas_faa_receipt_spec_unfold.
  Print Assumptions heap_cas_faa_receipt_spec_via_bind_refines.
  Print Assumptions heap_cas_faa_receipt_suffix.
  Print Assumptions heap_cas_faa_receipt_body_judgment.
  Print Assumptions heap_cas_faa_receipt_judgment.
  Print Assumptions wp_heap_cas_faa_receipt_client.


  Definition heap_cas_faa_alloc_receipt
      (l : loc)
      (k : Z) : heap_lang.expr :=
    ref (heap_cas_faa #l #k).

  Definition heap_cas_faa_alloc_receipt_spec
      (E : coPset)
      (l : loc)
      (k : Z) : spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele p : loc])
      E
      (heap_faa_pre l)
      (heap_faa_post l k)
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app
                 (λ p : loc, Some ((p ↦ #n)%I)))))
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app (λ p : loc, #p)))).

  Lemma heap_cas_faa_alloc_receipt_spec_unfold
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
      (heap_faa_pre l)
      (heap_faa_post l k)
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app
                 (λ p : loc,
                    Some ((p ↦ #n)%I)))))
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app
                 (λ p : loc,
                    #p)))).
  Proof.
    unfold heap_cas_faa_alloc_receipt_spec.
    apply has_spec_atomic.
  Qed.

  Definition heap_alloc_receipt_suffix_spec
      (v : heap_lang.val) : spec heap_lang Σ :=
    spec_ensure
      (λ r, (∃ p : loc, ⌜r = #p⌝ ∗ (p ↦ v)%I)%I).

  Lemma heap_alloc_receipt_suffix_judgment
      (v : heap_lang.val) :
    ⊢ has_spec NotStuck ⊤
        (ref (of_val v))
        (heap_alloc_receipt_suffix_spec v).
  Proof.
    rewrite
      /heap_alloc_receipt_suffix_spec
      has_spec_ensure.

    wp_alloc p as "Hp".

    iExists p.
    iFrame.
    done.
  Qed.

  Definition heap_cas_faa_alloc_receipt_bind_spec
      (E : coPset)
      (l : loc)
      (k : Z) : spec heap_lang Σ :=
    spec_bind
      (heap_faa_atomic_spec E l k)
      heap_alloc_receipt_suffix_spec.

  Lemma heap_cas_faa_alloc_receipt_bind_refines
      (E : coPset)
      (l : loc)
      (k : Z) :
    heap_cas_faa_alloc_receipt_bind_spec E l k
    ⊑ heap_cas_faa_alloc_receipt_spec E l k.
  Proof.
    intros Φ.
    rewrite
      /heap_cas_faa_alloc_receipt_bind_spec
      /heap_faa_atomic_spec
      /heap_alloc_receipt_suffix_spec
      /heap_cas_faa_alloc_receipt_spec
      /spec_bind
      /spec_atomic
      /spec_ensure /=.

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

    - iApply (has_spec_mono with "Hbind").
      apply heap_cas_faa_alloc_receipt_bind_refines.
  Qed.

  Lemma wp_heap_cas_faa_alloc_receipt_client
      (E : coPset)
      (l : loc)
      (n k : Z) :
    (l ↦ #n)%I
    ⊢
    WP heap_cas_faa_alloc_receipt l k
      {{ r,
         ∃ p : loc,
           ⌜r = #p⌝ ∗
           (l ↦ #(n + k))%I ∗
           (p ↦ #n)%I }}.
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

  Print Assumptions heap_cas_faa_alloc_receipt_spec_unfold.
  Print Assumptions heap_alloc_receipt_suffix_judgment.
  Print Assumptions heap_cas_faa_alloc_receipt_bind_refines.
  Print Assumptions heap_cas_faa_alloc_receipt_judgment.
  Print Assumptions wp_heap_cas_faa_alloc_receipt_client.
End faa_receipt.
