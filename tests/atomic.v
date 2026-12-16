(** Regression tests for logically atomic specifications and clients. *)
From iris.bi Require Import telescopes.
From iris.heap_lang Require Import lang notation proofmode.
From iris.program_logic Require Import atomic weakestpre.
From spec_in_iris Require Import atomic has_spec spec.
From spec_in_iris.examples Require Import faa.
From spec_in_iris.prelude Require Import options.

Section atomic_rules.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Lemma atomic_wp_mask_weaken_via_spec (e : expr Λ) (E1 E2 : coPset)
      (α : TA → iProp Σ) (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) (HE : E1 ⊆ E2) :
    atomic_wp e E1 α β POST f ⊢ atomic_wp e E2 α β POST f.
  Proof.
    rewrite -!has_spec_atomic.
    by apply has_spec_atomic_mask_weaken.
  Qed.
End atomic_rules.

Section atomic_clients.
  Context `{!heapGS Σ}.

  (** The same abstract client also works with HeapLang's primitive FAA. *)
  Lemma faa_receipt_primitive E (l p : loc) (k : Z) :
    ⊢ has_spec NotStuck ⊤ (faa_receipt_ctx p (FAA #l #k))
        (faa_receipt_spec E l p k).
  Proof.
    iApply faa_receipt_correct. rewrite /faa_spec.
    iApply has_spec_atomic_of_seq_weakly_atomic.
    rewrite /spec_atomic_seq has_spec_exists_require_ensure
      -bi_tforall_forall /faa_pre /faa_post /=.
    iIntros (n) "Hl". wp_faa. iFrame. done.
  Qed.

  Local Definition alloc_receipt_ctx : heap_lang.expr → heap_lang.expr :=
    fill [AppRCtx (λ: "v", ref "v")%E].

  (** The suffix allocates a fresh receipt cell. Its returned address is
      described by a relational postcondition [Q v r]. *)
  Lemma faa_alloc_receipt (e : heap_lang.expr) E l (k n : Z) :
    has_spec NotStuck ⊤ e (faa_spec E l k) -∗ l ↦ #n -∗
    WP alloc_receipt_ctx e
      {{ r, l ↦ #(n + k) ∗ ∃ p : loc, ⌜r = #p⌝ ∗ p ↦ #n }}.
  Proof.
    iIntros "He Hl".
    iPoseProof (has_spec_atomic_suffix_ctx_general
      (TA := [tele n : Z]) (TB := [tele]) (TP := [tele])
      alloc_receipt_ctx e E (faa_pre l) (faa_post l k)
      (tele_app (λ n : Z, tele_app (tele_app #n))) emp
      (λ v r, ∃ p : loc, ⌜r = #p⌝ ∗ p ↦ v)%I
      with "He []") as "Hclient".
    { iIntros (v). rewrite has_spec_require_ensure. iIntros "_".
      rewrite /alloc_receipt_ctx /=. wp_pures. wp_alloc p as "Hp".
      iExists p. iFrame. done. }
    iDestruct (has_spec_require with "Hclient") as "Hclient".
    iSpecialize ("Hclient" with "[]"); first done.
    iPoseProof (has_spec_atomic_seq
      (TA := [tele n : Z]) (TB := [tele])
      (TP := [tele (z : [tele]) (r : heap_lang.val)])
      with "Hclient") as "Hseq".
    iEval (rewrite /spec_atomic_seq has_spec_exists_require_ensure
      -bi_tforall_forall /=) in "Hseq".
    iPoseProof ("Hseq" $! n with "Hl") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (r) "Hpost". iDestruct "Hpost" as (z r') "(Hl & Hp & ->)".
    iFrame.
  Qed.
End atomic_clients.
