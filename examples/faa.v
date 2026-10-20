(** An abstract atomic receipt client and a CAS-loop FAA implementation. *)
From iris.bi Require Import telescopes.
From iris.program_logic Require Import atomic.
From iris.heap_lang Require Import lang notation proofmode.
From spec_in_iris Require Import atomic has_spec notation spec.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.notation.

Section faa.
  Context `{!heapGS Σ}.

  Definition faa_pre (l : loc) : [tele n : Z] → iProp Σ :=
    tele_app (λ n : Z, (l ↦ #n)%I).

  Definition faa_post (l : loc) (k : Z) : [tele n : Z] → [tele] → iProp Σ :=
    tele_app (λ n : Z, tele_app ((l ↦ #(n + k))%I)).

  Definition faa_spec (E : coPset) (l : loc) (k : Z) : spec heap_lang Σ :=
    spec_atomic (TA := [tele n : Z]) (TB := [tele]) (TP := [tele])
      E (faa_pre l) (faa_post l k)
      (λ _ _ _, None)
      (tele_app (λ n : Z, tele_app (tele_app #n))).

  Definition faa_receipt_ctx (p : loc) : heap_lang.expr → heap_lang.expr :=
    fill [AppRCtx (λ: "old", #p <- "old";; "old")%E].

  Definition faa_receipt_atomic_spec (E : coPset) (l p : loc) (k : Z) :
      spec heap_lang Σ :=
    spec_atomic (TA := [tele n : Z]) (TB := [tele]) (TP := [tele])
      E (faa_pre l) (faa_post l k)
      (tele_app (λ n : Z, tele_app (tele_app (Some (p ↦ #n)%I))))
      (tele_app (λ n : Z, tele_app (tele_app #n))).

  Definition faa_receipt_spec (E : coPset) (l p : loc) (k : Z) : spec heap_lang Σ :=
    spec_require (p ↦ #())%I (faa_receipt_atomic_spec E l p k).

  Local Lemma faa_receipt_suffix (p : loc) (v : heap_lang.val) :
    ⊢ has_spec NotStuck ⊤ (faa_receipt_ctx p (of_val v))
        (spec_require (p ↦ #())%I
          (spec_ensure (λ r, (⌜r = v⌝ ∗ p ↦ v)%I))).
  Proof.
    rewrite has_spec_require_ensure. iIntros "Hp".
    rewrite /faa_receipt_ctx /=. wp_pures. wp_store. iFrame. done.
  Qed.

  (** The client uses only the FAA contract, for an arbitrary expression [e]. *)
  Lemma faa_receipt_correct (e : heap_lang.expr) E l p k :
    has_spec NotStuck ⊤ e (faa_spec E l k) -∗
    has_spec NotStuck ⊤ (faa_receipt_ctx p e) (faa_receipt_spec E l p k).
  Proof.
    iIntros "He". rewrite /faa_receipt_spec /faa_receipt_atomic_spec.
    iApply (has_spec_atomic_suffix_ctx
      (TA := [tele n : Z]) (TB := [tele]) (TP := [tele])
      (faa_receipt_ctx p) e E
      (faa_pre l) (faa_post l k) _ (p ↦ #())%I (λ v, p ↦ v)%I (λ v, v)
      with "He").
    iIntros (v). iApply faa_receipt_suffix.
  Qed.

  Definition cas_faa : heap_lang.val :=
    rec: "faa" "l" "k" :=
      let: "old" := !"l" in
      if: CAS "l" "old" ("old" + "k")
      then "old"
      else "faa" "l" "k".

  Local Lemma cas_faa_correct_empty
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         cas_faa #l #k @ NotStuck; ⊤ satisfies
           use (faa_spec ∅ l k)
       END.
  Proof.
    unfold faa_spec, faa_pre, faa_post.
    rewrite has_spec_atomic.
    iIntros (Φ) "AU".
    rewrite /cas_faa.
    iLöb as "IH".

    wp_pures.

    wp_bind (! _)%E.
    iMod "AU" as (n) "[Hl [Habort _]]".
    wp_load.
    iMod ("Habort" with "Hl") as "AU".
    iModIntro.
    wp_pures.

    wp_bind (CmpXchg _ _ _)%E.
    iMod "AU" as (m) "[Hl Hclose]".

    destruct (decide (#n = #m)) as [[= ->]|Hneq].
    - wp_cmpxchg_suc.
      iDestruct "Hclose" as "[_ Hcommit]".
      iMod ("Hcommit" with "Hl") as "HΦ".
      iModIntro.
      wp_pures.
      iExact "HΦ".
    - wp_cmpxchg_fail.
      iDestruct "Hclose" as "[Habort _]".
      iMod ("Habort" with "Hl") as "AU".
      iModIntro.
      wp_pure.
      wp_pure.
      iApply ("IH" with "AU").
  Qed.

  Lemma cas_faa_correct
      (E : coPset)
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         cas_faa #l #k @ NotStuck; ⊤ satisfies
           use (faa_spec E l k)
       END.
  Proof.
    unfold faa_spec.
    iApply (has_spec_atomic_mask_weaken (cas_faa #l #k) ∅ E).
    - set_solver.
    - iApply cas_faa_correct_empty.
  Qed.

  Definition cas_faa_receipt : heap_lang.val :=
    λ: "l" "p" "k",
      let: "old" := cas_faa "l" "k" in
      "p" <- "old";;
      "old".

  Lemma cas_faa_receipt_correct (E : coPset) (l p : loc) (k : Z) :
    ⊢ JUDGMENT
         cas_faa_receipt #l #p #k @ NotStuck; ⊤ satisfies
           use (faa_receipt_spec E l p k)
       END.
  Proof.
    iIntros (Φ) "Hspec". rewrite /cas_faa_receipt. wp_pures.
    iApply (faa_receipt_correct (cas_faa #l #k) E l p k with "[] Hspec").
    iApply cas_faa_correct.
  Qed.

  (** Retain the original names for clients of the concrete example. *)
  Definition cas_faa_receipt_ctx := faa_receipt_ctx.
  Definition cas_faa_receipt_atomic_spec := faa_receipt_atomic_spec.
  Definition cas_faa_receipt_spec := faa_receipt_spec.
End faa.
