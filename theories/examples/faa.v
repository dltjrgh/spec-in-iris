(** A shared logically atomic FAA specification for primitive and CAS-loop implementations. *)
From iris.heap_lang Require Import
  lang proofmode notation.
From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From spec_in_iris.spec Require Import atomic proofmode notation.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec.notation.

Section faa.
  Context `{!heapGS Σ}.

  Definition heap_faa_pre
      (l : loc) : [tele n : Z] → iProp Σ :=
    tele_app (λ n : Z, (l ↦ #n)%I).

  Definition heap_faa_post
      (l : loc) (k : Z) : [tele n : Z] → [tele] → iProp Σ :=
    tele_app (λ n : Z, tele_app ((l ↦ #(n + k))%I)).

  Definition heap_faa_atomic_spec
      (E : coPset)
      (l : loc)
      (k : Z) : spec heap_lang Σ :=
    spec_atomic
      (TA := [tele n : Z])
      (TB := [tele])
      (TP := [tele])
      E
      (heap_faa_pre l)
      (heap_faa_post l k)
      (tele_app
         (λ _ : Z,
            tele_app
              (tele_app
                (None : option (iProp Σ)))))
      (tele_app
         (λ n : Z,
            tele_app
              (tele_app #n))).

  Lemma heap_faa_atomic_spec_unfold
      (e : heap_lang.expr)
      (E : coPset)
      (l : loc)
      (k : Z) :
    has_spec NotStuck ⊤ e (heap_faa_atomic_spec E l k)
    ⊣⊢
    (<<{ ∀∀ n : Z, l ↦ #n }>>
        e @ E
      <<{ l ↦ #(n + k) | RET #n }>>).
  Proof.
    unfold heap_faa_atomic_spec, heap_faa_pre, heap_faa_post.
    apply has_spec_atomic.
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
    rewrite heap_faa_atomic_spec_unfold.
    iIntros (Φ) "AU".

    iMod "AU" as (n) "[Hl [_ Hclose]]".

    wp_faa.

    iMod ("Hclose" with "Hl") as "HΦ".
    iExact "HΦ".
  Qed.

  Lemma has_spec_faa_seq
      (e : heap_lang.expr)
      (E : coPset)
      (l : loc)
      (n k : Z) :
    ⊢ has_spec NotStuck ⊤ e (heap_faa_atomic_spec E l k) -∗
      (l ↦ #n) -∗
      WP e {{ r, ⌜r = #n⌝ ∗ l ↦ #(n + k) }}.
  Proof.
    iIntros "Hspec Hl".
    iApplySpec "Hspec".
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
    iApply (has_spec_faa_seq (FAA #l #k) E l n k with "[] Hl").
    iApply heap_faa_atomic_judgment.
  Qed.

  Print Assumptions heap_faa_atomic_spec_unfold.
  Print Assumptions heap_faa_atomic_judgment.
  Print Assumptions wp_heap_faa_atomic_client.


  Definition heap_cas_faa : heap_lang.val :=
    rec: "faa" "l" "k" :=
      let: "old" := !"l" in
      if: CAS "l" "old" ("old" + "k")
      then "old"
      else "faa" "l" "k".

  Lemma heap_cas_faa_atomic_judgment_empty
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         heap_cas_faa #l #k @ NotStuck; ⊤ satisfies
           use (heap_faa_atomic_spec ∅ l k)
       END.
  Proof.
    rewrite heap_faa_atomic_spec_unfold.
    iIntros (Φ) "AU".
    rewrite /heap_cas_faa.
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

  Lemma heap_cas_faa_atomic_judgment
      (E : coPset)
      (l : loc)
      (k : Z) :
    ⊢ JUDGMENT
         heap_cas_faa #l #k @ NotStuck; ⊤ satisfies
           use (heap_faa_atomic_spec E l k)
       END.
  Proof.
    unfold heap_faa_atomic_spec.

    iApply
      (has_spec_atomic_mask_weaken
         (heap_cas_faa #l #k) ∅ E).
    - set_solver.
    - iApply (heap_cas_faa_atomic_judgment_empty l k).
  Qed.

  Lemma wp_heap_cas_faa_atomic_client
      (E : coPset)
      (l : loc)
      (n k : Z) :
    l ↦ #n
    ⊢
    WP heap_cas_faa #l #k
      {{ r,
         ⌜r = #n⌝ ∗
         l ↦ #(n + k) }}.
  Proof.
    iIntros "Hl".
    iApply (has_spec_faa_seq (heap_cas_faa #l #k) E l n k with "[] Hl").
    iApply heap_cas_faa_atomic_judgment.
  Qed.

  Print Assumptions heap_cas_faa_atomic_judgment_empty.
  Print Assumptions heap_cas_faa_atomic_judgment.
  Print Assumptions wp_heap_cas_faa_atomic_client.
End faa.
