From iris.program_logic Require Import
  atomic weakestpre.
From iris.bi Require Import telescopes.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_structural
  spec_refinement
  spec_bind
  spec_atomic.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section spec_atomic_bind.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Lemma spec_bind_atomic_suffix_refines
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ)
      (P : val Λ → iProp Σ)
      (g : val Λ → val Λ) :
    spec_refines
      (spec_bind
         (spec_atomic
            E α β
            (λ _ _ _,
               @None (iProp Σ))
            f)
         (λ v,
            spec_core.require R
              (spec_core.ensure
                (λ r,
                   ⌜r = g v⌝ ∗
                   P v))))
      (spec_core.require R
         (spec_atomic
            E α β
            (λ x y z,
               Some (P (f x y z)))
            (λ x y z,
               g (f x y z)))).
  Proof.
    intros Φ.
    rewrite
      /spec_bind
      /spec_atomic
      /spec_core.require
      /spec_core.ensure /=.

    iIntros "[HR HAU]".

    iAuIntro.
    iPoseProof (aupd_aacc with "HAU") as "Hacc".
    iApply (atomic_acc_wand with "[HR] Hacc").

    iSplit.
    - iIntros "HAU'".
      iFrame.
    - iIntros (x y) "HK".
      rewrite ->!tele_app_bind.
      iIntros (z).

      iSplitL "HR".
      + iExact "HR".
      + iIntros (r) "[%Hr HP]".
        subst r.
        iApply ("HK" $! z with "HP").
  Qed.

  Lemma has_spec_atomic_suffix_ctx
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (e : expr Λ)
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ)
      (P : val Λ → iProp Σ)
      (g : val Λ → val Λ) :
    ⊢ (has_spec NotStuck ⊤ e
         (spec_atomic
            E α β
            (λ _ _ _,
               @None (iProp Σ))
            f) -∗
       (∀ v,
          has_spec NotStuck ⊤
            (C (of_val v))
            (spec_core.require R
               (spec_core.ensure
                 (λ r,
                    ⌜r = g v⌝ ∗
                    P v)))) -∗
       has_spec NotStuck ⊤
         (C e)
         (spec_core.require R
            (spec_atomic
               E α β
               (λ x y z,
                  Some (P (f x y z)))
               (λ x y z,
                  g (f x y z)))))%I.
  Proof.
    iIntros "He HC".

    iPoseProof
      (has_spec_bind_ctx
         C NotStuck ⊤ e _ _
         with "He HC")
      as "Hbind".

    iApply (has_spec_refines with "Hbind").
    apply spec_bind_atomic_suffix_refines.
  Qed.

  Print Assumptions spec_bind_atomic_suffix_refines.
  Print Assumptions has_spec_atomic_suffix_ctx.
End spec_atomic_bind.
