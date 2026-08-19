From iris.program_logic Require Import atomic.
From iris.bi Require Import telescopes.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_monotone
  spec_refinement.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section spec_atomic.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Definition spec_atomic
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      : @spec Λ Σ :=
    Spec (λ Φ,
      atomic_update
        (⊤ ∖ E) ∅
        α β
        (λ.. x y,
          ∀.. z,
            POST x y z -∗? Φ (f x y z))).

  Lemma has_spec_atomic_iff
      (e : expr Λ)
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) :
    has_spec NotStuck ⊤ e (spec_atomic E α β POST f)
      ⊣⊢
    atomic_wp e E α β POST f.
  Proof.
    rewrite /has_spec /spec_atomic /atomic_wp /=.
    done.
  Qed.

  Global Instance spec_atomic_spec_mono
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) :
    SpecMono (spec_atomic E α β POST f).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /spec_atomic /=.
    iIntros "HAU".
    iAuIntro.
    iApply atomic_acc_wand; last first.
    { iApply aupd_aacc. iExact "HAU". }
    iSplit.
    - iIntros "HAU'". iExact "HAU'".
    - iIntros (x y) "HK".
      rewrite ->!tele_app_bind.
      iIntros (z) "HPOST".
      iApply (HΦΨ (f x y z)).
      iApply ("HK" $! z with "HPOST").
  Qed.

  Lemma spec_atomic_mask_refines
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    spec_refines
      (spec_atomic E1 α β POST f)
      (spec_atomic E2 α β POST f).
  Proof.
    intros Φ.
    rewrite /spec_atomic /=.
    iIntros "HAU".
    iApply atomic_update_mask_weaken; last iExact "HAU".
    set_solver.
  Qed.

  Lemma has_spec_atomic_mask_weaken
      (e : expr Λ)
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    has_spec NotStuck ⊤ e
      (spec_atomic E1 α β POST f)
    ⊢
    has_spec NotStuck ⊤ e
      (spec_atomic E2 α β POST f).
  Proof.
    apply has_spec_refines.
    apply spec_atomic_mask_refines.
    exact HE.
  Qed.

  Lemma atomic_wp_mask_weaken_via_has_spec
      (e : expr Λ)
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    atomic_wp e E1 α β POST f
    ⊢
    atomic_wp e E2 α β POST f.
  Proof.
    rewrite -!has_spec_atomic_iff.
    apply has_spec_atomic_mask_weaken.
    exact HE.
  Qed.

  Print Assumptions has_spec_atomic_iff.
  Print Assumptions spec_atomic_spec_mono.
  Print Assumptions spec_atomic_mask_refines.
  Print Assumptions has_spec_atomic_mask_weaken.
  Print Assumptions atomic_wp_mask_weaken_via_has_spec.
End spec_atomic.
