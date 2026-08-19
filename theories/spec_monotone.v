From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core spec_family spec_branch.
From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import language.
From spec_in_iris.prelude Require Import options.

Section spec_monotone.
  Context {Λ : language} {Σ : gFunctors}.

  Class SpecMono (S : @spec Λ Σ) : Prop := {
    spec_mono :
      ∀ (Φ Ψ : val Λ → iProp Σ),
        (∀ v, Φ v ⊢ Ψ v) →
        S Φ ⊢ S Ψ
  }.

  Lemma spec_mono_equiv
      (S : @spec Λ Σ)
      `{!SpecMono S}
      (Φ Ψ : val Λ → iProp Σ)
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v)
      (HΨΦ : ∀ v, Ψ v ⊢ Φ v) :
    S Φ ⊣⊢ S Ψ.
  Proof.
    iSplit.
    - iApply (spec_mono (S := S) Φ Ψ HΦΨ).
    - iApply (spec_mono (S := S) Ψ Φ HΨΦ).
  Qed.

  Global Instance ensure_spec_mono
      (Q : val Λ → iProp Σ) :
    SpecMono (ensure Q).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /ensure /=.
    iIntros "HK" (v) "HQ".
    iApply (HΦΨ v).
    iApply ("HK" with "HQ").
  Qed.

  Global Instance require_spec_mono
      (P : iProp Σ)
      (S : @spec Λ Σ)
      `{!SpecMono S} :
    SpecMono (require P S).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /require /=.
    iIntros "[HP HS]".
    iSplitL "HP"; first done.
    iApply (spec_mono (S := S) Φ Ψ HΦΨ).
    iExact "HS".
  Qed.

  Global Instance spec_exists_spec_mono
      {X : Type}
      (S : X → @spec Λ Σ)
      `{!∀ x, SpecMono (S x)} :
    SpecMono (spec_exists S).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /spec_exists /=.
    iIntros "HS".
    iDestruct "HS" as (x) "HS".
    iExists x.
    iApply (spec_mono (S := S x) Φ Ψ HΦΨ).
    iExact "HS".
  Qed.

  Global Instance spec_if_spec_mono
      (b : bool)
      (S_then S_else : @spec Λ Σ)
      `{!SpecMono S_then, !SpecMono S_else} :
    SpecMono (spec_if b S_then S_else).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    destruct b; rewrite /spec_if /=.
    - apply spec_mono. exact HΦΨ.
    - apply spec_mono. exact HΦΨ.
  Qed.

  Lemma programmed_spec_mono_smoke
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    SpecMono
      (spec_exists
         (λ x,
            require (A x)
              (require (R x)
                (spec_if (cond x)
                  (require (P_then x)
                    (ensure (Q_then x)))
                  (require (P_else x)
                    (ensure (Q_else x))))))).
  Proof.
    apply spec_exists_spec_mono.
    intros x.
    typeclasses eauto.
  Qed.

  Lemma programmed_spec_post_weaken
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ)
      (Φ Ψ : val Λ → iProp Σ)
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v) :
    spec_exists
      (λ x,
         require (A x)
           (require (R x)
             (spec_if (cond x)
               (require (P_then x)
                 (ensure (Q_then x)))
               (require (P_else x)
                 (ensure (Q_else x)))))) Φ
      ⊢
    spec_exists
      (λ x,
         require (A x)
           (require (R x)
             (spec_if (cond x)
               (require (P_then x)
                 (ensure (Q_then x)))
               (require (P_else x)
                 (ensure (Q_else x)))))) Ψ.
  Proof.
    apply spec_mono.
    exact HΦΨ.
  Qed.

End spec_monotone.
