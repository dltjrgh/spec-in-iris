From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import spec_core spec_family.
From spec_in_iris.prelude Require Import options.

Section spec_refinement.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_refines
      (S T : @spec Λ Σ) : Prop :=
    ∀ Φ : val Λ → iProp Σ, T Φ ⊢ S Φ.

  Lemma spec_refines_refl
      (S : @spec Λ Σ) :
    spec_refines S S.
  Proof.
    intros Φ.
    done.
  Qed.

  Lemma spec_refines_trans
      (S T U : @spec Λ Σ) :
    spec_refines S T →
    spec_refines T U →
    spec_refines S U.
  Proof.
    intros HST HTU Φ.
    iIntros "HU".
    iApply (HST Φ).
    iApply (HTU Φ).
    iExact "HU".
  Qed.

End spec_refinement.

Section has_spec_refinement.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_refines
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S T : @spec Λ Σ)
      (HST : spec_refines S T) :
    has_spec st E e S
      ⊢
    has_spec st E e T.
  Proof.
    rewrite /has_spec.
    iIntros "HS" (Φ) "HT".
    iApply ("HS" $! Φ).
    iApply (HST Φ).
    iExact "HT".
  Qed.

  Lemma require_refines
      (P P' : iProp Σ)
      (S T : @spec Λ Σ)
      (Hpre : P' ⊢ P)
      (HST : spec_refines S T) :
    spec_refines
      (require P S)
      (require P' T).
  Proof.
    intros Φ.
    rewrite /require /=.
    iIntros "[HP' HT]".
    iSplitL "HP'".
    - iApply Hpre.
      iExact "HP'".
    - iApply (HST Φ).
      iExact "HT".
  Qed.

  Lemma ensure_refines
      (Q Q' : val Λ → iProp Σ)
      (Hpost : ∀ v, Q v ⊢ Q' v) :
    spec_refines
      (ensure Q)
      (ensure Q').
  Proof.
    intros Φ.
    rewrite /ensure /=.
    iIntros "HK" (v) "HQ".
    iApply ("HK" $! v).
    iApply (Hpost v).
    iExact "HQ".
  Qed.

  Lemma spec_exists_refines
      {X : Type}
      (S T : X → @spec Λ Σ)
      (Hfam : ∀ x, spec_refines (S x) (T x)) :
    spec_refines
      (spec_exists S)
      (spec_exists T).
  Proof.
    intros Φ.
    rewrite /spec_exists /=.
    iIntros "HT".
    iDestruct "HT" as (x) "HT".
    iExists x.
    iApply (Hfam x Φ).
    iExact "HT".
  Qed.

  Lemma require_ensure_refines
      (P P' : iProp Σ)
      (Q Q' : val Λ → iProp Σ)
      (Hpre : P' ⊢ P)
      (Hpost : ∀ v, Q v ⊢ Q' v) :
    spec_refines
      (require P (ensure Q))
      (require P' (ensure Q')).
  Proof.
    apply require_refines; first exact Hpre.
    apply ensure_refines.
    exact Hpost.
  Qed.

  Lemma has_spec_require_ensure_consequence
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P P' : iProp Σ)
      (Q Q' : val Λ → iProp Σ)
      (Hpre : P' ⊢ P)
      (Hpost : ∀ v, Q v ⊢ Q' v) :
    has_spec st E e (require P (ensure Q))
      ⊢
    has_spec st E e (require P' (ensure Q')).
  Proof.
    apply has_spec_refines.
    apply require_ensure_refines; assumption.
  Qed.

End has_spec_refinement.
