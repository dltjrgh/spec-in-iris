From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import spec_core.
From spec_in_iris.prelude Require Import options.

Section spec_family.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Definition spec_exists {X : Type}
      (S : X → @spec Λ Σ) : @spec Λ Σ :=
    Spec (λ Φ, (∃ x : X, S x Φ)%I).

  Lemma has_spec_exists_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S : X → @spec Λ Σ) :
    has_spec st E e (spec_exists S)
      ⊣⊢
    (∀ x : X, has_spec st E e (S x)).
  Proof.
    rewrite /has_spec /spec_exists /=.
    iSplit.
    - iIntros "H" (x Φ) "HS".
      iApply ("H" $! Φ).
      iExists x.
      iExact "HS".
    - iIntros "H" (Φ) "HS".
      iDestruct "HS" as (x) "HS".
      iApply ("H" $! x Φ).
      iExact "HS".
  Qed.

  Lemma has_spec_dependent_require_ensure_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    has_spec st E e
      (spec_exists
         (λ x, require (A x) (ensure (Q x))))
      ⊣⊢
    (∀ x, A x -∗ WP e @ st; E {{ Q x }}).
  Proof.
    rewrite has_spec_exists_iff.
    iSplit.
    - iIntros "H" (x).
      rewrite -has_spec_require_ensure_iff.
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite has_spec_require_ensure_iff.
      iApply ("H" $! x).
  Qed.

End spec_family.
