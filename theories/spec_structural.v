From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import spec_core spec_family.
From spec_in_iris.prelude Require Import options.

Section spec_structural.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_require_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (S : @spec Λ Σ) :
    has_spec st E e (require P S)
      ⊣⊢
    (P -∗ has_spec st E e S).
  Proof.
    rewrite /has_spec /require /=.
    iSplit.
    - iIntros "H HP" (Φ) "HS".
      iApply ("H" $! Φ).
      iFrame.
    - iIntros "H" (Φ) "[HP HS]".
      iDestruct ("H" with "HP") as "H".
      iApply ("H" $! Φ).
      iExact "HS".
  Qed.

  Lemma has_spec_ensure_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e (ensure Q)
      ⊣⊢
    WP e @ st; E {{ Q }}.
  Proof.
    rewrite /has_spec /ensure /=.
    iSplit.
    - iIntros "H".
      iApply ("H" $! Q).
      iIntros (v) "HQ".
      iExact "HQ".
    - iIntros "HWP" (Φ) "HK".
      iApply (wp_wand with "HWP").
      iIntros (v) "HQ".
      iApply ("HK" with "HQ").
  Qed.

  Lemma has_spec_dependent_require_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (K : X → @spec Λ Σ) :
    has_spec st E e
      (spec_exists
         (λ x, require (A x) (K x)))
      ⊣⊢
    (∀ x, A x -∗ has_spec st E e (K x)).
  Proof.
    rewrite has_spec_exists_iff.
    iSplit.
    - iIntros "H" (x).
      rewrite -has_spec_require_iff.
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite has_spec_require_iff.
      iApply ("H" $! x).
  Qed.

  Lemma has_spec_require_ensure_structural
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e (require P (ensure Q))
      ⊣⊢
    (P -∗ WP e @ st; E {{ Q }}).
  Proof.
    rewrite has_spec_require_iff.
    rewrite has_spec_ensure_iff.
    done.
  Qed.

End spec_structural.
