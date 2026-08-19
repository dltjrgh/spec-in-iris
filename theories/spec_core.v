From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.prelude Require Import options.

Section spec_core.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Record spec := Spec {
    spec_predicate :> (val Λ → iProp Σ) → iProp Σ
  }.

  Definition has_spec
      (st : stuckness) (E : coPset)
      (e : expr Λ) (S : spec) : iProp Σ :=
    (∀ Φ : val Λ → iProp Σ,
        S Φ -∗ WP e @ st; E {{ Φ }})%I.

  Definition ensure (Q : val Λ → iProp Σ) : spec :=
    Spec (λ Φ, (∀ v, Q v -∗ Φ v)%I).

  Definition require (P : iProp Σ) (S : spec) : spec :=
    Spec (λ Φ, (P ∗ S Φ)%I).

  Lemma has_spec_require_ensure_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e (require P (ensure Q))
      ⊣⊢
    (P -∗ WP e @ st; E {{ Q }}).
  Proof.
    rewrite /has_spec /require /ensure /=.
    iSplit.
    - iIntros "Hs HP".
      iApply ("Hs" $! Q).
      iSplitL "HP"; first done.
      iIntros (v) "HQ".
      iExact "HQ".
    - iIntros "Htriple" (Φ) "[HP HK]".
      iDestruct ("Htriple" with "HP") as "Hwp".
      iApply (wp_wand with "Hwp").
      iIntros (v) "HQ".
      iApply ("HK" with "HQ").
  Qed.

End spec_core.
