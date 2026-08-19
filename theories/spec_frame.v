From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_refinement
  spec_monotone
  spec_algebra.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section spec_frame.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_frame
      (R : iProp Σ)
      (S : @spec Λ Σ) : @spec Λ Σ :=
    Spec (λ Φ,
      (R ∗ S (λ v, R -∗ Φ v))%I).

  Global Instance spec_frame_spec_mono
      (R : iProp Σ)
      (S : @spec Λ Σ)
      `{!SpecMono S} :
    SpecMono (spec_frame R S).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /spec_frame /=.
    iIntros "[HR HS]".
    iSplitL "HR"; first done.
    iApply (spec_mono
      (S := S)
      (λ v, R -∗ Φ v)
      (λ v, R -∗ Ψ v)).
    - intros v.
      iIntros "HK HR'".
      iApply (HΦΨ v).
      iApply ("HK" with "HR'").
    - iExact "HS".
  Qed.

  Lemma spec_frame_refines
      (R : iProp Σ)
      (S T : @spec Λ Σ)
      (HST : spec_refines S T) :
    spec_refines
      (spec_frame R S)
      (spec_frame R T).
  Proof.
    intros Φ.
    rewrite /spec_frame /=.
    iIntros "[HR HT]".
    iSplitL "HR"; first done.
    iApply (HST (λ v, R -∗ Φ v)).
    iExact "HT".
  Qed.

  Lemma spec_frame_equiv
      (R : iProp Σ)
      (S T : @spec Λ Σ) :
    spec_equiv S T →
    spec_equiv
      (spec_frame R S)
      (spec_frame R T).
  Proof.
    intros [HST HTS].
    split.
    - apply spec_frame_refines.
      exact HST.
    - apply spec_frame_refines.
      exact HTS.
  Qed.

End spec_frame.

Section has_spec_frame.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_frame
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (R : iProp Σ)
      (S : @spec Λ Σ) :
    ⊢ has_spec st E e S -∗
      has_spec st E e (spec_frame R S).
  Proof.
    rewrite /has_spec /spec_frame /=.
    iIntros "Hspec" (Φ) "[HR HS]".
    iApply (wp_frame_wand with "HR").
    iApply ("Hspec" $! (λ v, R -∗ Φ v)).
    iExact "HS".
  Qed.

  Lemma spec_frame_require_ensure_equiv
      (R P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    spec_equiv
      (spec_frame R
        (require P (ensure Q)))
      (require (P ∗ R)
        (ensure (λ v, Q v ∗ R))).
  Proof.
    split; intros Φ;
      rewrite /spec_frame /require /ensure /=.
    - iIntros "[[HP HR] HK]".
      iSplitL "HR"; first done.
      iSplitL "HP"; first done.
      iIntros (v) "HQ HR'".
      iApply ("HK" $! v).
      iFrame.
    - iIntros "[HR [HP HK]]".
      iSplitL "HP HR"; first iFrame.
      iIntros (v) "[HQ HR']".
      iApply ("HK" $! v with "HQ HR'").
  Qed.

  Lemma has_spec_require_ensure_frame
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P R : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ⊢ has_spec st E e
         (require P (ensure Q))
       -∗
       has_spec st E e
         (require (P ∗ R)
           (ensure (λ v, Q v ∗ R))).
  Proof.
    iIntros "Hspec".
    iPoseProof
      (has_spec_frame
         st E e R
         (require P (ensure Q))
         with "Hspec")
      as "Hframe".
    destruct
      (spec_frame_require_ensure_equiv R P Q)
      as [Href _].
    iApply (has_spec_refines with "Hframe").
    exact Href.
  Qed.

  Lemma wp_frame_via_has_spec
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P R : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ⊢ (P -∗ WP e @ st; E {{ Q }}) -∗
       (P ∗ R -∗
        WP e @ st; E {{ v, Q v ∗ R }}).
  Proof.
    iIntros "Htriple".
    iApply (has_spec_require_ensure_iff
      st E e (P ∗ R) (λ v, Q v ∗ R)).
    iApply (has_spec_require_ensure_frame
      st E e P R Q).
    iApply (has_spec_require_ensure_iff
      st E e P Q).
    iExact "Htriple".
  Qed.

  Lemma spec_frame_mono_smoke
      (R P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    SpecMono
      (spec_frame R
        (require P (ensure Q))).
  Proof.
    typeclasses eauto.
  Qed.

End has_spec_frame.
