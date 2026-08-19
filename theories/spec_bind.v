From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core spec_refinement spec_monotone.
From spec_in_iris.prelude Require Import options.

Section spec_bind.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_bind
      (S : @spec Λ Σ)
      (K : val Λ → @spec Λ Σ) : @spec Λ Σ :=
    Spec (λ Φ, S (λ v, K v Φ)).

  Global Instance spec_bind_spec_mono
      (S : @spec Λ Σ)
      (K : val Λ → @spec Λ Σ)
      `{!SpecMono S, !∀ v, SpecMono (K v)} :
    SpecMono (spec_bind S K).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /spec_bind /=.
    iIntros "HS".
    iApply (spec_mono
      (S := S)
      (λ v, K v Φ)
      (λ v, K v Ψ)).
    - intros v.
      apply (spec_mono (S := K v)).
      exact HΦΨ.
    - iExact "HS".
  Qed.

  Lemma spec_bind_refines_outer
      (S1 S2 : @spec Λ Σ)
      (K : val Λ → @spec Λ Σ)
      (HS : spec_refines S1 S2) :
    spec_refines
      (spec_bind S1 K)
      (spec_bind S2 K).
  Proof.
    intros Φ.
    rewrite /spec_bind /=.
    apply HS.
  Qed.

  Lemma spec_bind_refines_cont
      (S : @spec Λ Σ)
      (K1 K2 : val Λ → @spec Λ Σ)
      `{!SpecMono S}
      (HK : ∀ v, spec_refines (K1 v) (K2 v)) :
    spec_refines
      (spec_bind S K1)
      (spec_bind S K2).
  Proof.
    intros Φ.
    rewrite /spec_bind /=.
    apply spec_mono.
    intros v.
    apply HK.
  Qed.

  Lemma spec_bind_refines
      (S1 S2 : @spec Λ Σ)
      (K1 K2 : val Λ → @spec Λ Σ)
      `{!SpecMono S1}
      (HS : spec_refines S1 S2)
      (HK : ∀ v, spec_refines (K1 v) (K2 v)) :
    spec_refines
      (spec_bind S1 K1)
      (spec_bind S2 K2).
  Proof.
    eapply spec_refines_trans.
    - eapply spec_bind_refines_cont.
      + typeclasses eauto.
      + exact HK.
    - apply spec_bind_refines_outer.
      exact HS.
  Qed.

End spec_bind.

Section has_spec_bind.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_bind_ctx
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S : @spec Λ Σ)
      (K : val Λ → @spec Λ Σ) :
    ⊢ (has_spec st E e S -∗
     (∀ v,
        has_spec st E
          (C (of_val v))
          (K v)) -∗
     has_spec st E
       (C e)
       (spec_bind S K))%I.
  Proof.
    rewrite /has_spec /spec_bind /=.
    iIntros "He HC" (Φ) "HS".

    iApply (wp_bind C).

    iApply (wp_wand with "[He HS]").
    - iApply ("He" $! (λ v, K v Φ)).
      iExact "HS".
    - iIntros (v) "HK".
      iApply ("HC" $! v Φ).
      iExact "HK".
  Qed.

  Lemma spec_bind_require_ensure_refines
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    spec_refines
      (spec_bind
         (require P (ensure Q))
         (λ v,
            require (Q v) (ensure R)))
      (require P (ensure R)).
  Proof.
    intros Φ.
    rewrite /spec_bind /require /ensure /=.
    iIntros "[HP HR]".
    iSplitL "HP"; first done.
    iIntros (v) "HQ".
    iSplitL "HQ"; first done.
    iExact "HR".
  Qed.

  Lemma has_spec_bind_require_ensure
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    ⊢ (has_spec st E e
       (require P (ensure Q)) -∗
     (∀ v,
        has_spec st E
          (C (of_val v))
          (require (Q v) (ensure R))) -∗
     has_spec st E
       (C e)
       (require P (ensure R)))%I.
  Proof.
    iIntros "He HC".

    iPoseProof
      (has_spec_bind_ctx
         C st E e
         (require P (ensure Q))
         (λ v, require (Q v) (ensure R))
         with "He HC")
      as "Hbind".

    iApply (has_spec_refines with "Hbind").
    apply spec_bind_require_ensure_refines.
  Qed.

  Lemma wp_bind_via_has_spec
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    ⊢ ((P -∗ WP e @ st; E {{ Q }}) -∗
     (∀ v,
        Q v -∗
        WP C (of_val v) @ st; E {{ R }}) -∗
     P -∗
     WP C e @ st; E {{ R }})%I.
  Proof.
    iIntros "He HC".
    iApply (has_spec_require_ensure_iff st E (C e) P R).
    iApply (has_spec_bind_require_ensure C st E e P Q R
      with "[He] [HC]").
    - iApply (has_spec_require_ensure_iff st E e P Q).
      iExact "He".
    - iIntros (v).
      iApply (has_spec_require_ensure_iff
        st E (C (of_val v)) (Q v) R).
      iApply ("HC" $! v).
  Qed.

  Lemma spec_bind_mono_smoke
      (P : iProp Σ)
      (Q : val Λ → iProp Σ)
      (R : val Λ → val Λ → iProp Σ) :
    SpecMono
      (spec_bind
         (require P (ensure Q))
         (λ v,
            require (Q v)
              (ensure (R v)))).
  Proof.
    typeclasses eauto.
  Qed.

End has_spec_bind.
