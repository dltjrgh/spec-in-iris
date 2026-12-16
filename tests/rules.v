(** Regression tests for specification algebra and [has_spec] rules. *)
From iris.program_logic Require Import lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec spec.
From spec_in_iris.prelude Require Import options.

Section algebra.
  Context {Λ : language} {Σ : gFunctors}.

  Lemma spec_constructor_mono_smoke (P : iProp Σ) (Q : val Λ → iProp Σ) :
    SpecMono (spec_require P (spec_ensure Q)).
  Proof. typeclasses eauto. Qed.
End algebra.

Section wp_rules.
  Context {Λ : language} `{!irisGS Λ Σ}.

  Lemma has_spec_programmed_if {X : Type} (s : stuckness) (E : coPset)
      (e : expr Λ) (A R P_then P_else : X → iProp Σ) (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x) (spec_ensure (Q_then x)))
               (spec_require (P_else x) (spec_ensure (Q_else x)))))))
    ⊣⊢ (∀ x, A x -∗ R x -∗
          if cond x then P_then x -∗ WP e @ s; E {{ Q_then x }}
          else P_else x -∗ WP e @ s; E {{ Q_else x }})%I.
  Proof.
    rewrite has_spec_exists_require.
    setoid_rewrite has_spec_require.
    setoid_rewrite has_spec_if.
    iSplit; iIntros "H" (x) "HA HR";
      iSpecialize ("H" $! x with "HA HR");
      destruct (cond x); by rewrite has_spec_require_ensure.
  Qed.

  Lemma wp_bind_via_spec (C : expr Λ → expr Λ) `{!LanguageCtx C}
      (s : stuckness) (E : coPset) (e : expr Λ)
      (P : iProp Σ) (Q R : val Λ → iProp Σ) :
    ⊢ ((P -∗ WP e @ s; E {{ Q }}) -∗
       (∀ v, Q v -∗ WP C (of_val v) @ s; E {{ R }}) -∗
       P -∗ WP C e @ s; E {{ R }})%I.
  Proof.
    iIntros "He HC".
    iApply (has_spec_require_ensure s E (C e) P R).
    iApply (has_spec_bind_require_ensure C s E e P Q R with "[He] [HC]").
    - by iApply has_spec_require_ensure.
    - iIntros (v). iApply has_spec_require_ensure. iApply "HC".
  Qed.

  Lemma wp_value_via_spec (s : stuckness) (E : coPset)
      (v : val Λ) (Q : val Λ → iProp Σ) :
    Q v ⊢ WP (of_val v) @ s; E {{ Q }}.
  Proof.
    iIntros "HQ".
    iPoseProof (has_spec_of_val_require_ensure s E v Q) as "Hspec".
    iApply (has_spec_require_ensure s E (of_val v) (Q v) Q with "Hspec HQ").
  Qed.

  Lemma wp_frame_via_spec (s : stuckness) (E : coPset)
      (e : expr Λ) (P R : iProp Σ) (Q : val Λ → iProp Σ) :
    ⊢ (P -∗ WP e @ s; E {{ Q }}) -∗
      (P ∗ R -∗ WP e @ s; E {{ v, Q v ∗ R }}).
  Proof.
    iIntros "Htriple".
    iApply (has_spec_require_ensure s E e (P ∗ R)%I (λ v, (Q v ∗ R)%I)).
    iApply (has_spec_require_ensure_frame s E e P R Q).
    by iApply has_spec_require_ensure.
  Qed.

  Lemma wp_pure_via_spec `{!Inhabited (state Λ)}
      (s : stuckness) (E : coPset) (φ : Prop) (n : nat)
      (e1 e2 : expr Λ) (Φ : val Λ → iProp Σ)
      `{!PureExec φ n e1 e2} (Hφ : φ) :
    WP e2 @ s; E {{ Φ }} ⊢ WP e1 @ s; E {{ Φ }}.
  Proof.
    rewrite -!has_spec_ensure.
    iApply (has_spec_pure s E φ n e1 e2 (spec_ensure Φ) Hφ).
  Qed.
End wp_rules.
