(** Regression tests for specification algebra and [has_spec] rules. *)
From iris.bi Require Import telescopes.
From iris.program_logic Require Import atomic lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import atomic has_spec spec.
From spec_in_iris.prelude Require Import options.

Section algebra.
  Context {Λ : language} {Σ : gFunctors}.

  Lemma spec_bind_ret_l_smoke
      (v : val Λ)
      (k : val Λ → spec Λ Σ) :
    spec_bind (spec_ret v) k ≡ k v.
  Proof. apply spec_bind_ret_l. Qed.

  Lemma spec_bind_ret_r_smoke
      (S : spec Λ Σ)
      `{!SpecMono S} :
    spec_bind S (λ v, spec_ret v) ≡ S.
  Proof. apply spec_bind_ret_r; typeclasses eauto. Qed.

  Lemma spec_bind_assoc_smoke
      (S : spec Λ Σ)
      (k l : val Λ → spec Λ Σ) :
    spec_bind (spec_bind S k) l
    ≡ spec_bind S (λ v, spec_bind (k v) l).
  Proof. apply spec_bind_assoc. Qed.

  Lemma spec_constructor_mono_smoke
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    SpecMono (spec_require P (spec_ensure Q)).
  Proof. typeclasses eauto. Qed.
End algebra.

Section programmed_if.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_programmed_if
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_require (R x)
                (spec_if (cond x)
                  (spec_require (P_then x)
                    (spec_ensure (Q_then x)))
                  (spec_require (P_else x)
                    (spec_ensure (Q_else x)))))))
      ⊣⊢
    (∀ x,
       A x -∗
       R x -∗
       (if cond x
        then P_then x -∗ WP e @ s; E {{ Q_then x }}
        else P_else x -∗ WP e @ s; E {{ Q_else x }}))%I.
  Proof.
    rewrite has_spec_exists_require.
    iSplit.
    - iIntros "H" (x) "HA HR".
      iDestruct ("H" $! x with "HA") as "H".
      iDestruct (has_spec_require with "H") as "H".
      iDestruct ("H" with "HR") as "H".
      iDestruct (has_spec_if with "H") as "H".
      destruct (cond x);
        iDestruct (has_spec_require with "H") as "H";
        iIntros "HP";
        iDestruct ("H" with "HP") as "H";
        iDestruct (has_spec_ensure with "H") as "H";
        iExact "H".
    - iIntros "H" (x) "HA".
      rewrite has_spec_require.
      iIntros "HR".
      iDestruct ("H" $! x with "HA HR") as "H".
      rewrite has_spec_if.
      destruct (cond x);
        rewrite has_spec_require;
        iIntros "HP";
        rewrite has_spec_ensure;
        iApply ("H" with "HP").
  Qed.
End programmed_if.

Section wp_rules.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma wp_bind_via_spec
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    ⊢ ((P -∗ WP e @ s; E {{ Q }}) -∗
       (∀ v, Q v -∗ WP C (of_val v) @ s; E {{ R }}) -∗
       P -∗ WP C e @ s; E {{ R }})%I.
  Proof.
    iIntros "He HC".
    iApply (has_spec_require_ensure s E (C e) P R).
    iApply (has_spec_bind_require_ensure C s E e P Q R
      with "[He] [HC]").
    - iApply (has_spec_require_ensure s E e P Q).
      iExact "He".
    - iIntros (v).
      iApply (has_spec_require_ensure s E (C (of_val v)) (Q v) R).
      iApply ("HC" $! v).
  Qed.

  Lemma wp_value_via_spec
      (s : stuckness) (E : coPset)
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    Q v ⊢ WP (of_val v) @ s; E {{ Q }}.
  Proof.
    iIntros "HQ".
    iPoseProof (has_spec_of_val_require_ensure s E v Q) as "Hspec".
    iApply (has_spec_require_ensure
      s E (of_val v) (Q v) Q with "Hspec HQ").
  Qed.

  Lemma wp_frame_via_spec
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P R : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ⊢ (P -∗ WP e @ s; E {{ Q }}) -∗
       (P ∗ R -∗ WP e @ s; E {{ v, Q v ∗ R }}).
  Proof.
    iIntros "Htriple".
    iApply (has_spec_require_ensure
      s E e (P ∗ R)%I (λ v, (Q v ∗ R)%I)).
    iApply (has_spec_require_ensure_frame s E e P R Q).
    iApply (has_spec_require_ensure s E e P Q).
    iExact "Htriple".
  Qed.

  Lemma wp_pure_via_spec
      `{!Inhabited (state Λ)}
      (s : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e1 e2 : expr Λ)
      (Φ : val Λ → iProp Σ)
      `{!PureExec φ n e1 e2}
      (Hφ : φ) :
    WP e2 @ s; E {{ Φ }} ⊢ WP e1 @ s; E {{ Φ }}.
  Proof.
    rewrite -!has_spec_ensure.
    iApply (has_spec_pure s E φ n e1 e2 (spec_ensure Φ) Hφ).
  Qed.
End wp_rules.

Section atomic_rules.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Lemma atomic_wp_mask_weaken_via_spec
      (e : expr Λ)
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    atomic_wp e E1 α β POST f
    ⊢ atomic_wp e E2 α β POST f.
  Proof.
    rewrite -!has_spec_atomic.
    apply has_spec_atomic_mask_weaken.
    exact HE.
  Qed.
End atomic_rules.
