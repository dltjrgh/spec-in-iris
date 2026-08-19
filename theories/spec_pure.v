From iris.program_logic Require Import lifting.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_structural
  spec_algebra.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section spec_pure.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_pure_exec
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e1 e2 : expr Λ)
      (S : @spec Λ Σ)
      (Hexec : PureExec φ n e1 e2)
      (Hφ : φ) :
    ⊢ has_spec st E e2 S -∗
      has_spec st E e1 S.
  Proof.
    rewrite /has_spec.
    iIntros "Hspec" (Φ) "HS".
    iApply
      (wp_pure_step_later
         st E e1 e2 φ n Φ
         Hexec Hφ).
    iNext n.
    iIntros "_".
    iApply ("Hspec" $! Φ with "HS").
  Qed.

  Lemma has_spec_pure_to_val
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e : expr Λ)
      (v : val Λ)
      (Hexec : PureExec φ n e (of_val v))
      (Hφ : φ) :
    ⊢ has_spec st E e (spec_ret v).
  Proof.
    iApply
      (has_spec_pure_exec
         st E φ n
         e (of_val v)
         (spec_ret v)
         Hexec Hφ).
    iApply has_spec_of_val_ret.
  Qed.

  Lemma wp_pure_via_has_spec
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e1 e2 : expr Λ)
      (Φ : val Λ → iProp Σ)
      (Hexec : PureExec φ n e1 e2)
      (Hφ : φ) :
    WP e2 @ st; E {{ Φ }}
      ⊢
    WP e1 @ st; E {{ Φ }}.
  Proof.
    rewrite -!has_spec_ensure_iff.
    iApply
      (has_spec_pure_exec
         st E φ n e1 e2
         (ensure Φ)
         Hexec Hφ).
  Qed.

End spec_pure.
