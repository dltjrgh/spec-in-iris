(** Regression tests for the persistent [has_spec] API. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec persistent spec.
From spec_in_iris.prelude Require Import options.

Section persistent_has_spec.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Implicit Types S : spec Λ Σ.
  Implicit Types Φ Ψ : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma persistent_has_spec_persistent_smoke s E e S :
    Persistent (persistent_has_spec s E e S).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_mono_proper_smoke s E e :
    Proper ((⊑) ==> (⊢)) (persistent_has_spec s E e).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_proper_smoke s E e :
    Proper ((≡) ==> (⊣⊢)) (persistent_has_spec s E e).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_reuse_smoke s E e S Φ Ψ :
    persistent_has_spec s E e S
    ⊢ S Φ -∗ S Ψ -∗ WP e @ s; E {{ Φ }} ∗ WP e @ s; E {{ Ψ }}.
  Proof.
    iIntros "#Hspec HSΦ HSΨ".
    iSplitL "HSΦ"; by iApply persistent_has_spec_apply.
  Qed.

  Lemma persistent_has_spec_of_val_smoke s E (v : val Λ) :
    ⊢ persistent_has_spec s E (of_val v) (spec_ret v).
  Proof.
    apply persistent_has_spec_of_provable, has_spec_of_val.
  Qed.

  Lemma persistent_dependent_apply_smoke {X : Type} s E e
      (A : X → iProp Σ) (Q : X → val Λ → iProp Σ) :
    persistent_has_spec s E e
      (spec_exists (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊢ (∀ x : X, A x -∗ WP e @ s; E {{ Q x }})%I.
  Proof.
    rewrite persistent_has_spec_exists_require_ensure.
    iIntros "#H" (x) "HA". iApply ("H" $! x with "HA").
  Qed.

  Lemma persistent_dependent_residual_smoke {X : Type} s E e
      (A : X → iProp Σ) (S : X → spec Λ Σ) :
    persistent_has_spec s E e (spec_exists (λ x, spec_require (A x) (S x)))
    ⊢ (∀ x : X, A x -∗ has_spec s E e (S x))%I.
  Proof.
    rewrite persistent_has_spec_exists.
    iIntros "#H" (x) "HA".
    iDestruct ("H" $! x) as "Hx".
    iDestruct (persistent_has_spec_elim with "Hx") as "Hraw".
    rewrite has_spec_require.
    iApply ("Hraw" with "HA").
  Qed.

  Lemma persistent_dependent_reuse_smoke {X : Type} s E e
      (A : X → iProp Σ) (Q : X → val Λ → iProp Σ)
      (x1 x2 : X) (R : iProp Σ) :
    persistent_has_spec s E e
      (spec_exists (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊢ A x1 -∗ A x2 -∗ R -∗
      (WP e @ s; E {{ Q x1 }} ∗ (WP e @ s; E {{ Q x2 }} ∗ R))%I.
  Proof.
    rewrite persistent_has_spec_exists_require_ensure.
    iIntros "#H H1 H2 HR".
    iSplitL "H1"; first by iApply ("H" $! x1).
    iSplitL "H2"; first by iApply ("H" $! x2).
    iExact "HR".
  Qed.
End persistent_has_spec.
