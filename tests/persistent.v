(** Regression tests for the persistent [has_spec] API. *)
From iris.program_logic Require Import lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec persistent spec.
From spec_in_iris.prelude Require Import options.


Section persistent_has_spec.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Implicit Types S T : spec Λ Σ.
  Implicit Types P : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma persistent_has_spec_persistent_smoke
      s E e S :
    Persistent (persistent_has_spec s E e S).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_elim_smoke
      s E e S :
    persistent_has_spec s E e S
    ⊢ has_spec s E e S.
  Proof. apply persistent_has_spec_elim. Qed.

  Lemma persistent_has_spec_apply_smoke
      s E e S Φ :
    persistent_has_spec s E e S
    ⊢ S Φ -∗ WP e @ s; E {{ Φ }}.
  Proof. apply persistent_has_spec_apply. Qed.

  Lemma persistent_has_spec_reuse_smoke
      s E e S Φ Ψ :
    persistent_has_spec s E e S
    ⊢ S Φ -∗ S Ψ -∗
      WP e @ s; E {{ Φ }} ∗
      WP e @ s; E {{ Ψ }}.
  Proof.
    iIntros "#Hspec HSΦ HSΨ".
    iSplitL "HSΦ".
    - iApply (persistent_has_spec_apply with "Hspec HSΦ").
    - iApply (persistent_has_spec_apply with "Hspec HSΨ").
  Qed.

  Lemma persistent_has_spec_of_val_smoke
      s E (v : val Λ) :
    ⊢ persistent_has_spec s E
         (of_val v)
         (spec_ret v).
  Proof.
    apply persistent_has_spec_of_provable.
    apply has_spec_of_val.
  Qed.

  Lemma persistent_has_spec_mono_smoke
      s E e S T
      (HST : S ⊑ T) :
    persistent_has_spec s E e S
    ⊢ persistent_has_spec s E e T.
  Proof.
    apply persistent_has_spec_mono.
    exact HST.
  Qed.

  Lemma persistent_has_spec_mono_proper_smoke
      s E e :
    Proper ((⊑) ==> (⊢)) (persistent_has_spec s E e).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_proper_smoke
      s E e :
    Proper ((≡) ==> (⊣⊢)) (persistent_has_spec s E e).
  Proof. typeclasses eauto. Qed.

  Lemma persistent_has_spec_require_ensure_smoke
      s E e P Q :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊣⊢
    □ (P -∗ WP e @ s; E {{ Q }}).
  Proof. apply persistent_has_spec_require_ensure. Qed.
End persistent_has_spec.
