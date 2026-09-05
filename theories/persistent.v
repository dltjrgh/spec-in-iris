(** Persistent closure of the resource-sensitive [has_spec] judgment. *)
From iris.program_logic Require Import lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec spec.
From spec_in_iris.prelude Require Import options.


Section persistent_has_spec.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Implicit Types S T : spec Λ Σ.
  Implicit Types P : iProp Σ.
  Implicit Types Φ Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  (** [persistent_has_spec] is exactly the persistent closure of [has_spec].
      The underlying [has_spec] judgment remains resource-sensitive. *)
  Definition persistent_has_spec
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) : iProp Σ :=
    (□ has_spec s E e S)%I.

  Global Instance persistent_has_spec_persistent
      s E e S :
    Persistent (persistent_has_spec s E e S).
  Proof. apply _. Qed.

  Lemma persistent_has_spec_elim
      s E e S :
    persistent_has_spec s E e S
    ⊢ has_spec s E e S.
  Proof.
    rewrite /persistent_has_spec.
    iIntros "#Hspec".
    iExact "Hspec".
  Qed.

  Lemma persistent_has_spec_apply
      s E e S Φ :
    persistent_has_spec s E e S
    ⊢ S Φ -∗ WP e @ s; E {{ Φ }}.
  Proof.
    iIntros "Hspec HS".
    iDestruct (persistent_has_spec_elim with "Hspec") as "Hspec".
    iApply ("Hspec" $! Φ).
    iExact "HS".
  Qed.

  Lemma persistent_has_spec_of_provable
      s E e S :
    (⊢ has_spec s E e S) →
    ⊢ persistent_has_spec s E e S.
  Proof.
    intros Hspec.
    rewrite /persistent_has_spec.
    iModIntro.
    iApply Hspec.
  Qed.

  Lemma persistent_has_spec_mono
      s E e S T
      (HST : S ⊑ T) :
    persistent_has_spec s E e S
    ⊢ persistent_has_spec s E e T.
  Proof.
    rewrite /persistent_has_spec.
    iIntros "#Hspec".
    iModIntro.
    iApply (has_spec_mono with "Hspec").
    exact HST.
  Qed.

  Global Instance persistent_has_spec_mono_proper s E e :
    Proper ((⊑) ==> (⊢)) (persistent_has_spec s E e).
  Proof.
    intros S T HST.
    apply persistent_has_spec_mono.
    exact HST.
  Qed.

  Global Instance persistent_has_spec_proper s E e :
    Proper ((≡) ==> (⊣⊢)) (persistent_has_spec s E e).
  Proof.
    intros S T [HST HTS].
    iSplit.
    - iIntros "HS".
      iApply (persistent_has_spec_mono with "HS").
      exact HST.
    - iIntros "HT".
      iApply (persistent_has_spec_mono with "HT").
      exact HTS.
  Qed.

  Lemma persistent_has_spec_require_ensure
      s E e P Q :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊣⊢
    □ (P -∗ WP e @ s; E {{ Q }}).
  Proof.
    rewrite /persistent_has_spec has_spec_require_ensure.
    done.
  Qed.
End persistent_has_spec.

Section persistent_has_spec_family.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma persistent_has_spec_exists
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (S : X → spec Λ Σ) :
    persistent_has_spec s E e (spec_exists S)
    ⊣⊢
    (∀ x : X, persistent_has_spec s E e (S x))%I.
  Proof.
    rewrite /persistent_has_spec has_spec_exists.
    iSplit.
    - iIntros "#H" (x).
      iModIntro.
      iApply ("H" $! x).
    - iIntros "#H".
      iModIntro.
      iIntros (x).
      iApply ("H" $! x).
  Qed.

  Lemma persistent_has_spec_exists_require_ensure
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊣⊢
    (∀ x : X, □ (A x -∗ WP e @ s; E {{ Q x }}))%I.
  Proof.
    rewrite persistent_has_spec_exists.
    iSplit.
    - iIntros "H" (x).
      rewrite -persistent_has_spec_require_ensure.
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite persistent_has_spec_require_ensure.
      iApply ("H" $! x).
  Qed.
End persistent_has_spec_family.
