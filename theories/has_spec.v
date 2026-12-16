(** The [has_spec] judgment and its weakest-precondition rules. *)
From iris.program_logic Require Import lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import spec.
From spec_in_iris.prelude Require Import options.

Section has_spec_core.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Implicit Types S : spec Λ Σ.
  Implicit Types P : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Definition has_spec s E e S : iProp Σ :=
    (∀ Φ : val Λ → iProp Σ, S Φ -∗ WP e @ s; E {{ Φ }})%I.

  Lemma has_spec_require s E e P S :
    has_spec s E e (spec_require P S) ⊣⊢ (P -∗ has_spec s E e S).
  Proof.
    rewrite /has_spec /spec_require /=. iSplit.
    - iIntros "H HP" (Φ) "HS". iApply ("H" $! Φ). iFrame.
    - iIntros "H" (Φ) "[HP HS]". iApply ("H" with "HP HS").
  Qed.

  Lemma has_spec_ensure s E e Q :
    has_spec s E e (spec_ensure Q) ⊣⊢ WP e @ s; E {{ Q }}.
  Proof.
    rewrite /has_spec /spec_ensure /=. iSplit.
    - iIntros "H". iApply ("H" $! Q). iIntros (v) "$".
    - iIntros "Hwp" (Φ) "HK". iApply (wp_wand with "Hwp HK").
  Qed.

  Lemma has_spec_require_ensure s E e P Q :
    has_spec s E e (spec_require P (spec_ensure Q))
    ⊣⊢ (P -∗ WP e @ s; E {{ Q }}).
  Proof. by rewrite has_spec_require has_spec_ensure. Qed.

  Lemma has_spec_exists {X : Type} s E e (S : X → spec Λ Σ) :
    has_spec s E e (spec_exists S) ⊣⊢ (∀ x : X, has_spec s E e (S x)).
  Proof.
    rewrite /has_spec /spec_exists /=. iSplit.
    - iIntros "H" (x Φ) "HS". iApply ("H" $! Φ). by iExists x.
    - iIntros "H" (Φ) "[%x HS]". iApply ("H" $! x Φ with "HS").
  Qed.

  Lemma has_spec_exists_require {X : Type} s E e
      (A : X → iProp Σ) (k : X → spec Λ Σ) :
    has_spec s E e (spec_exists (λ x, spec_require (A x) (k x)))
    ⊣⊢ (∀ x, A x -∗ has_spec s E e (k x)).
  Proof.
    rewrite has_spec_exists. by setoid_rewrite has_spec_require.
  Qed.

  Lemma has_spec_exists_require_ensure {X : Type} s E e
      (A : X → iProp Σ) (Q : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊣⊢ (∀ x, A x -∗ WP e @ s; E {{ Q x }}).
  Proof.
    rewrite has_spec_exists. by setoid_rewrite has_spec_require_ensure.
  Qed.

  Lemma has_spec_if s E e (b : bool) S_then S_else :
    has_spec s E e (spec_if b S_then S_else)
    ⊣⊢ (if b then has_spec s E e S_then else has_spec s E e S_else).
  Proof. destruct b; done. Qed.

  Lemma has_spec_exists_require_if {X : Type} s E e
      (A : X → iProp Σ) (cond : X → bool)
      (S_then S_else : X → spec Λ Σ) :
    has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_if (cond x) (S_then x) (S_else x))))
    ⊣⊢ (∀ x, A x -∗
          if cond x then has_spec s E e (S_then x)
          else has_spec s E e (S_else x))%I.
  Proof.
    rewrite has_spec_exists_require. by setoid_rewrite has_spec_if.
  Qed.
End has_spec_core.

Section has_spec_refinement.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Implicit Types S T : spec Λ Σ.
  Implicit Types P : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma has_spec_mono s E e S T (HST : S ⊑ T) :
    has_spec s E e S ⊢ has_spec s E e T.
  Proof.
    rewrite /has_spec. iIntros "HS" (Φ) "HT".
    iApply ("HS" $! Φ). by iApply (HST Φ).
  Qed.

  Global Instance has_spec_mono_proper s E e :
    Proper ((⊑) ==> (⊢)) (has_spec s E e).
  Proof. intros S T. apply has_spec_mono. Qed.

  Global Instance has_spec_proper s E e :
    Proper ((≡) ==> (⊣⊢)) (has_spec s E e).
  Proof.
    intros S T [HST HTS].
    iSplit; by iApply has_spec_mono.
  Qed.

  Lemma has_spec_consequence s E e P P' Q Q'
      (Hpre : P' ⊢ P) (Hpost : ∀ v, Q v ⊢ Q' v) :
    has_spec s E e (spec_require P (spec_ensure Q))
    ⊢ has_spec s E e (spec_require P' (spec_ensure Q')).
  Proof.
    apply has_spec_mono, spec_require_refines; first exact Hpre.
    by apply spec_ensure_refines.
  Qed.
End has_spec_refinement.

Section has_spec_wp_rules.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Implicit Types S : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma has_spec_bind_ctx (C : expr Λ → expr Λ) `{!LanguageCtx C} s E e S k :
    ⊢ (has_spec s E e S -∗
       (∀ v, has_spec s E (C (of_val v)) (k v)) -∗
       has_spec s E (C e) (spec_bind S k))%I.
  Proof.
    rewrite /has_spec /spec_bind /=.
    iIntros "He HC" (Φ) "HS".
    iApply (wp_bind C).
    iApply (wp_wand with "(He HS)").
    iIntros (v) "HK". iApply ("HC" $! v Φ with "HK").
  Qed.

  Lemma has_spec_bind_require_ensure (C : expr Λ → expr Λ) `{!LanguageCtx C}
      s E e P (Q R : val Λ → iProp Σ) :
    ⊢ (has_spec s E e (spec_require P (spec_ensure Q)) -∗
       (∀ v, has_spec s E (C (of_val v)) (spec_require (Q v) (spec_ensure R))) -∗
       has_spec s E (C e) (spec_require P (spec_ensure R)))%I.
  Proof.
    iIntros "He HC".
    iApply has_spec_mono; first apply spec_bind_require_ensure_refines.
    by iApply (has_spec_bind_ctx C with "He HC").
  Qed.

  Lemma has_spec_of_val s E (v : val Λ) :
    ⊢ has_spec s E (of_val v) (spec_ret v).
  Proof.
    rewrite /has_spec /spec_ret /=.
    iIntros (Φ) "HΦ". by iApply wp_value'.
  Qed.

  Lemma has_spec_of_val_require_ensure s E (v : val Λ) Q :
    ⊢ has_spec s E (of_val v) (spec_require (Q v) (spec_ensure Q)).
  Proof.
    iApply has_spec_mono; first apply spec_ret_refines_require_ensure.
    iApply has_spec_of_val.
  Qed.

  Lemma has_spec_frame s E e R S :
    ⊢ has_spec s E e S -∗ has_spec s E e (spec_frame R S).
  Proof.
    rewrite /has_spec /spec_frame /=.
    iIntros "Hspec" (Φ) "[HR HS]".
    iApply (wp_frame_wand with "HR").
    iApply ("Hspec" with "HS").
  Qed.

  Lemma has_spec_require_ensure_frame s E e P R Q :
    ⊢ has_spec s E e (spec_require P (spec_ensure Q)) -∗
      has_spec s E e (spec_require (P ∗ R)%I (spec_ensure (λ v, (Q v ∗ R)%I))).
  Proof.
    iIntros "Hspec".
    rewrite -spec_frame_require_ensure.
    by iApply has_spec_frame.
  Qed.

  Lemma has_spec_pure `{!Inhabited (state Λ)} s E (φ : Prop) (n : nat)
      (e1 e2 : expr Λ) S `{!PureExec φ n e1 e2} (Hφ : φ) :
    ⊢ has_spec s E e2 S -∗ has_spec s E e1 S.
  Proof.
    rewrite /has_spec.
    iIntros "Hspec" (Φ) "HS".
    iApply (wp_pure_step_later s E e1 e2 φ n Φ _ Hφ).
    iNext n. iIntros "_". iApply ("Hspec" $! Φ with "HS").
  Qed.

  Lemma has_spec_pure_ret `{!Inhabited (state Λ)} s E (φ : Prop) (n : nat)
      e (v : val Λ) `{!PureExec φ n e (of_val v)} (Hφ : φ) :
    ⊢ has_spec s E e (spec_ret v).
  Proof.
    iApply (has_spec_pure s E φ n e (of_val v) (spec_ret v) Hφ).
    iApply has_spec_of_val.
  Qed.
End has_spec_wp_rules.
