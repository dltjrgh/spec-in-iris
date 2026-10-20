(** Same-mask updates, specification refinement, and satisfaction.

[SpecPostFupd] moves updates from postconditions to preconditions, as needed
for refinement through a prefix. [SpecPreFupd] moves them in the reverse
direction, as needed for translation through a suffix. *)
From iris.base_logic.lib Require Import fancy_updates.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From spec_in_iris Require Import spec has_spec.
From spec_in_iris.prelude Require Import options.

Section spec_updates.
  Context {Λ : language} `{!invGS Σ}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Definition spec_fupd E S : spec Λ Σ :=
    Spec (λ Φ, (|={E}=> S Φ)%I).

  Definition spec_post_fupd E S : spec Λ Σ :=
    Spec (λ Φ, S (λ v, (|={E}=> Φ v)%I)).

  Definition spec_ensure_fupd E Q : spec Λ Σ :=
    spec_post_fupd E (spec_ensure Q).

  Definition spec_refines_fupd E S T : Prop :=
    ∀ Φ, T Φ ⊢ |={E}=> S Φ.

  Global Instance spec_refines_fupd_preorder E :
    PreOrder (spec_refines_fupd E).
  Proof.
    split.
    - intros S Φ. apply fupd_intro.
    - intros S T U HST HTU Φ.
      rewrite HTU HST fupd_trans. done.
  Qed.

  Lemma spec_refines_fupd_intro E S T : S ⊑ T → spec_refines_fupd E S T.
  Proof. intros HST Φ. rewrite (HST Φ). apply fupd_intro. Qed.

  Lemma spec_fupd_refines E S : spec_fupd E S ⊑ S.
  Proof. intros Φ. apply fupd_intro. Qed.

  Global Instance spec_fupd_mono E S `{!SpecMono S} :
    SpecMono (spec_fupd E S).
  Proof. intros Φ Ψ HΦ. by apply fupd_mono, spec_mono. Qed.

  Global Instance spec_post_fupd_mono E S `{!SpecMono S} :
    SpecMono (spec_post_fupd E S).
  Proof.
    intros Φ Ψ HΦ. rewrite /spec_post_fupd /=.
    apply spec_mono. intros v. by apply fupd_mono.
  Qed.

  Global Instance spec_ensure_fupd_mono E Q : SpecMono (spec_ensure_fupd E Q).
  Proof. apply _. Qed.

  Class SpecPostFupd E S : Prop := spec_post_fupd_elim :
    ∀ Φ, S (λ v, (|={E}=> Φ v)%I) ⊢ |={E}=> S Φ.

  Class SpecPreFupd E S : Prop := spec_pre_fupd_elim :
    ∀ Φ, (|={E}=> S Φ) ⊢ S (λ v, (|={E}=> Φ v)%I).

  Lemma spec_bind_refines_fupd_l E S T k :
    spec_refines_fupd E S T →
    spec_refines_fupd E (spec_bind S k) (spec_bind T k).
  Proof. intros HST Φ. apply HST. Qed.

  Lemma spec_bind_refines_fupd_r E S k1 k2
      `{!SpecMono S, !SpecPostFupd E S} :
    (∀ v, spec_refines_fupd E (k1 v) (k2 v)) →
    spec_refines_fupd E (spec_bind S k1) (spec_bind S k2).
  Proof.
    intros Hk Φ. rewrite /spec_bind /=.
    etrans; last apply spec_post_fupd_elim.
    apply spec_mono. intros v. apply Hk.
  Qed.

  (** The suffixes are arbitrary first-class specifications. Constant
      transformers witness the necessity of the update-shifting law. *)
  Lemma spec_post_fupd_iff_bind_refines_fupd E S `{!SpecMono S} :
    SpecPostFupd E S ↔
    (∀ k1 k2, (∀ v, spec_refines_fupd E (k1 v) (k2 v)) →
      spec_refines_fupd E (spec_bind S k1) (spec_bind S k2)).
  Proof.
    split.
    - intros ? k1 k2 Hk. by apply spec_bind_refines_fupd_r.
    - intros Hbind Φ.
      apply (Hbind (λ v, Spec (λ _, Φ v))
        (λ v, Spec (λ _, (|={E}=> Φ v)%I))) with (Φ := λ _, True%I).
      intros v Ψ. done.
  Qed.

  Lemma spec_bind_refines_fupd E S1 S2 k1 k2
      `{!SpecMono S1, !SpecPostFupd E S1} :
    spec_refines_fupd E S1 S2 →
    (∀ v, spec_refines_fupd E (k1 v) (k2 v)) →
    spec_refines_fupd E (spec_bind S1 k1) (spec_bind S2 k2).
  Proof.
    intros HS Hk. etrans.
    - by apply spec_bind_refines_fupd_r.
    - by apply spec_bind_refines_fupd_l.
  Qed.

  Lemma spec_bind_refines_fupd_target E S1 S2 k1 k2
      `{!SpecMono S2, !SpecPostFupd E S2} :
    spec_refines_fupd E S1 S2 →
    (∀ v, spec_refines_fupd E (k1 v) (k2 v)) →
    spec_refines_fupd E (spec_bind S1 k1) (spec_bind S2 k2).
  Proof.
    intros HS Hk. etrans.
    - by apply spec_bind_refines_fupd_l.
    - by apply spec_bind_refines_fupd_r.
  Qed.

  Global Instance spec_ret_post_fupd E v : SpecPostFupd E (spec_ret v).
  Proof. intros Φ. done. Qed.

  Global Instance spec_ensure_fupd_post_fupd E Q :
    SpecPostFupd E (spec_ensure_fupd E Q).
  Proof.
    intros Φ. rewrite /spec_ensure_fupd /spec_post_fupd /spec_ensure /=.
    setoid_rewrite fupd_idemp. apply fupd_intro.
  Qed.

  Global Instance spec_require_post_fupd E P S `{!SpecPostFupd E S} :
    SpecPostFupd E (spec_require P S).
  Proof.
    intros Φ. rewrite /spec_require /= spec_post_fupd_elim. apply fupd_frame_l.
  Qed.

  Global Instance spec_exists_post_fupd E {X : Type} (F : X → spec Λ Σ)
      `{!∀ x, SpecPostFupd E (F x)} :
    SpecPostFupd E (spec_exists F).
  Proof.
    intros Φ. rewrite /spec_exists /=.
    iIntros "H". iDestruct "H" as (x) "H".
    iMod (spec_post_fupd_elim with "H") as "H". iModIntro. by iExists x.
  Qed.

  Global Instance spec_if_post_fupd E b S T
      `{!SpecPostFupd E S, !SpecPostFupd E T} :
    SpecPostFupd E (spec_if b S T).
  Proof. destruct b; assumption. Qed.

  Global Instance spec_bind_post_fupd E S k
      `{!SpecMono S, !SpecPostFupd E S, !∀ v, SpecPostFupd E (k v)} :
    SpecPostFupd E (spec_bind S k).
  Proof.
    intros Φ. rewrite /spec_bind /=.
    etrans; last apply spec_post_fupd_elim.
    apply spec_mono. intros v. apply spec_post_fupd_elim.
  Qed.

  Global Instance spec_ret_pre_fupd E v : SpecPreFupd E (spec_ret v).
  Proof. intros Φ. done. Qed.

  Global Instance spec_ensure_pre_fupd E Q : SpecPreFupd E (spec_ensure Q).
  Proof.
    intros Φ. rewrite /spec_ensure /=.
    iIntros "H" (v) "HQ". iMod "H" as "H". iModIntro.
    by iApply ("H" with "HQ").
  Qed.
End spec_updates.

Global Hint Mode SpecPostFupd - - - ! ! : typeclass_instances.
Global Hint Mode SpecPreFupd - - - ! ! : typeclass_instances.

Section satisfaction_updates.
  Context {Λ : language} `{!irisGS Λ Σ}.
  Implicit Types S T : spec Λ Σ.

  Lemma has_spec_fupd s E e S :
    has_spec s E e (spec_fupd E S) ⊣⊢ has_spec s E e S.
  Proof.
    iSplit; first by iApply has_spec_mono; apply spec_fupd_refines.
    rewrite /has_spec /spec_fupd /=.
    iIntros "H" (Φ) "HS". iMod "HS" as "HS". by iApply ("H" with "HS").
  Qed.

  Lemma has_spec_refines_fupd s E e S T :
    spec_refines_fupd E S T → has_spec s E e S ⊢ has_spec s E e T.
  Proof.
    intros HST. rewrite -(has_spec_fupd s E e S).
    apply has_spec_mono. exact HST.
  Qed.

  (** This direction holds even for a non-monotone transformer. *)
  Lemma has_spec_post_fupd_intro s E e S :
    has_spec s E e S ⊢ has_spec s E e (spec_post_fupd E S).
  Proof.
    rewrite /has_spec /spec_post_fupd /=.
    iIntros "H" (Φ) "HS". iApply wp_fupd. by iApply ("H" with "HS").
  Qed.

  Lemma has_spec_post_fupd s E e S `{!SpecMono S} :
    has_spec s E e (spec_post_fupd E S) ⊣⊢ has_spec s E e S.
  Proof.
    iSplit; last iApply has_spec_post_fupd_intro.
    iApply has_spec_mono. intros Φ. rewrite /spec_post_fupd /=.
    apply spec_mono. intros v. apply fupd_intro.
  Qed.
End satisfaction_updates.

Global Typeclasses Opaque spec_fupd spec_post_fupd spec_ensure_fupd.
