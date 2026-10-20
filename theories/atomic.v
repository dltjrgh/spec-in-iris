(** Logically atomic specifications, refinement, and sequential composition. *)
From iris.bi Require Import telescopes.
From iris.proofmode Require Import proofmode.
From iris.base_logic Require Import invariants.
From iris.program_logic Require Import atomic weakestpre.
From spec_in_iris Require Import has_spec spec.
From spec_in_iris.prelude Require Import options.


Section spec_atomic.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  Definition spec_atomic
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      : spec Λ Σ :=
    Spec (λ Φ,
      atomic_update
        (⊤ ∖ E) ∅
        α β
        (λ.. x y,
          (∀.. z, POST x y z -∗? Φ (f x y z))%I)).

  Lemma has_spec_atomic
      (e : expr Λ)
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) :
    has_spec NotStuck ⊤ e (spec_atomic E α β POST f)
      ⊣⊢
    atomic_wp e E α β POST f.
  Proof.
    rewrite /has_spec /spec_atomic /atomic_wp /=.
    done.
  Qed.

  (** Keep the frame on abort and use it on commit. These branches are an
      additive conjunction, so [R] need not be persistent. *)
  Local Lemma atomic_update_frame_wand Eo Ei
      (α : TA → iProp Σ) (β K L : TA → TB → iProp Σ) (R : iProp Σ) :
    (∀ x y, R ∗ K x y ⊢ L x y) →
    R ∗ atomic_update Eo Ei α β K ⊢ atomic_update Eo Ei α β L.
  Proof.
    intros HK. iIntros "[HR HAU]". iAuIntro.
    iApply (atomic_acc_wand with "[HR]"); last by iApply aupd_aacc.
    iSplit.
    - iIntros "HAU". iFrame.
    - iIntros (x y) "HK". iApply (HK x y). iFrame.
  Qed.

  Global Instance spec_atomic_mono
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ) :
    SpecMono (spec_atomic E α β POST f).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_atomic /=. iIntros "HAU".
    iApply (atomic_update_frame_wand _ _ α β _ _ emp with "[$HAU]").
    intros x y. rewrite ->!tele_app_bind.
    iIntros "[_ HK]" (z) "HPOST".
    iApply (HΦΨ (f x y z)). iApply ("HK" $! z with "HPOST").
  Qed.

  Lemma spec_atomic_mask_mono
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    spec_atomic E1 α β POST f ⊑ spec_atomic E2 α β POST f.
  Proof.
    intros Φ.
    rewrite /spec_atomic /=.
    iIntros "HAU".
    iApply atomic_update_mask_weaken; last iExact "HAU".
    set_solver.
  Qed.

  Lemma has_spec_atomic_mask_weaken
      (e : expr Λ)
      (E1 E2 : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (POST : TA → TB → TP → option (iProp Σ))
      (f : TA → TB → TP → val Λ)
      (HE : E1 ⊆ E2) :
    has_spec NotStuck ⊤ e
      (spec_atomic E1 α β POST f)
    ⊢
    has_spec NotStuck ⊤ e
      (spec_atomic E2 α β POST f).
  Proof.
    apply has_spec_mono.
    apply spec_atomic_mask_mono.
    exact HE.
  Qed.

End spec_atomic.

Section spec_atomic_rules.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.
  Implicit Types (α : TA → iProp Σ) (β : TA → TB → iProp Σ).
  Implicit Types (POST : TA → TB → TP → option (iProp Σ)).
  Implicit Types (f : TA → TB → TP → val Λ).

  (** The sequential contract retains the atomic and private postconditions.
      An absent private postcondition contributes [emp]. *)
  Definition spec_atomic_seq α β POST f : spec Λ Σ :=
    spec_exists (λ x, spec_require (α x)
      (spec_ensure (λ v, ∃.. y z,
        β x y ∗ default emp (POST x y z) ∗ ⌜v = f x y z⌝)%I)).

  Global Instance spec_atomic_seq_mono α β POST f :
    SpecMono (spec_atomic_seq α β POST f).
  Proof. rewrite /spec_atomic_seq. apply _. Qed.

  Lemma spec_atomic_seq_refines E α β POST f :
    spec_atomic E α β POST f ⊑ spec_atomic_seq α β POST f.
  Proof.
    intros Φ.
    rewrite /spec_atomic_seq /spec_exists /spec_require /spec_ensure /spec_atomic /=.
    iIntros "Hseq". iAuIntro.
    iDestruct "Hseq" as (x) "[Hα HΦ]".
    iAaccIntro with "Hα".
    - iIntros "Hα !>". iExists x. iFrame.
    - iIntros (y) "Hβ !>". rewrite ->!tele_app_bind.
      iIntros (z) "HPOST". iApply "HΦ". iExists y, z.
      destruct (POST x y z); simpl; iFrame; done.
  Qed.

  Lemma has_spec_atomic_seq s M e E α β POST f :
    has_spec s M e (spec_atomic E α β POST f) ⊢
    has_spec s M e (spec_atomic_seq α β POST f).
  Proof. apply has_spec_mono, spec_atomic_seq_refines. Qed.

  Local Lemma has_spec_atomic_seq_elim s M e α β POST f :
    has_spec s M e (spec_atomic_seq α β POST f) -∗
    ∀ Φ, ∀.. x, α x -∗
      (∀.. y, β x y -∗ ∀.. z, POST x y z -∗? Φ (f x y z)) -∗
      WP e @ s; M {{ Φ }}.
  Proof.
    rewrite /spec_atomic_seq has_spec_exists_require_ensure.
    iIntros "Hseq" (Φ x) "Hα HΦ".
    iPoseProof ("Hseq" $! x with "Hα") as "Hwp".
    iApply (wp_wand with "Hwp").
    iIntros (v) "Hpost". iDestruct "Hpost" as (y z) "(Hβ & HP & ->)".
    iSpecialize ("HΦ" $! y with "Hβ"). iSpecialize ("HΦ" $! z).
    destruct (POST x y z); simpl.
    - iApply ("HΦ" with "HP").
    - iExact "HΦ".
  Qed.

  (** Weak atomicity permits opening the update around the sequential proof
      at the empty WP mask. The atomic mask [E] is independent of that mask. *)
  Lemma has_spec_atomic_of_seq_weakly_atomic e E α β POST f
      `{!Atomic WeaklyAtomic e} :
    has_spec NotStuck ∅ e (spec_atomic_seq α β POST f) -∗
    has_spec NotStuck ⊤ e (spec_atomic E α β POST f).
  Proof.
    rewrite has_spec_atomic. iIntros "Hseq".
    iApply atomic_seq_wp_atomic.
    iApply (has_spec_atomic_seq_elim with "Hseq").
  Qed.

  (** Open the invariant in the accessor, and restore it on both abort and
      commit. The resulting refinement does not mention a program or WP. *)
  Lemma spec_atomic_inv_refines E α β POST f N I :
    ↑N ⊆ E →
    spec_atomic (E ∖ ↑N) (λ x, (▷ I ∗ α x)%I)
      (λ x y, (▷ I ∗ β x y)%I) POST f ⊑
    spec_require (inv N I) (spec_atomic E α β POST f).
  Proof.
    intros HE Φ. rewrite /spec_require /spec_atomic /=.
    iIntros "[#Hinv HAU]". iAuIntro.
    iInv N as "HI". iApply (aacc_aupd with "HAU"); first solve_ndisj.
    iIntros (x) "Hα". iAaccIntro with "[HI Hα]"; first by iFrame.
    - iIntros "[HI $]". by eauto with iFrame.
    - iIntros (y). rewrite ->!tele_app_bind. iIntros "[HI Hβ]". iRight.
      iExists y. rewrite ->!tele_app_bind. by eauto with iFrame.
  Qed.

  Lemma has_spec_atomic_inv s M e E α β POST f N I :
    ↑N ⊆ E →
    has_spec s M e (spec_atomic (E ∖ ↑N) (λ x, (▷ I ∗ α x)%I)
      (λ x y, (▷ I ∗ β x y)%I) POST f) -∗
    inv N I -∗ has_spec s M e (spec_atomic E α β POST f).
  Proof.
    intros HE. iIntros "Hs". rewrite -has_spec_require.
    iApply (has_spec_mono with "Hs"). by apply spec_atomic_inv_refines.
  Qed.
End spec_atomic_rules.

Section spec_atomic_persistent.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TB TP : tele}.

  (** With no input binders, a persistent precondition gives a converse at
      the same WP mask, without any atomicity assumption on [e]. *)
  Lemma has_spec_atomic_seq_equiv_persistent e E
      (α : [tele] → iProp Σ) (β : [tele] → TB → iProp Σ)
      (POST : [tele] → TB → TP → option (iProp Σ))
      (f : [tele] → TB → TP → val Λ) `{!Persistent (α [tele_arg])} :
    has_spec NotStuck ⊤ e (spec_atomic E α β POST f) ⊣⊢
    has_spec NotStuck ⊤ e (spec_atomic_seq α β POST f).
  Proof.
    iSplit.
    - iApply has_spec_atomic_seq.
    - rewrite has_spec_atomic. iIntros "Hseq".
      iApply persistent_seq_wp_atomic.
      iApply (has_spec_atomic_seq_elim with "Hseq").
  Qed.
End spec_atomic_persistent.

Section spec_atomic_bind.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Context {TA TB TP : tele}.

  (** The suffix may return any value satisfying [Q]. Its return value is
      added to the private binders, without changing the atomic transition. *)
  Lemma spec_bind_atomic_suffix_refines_general
      (E : coPset)
      (α : TA → iProp Σ) (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ) (Q : val Λ → val Λ → iProp Σ) :
    spec_bind (spec_atomic E α β (λ _ _ _, None) f)
      (λ v, spec_require R (spec_ensure (Q v))) ⊑
    spec_require R
      (spec_atomic (TP := [tele (z : TP) (r : val Λ)]) E α β
        (λ x y, tele_app (λ z r, Some (Q (f x y z) r)))
        (λ _ _, tele_app (λ _ r, r))).
  Proof.
    intros Φ. rewrite /spec_bind /spec_atomic /spec_require /spec_ensure /=.
    apply atomic_update_frame_wand.
    intros x y. rewrite ->!tele_app_bind.
    iIntros "[HR HK]" (z). iFrame "HR".
    iIntros (r) "HQ". iApply ("HK" $! z r with "HQ").
  Qed.

  Lemma has_spec_atomic_suffix_ctx_general
      (C : expr Λ → expr Λ) `{!LanguageCtx C}
      (e : expr Λ) (E : coPset)
      (α : TA → iProp Σ) (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ) (Q : val Λ → val Λ → iProp Σ) :
    has_spec NotStuck ⊤ e (spec_atomic E α β (λ _ _ _, None) f) -∗
    (∀ v, has_spec NotStuck ⊤ (C (of_val v))
      (spec_require R (spec_ensure (Q v)))) -∗
    has_spec NotStuck ⊤ (C e)
      (spec_require R
        (spec_atomic (TP := [tele (z : TP) (r : val Λ)]) E α β
          (λ x y, tele_app (λ z r, Some (Q (f x y z) r)))
          (λ _ _, tele_app (λ _ r, r)))).
  Proof.
    iIntros "He HC".
    iPoseProof (has_spec_bind_ctx C NotStuck ⊤ e _ _ with "He HC") as "Hbind".
    iApply (has_spec_mono with "Hbind").
    apply spec_bind_atomic_suffix_refines_general.
  Qed.

  (** A fixed return function avoids adding a private return-value binder. *)
  Lemma spec_bind_atomic_suffix_refines
      (E : coPset)
      (α : TA → iProp Σ)
      (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ)
      (P : val Λ → iProp Σ)
      (g : val Λ → val Λ) :
    spec_bind
      (spec_atomic E α β (λ _ _ _, @None (iProp Σ)) f)
      (λ v,
        spec_require R
          (spec_ensure (λ r, (⌜r = g v⌝ ∗ P v)%I)))
    ⊑ spec_require R
        (spec_atomic E α β
          (λ x y z, Some (P (f x y z)))
          (λ x y z, g (f x y z))).
  Proof.
    intros Φ. rewrite /spec_bind /spec_atomic /spec_require /spec_ensure /=.
    apply atomic_update_frame_wand.
    intros x y. rewrite ->!tele_app_bind.
    iIntros "[HR HK]" (z). iFrame "HR".
    iIntros (r) "[%Hr HP]". subst r.
    iApply ("HK" $! z with "HP").
  Qed.

  Lemma has_spec_atomic_suffix_ctx
      (C : expr Λ → expr Λ) `{!LanguageCtx C}
      (e : expr Λ) (E : coPset)
      (α : TA → iProp Σ) (β : TA → TB → iProp Σ)
      (f : TA → TB → TP → val Λ)
      (R : iProp Σ) (P : val Λ → iProp Σ) (g : val Λ → val Λ) :
    has_spec NotStuck ⊤ e (spec_atomic E α β (λ _ _ _, None) f) -∗
    (∀ v, has_spec NotStuck ⊤ (C (of_val v))
      (spec_require R (spec_ensure (λ r, (⌜r = g v⌝ ∗ P v)%I)))) -∗
    has_spec NotStuck ⊤ (C e)
      (spec_require R
        (spec_atomic E α β
          (λ x y z, Some (P (f x y z))) (λ x y z, g (f x y z)))).
  Proof.
    iIntros "He HC".
    iPoseProof (has_spec_bind_ctx C NotStuck ⊤ e _ _ with "He HC") as "Hbind".
    iApply (has_spec_mono with "Hbind").
    apply spec_bind_atomic_suffix_refines.
  Qed.

End spec_atomic_bind.

Global Typeclasses Opaque spec_atomic spec_atomic_seq.
