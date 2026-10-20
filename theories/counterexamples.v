(** Limits of update shifting, satisfaction equivalence, and translation.

The three counterexamples share one pending/shot ghost resource. The
negations concern laws uniform over Iris instances; fancy-update soundness
is used outside the logic, never as an entailment from [|={∅}=> False]. *)
From iris.algebra Require Import agree csum excl updates.
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import own fancy_updates.
From iris.program_logic Require Import weakestpre.
From spec_in_iris Require Import spec has_spec updates translation.
From spec_in_iris.prelude Require Import options.

Section counterexamples.
  Context {Λ : language} {Σ : gFunctors}.
  Context `{!invGpreS Σ, !inG Σ (csumR (exclR unitO) (agreeR (leibnizO (val Λ))))}.
  Context (v0 v1 : val Λ) (Hneq : v0 ≠ v1).

  Local Definition pending (γ : gname) : iProp Σ :=
    own γ (Cinl (Excl ()) : csumR (exclR unitO) (agreeR (leibnizO (val Λ)))).

  Local Definition shot (γ : gname) (v : val Λ) : iProp Σ :=
    own γ (Cinr (to_agree v) : csumR (exclR unitO) (agreeR (leibnizO (val Λ)))).

  Local Instance shot_persistent γ v : Persistent (shot γ v).
  Proof. apply _. Qed.

  Local Lemma pending_alloc : ⊢ |==> ∃ γ, pending γ.
  Proof. apply own_alloc. done. Qed.

  Local Lemma pending_shot `{!invGS Σ} γ :
    pending γ ⊢ ∀ v, |={∅}=> shot γ v.
  Proof.
    iIntros "H" (v). iApply bupd_fupd.
    iApply (own_update with "H"). apply cmra_update_exclusive. done.
  Qed.

  Local Lemma shot_all_false γ : (∀ v, shot γ v) ⊢ False.
  Proof using Type* Hneq.
    iIntros "#H".
    iPoseProof ("H" $! v0) as "H0". iPoseProof ("H" $! v1) as "H1".
    iDestruct (own_valid_2 with "H0 H1") as %Hv.
    iPureIntro. apply Hneq. by apply to_agree_op_valid_L.
  Qed.

  Local Lemma pending_update_contradiction :
    (∀ Hinv : invGS Σ, ∀ γ, pending γ ⊢ |={∅}=> False) → False.
  Proof using Type*.
    intros Hbad. apply (uPred.consistency (M := iResUR Σ)).
    apply (fupd_soundness_lc 0 ∅ ∅ (False%I : iProp Σ)).
    intros Hinv. iIntros "_".
    iMod pending_alloc as (γ) "H". by iApply (Hbad Hinv γ with "H").
  Qed.

  Lemma spec_ensure_not_post_fupd :
    ¬ (∀ Hinv : invGS Σ,
      SpecPostFupd ∅ (spec_ensure (Λ := Λ) (Σ := Σ) (λ _, emp%I))).
  Proof using Type* Hneq.
    intros Hshift. apply pending_update_contradiction. intros Hinv γ.
    pose proof (Hshift Hinv) as Hshift'.
    iIntros "H". iPoseProof (pending_shot with "H") as "H".
    iAssert (spec_ensure (Λ := Λ) (Σ := Σ) (λ _, emp%I)
      (λ v, (|={∅}=> shot γ v)%I)) with "[H]" as "H".
    { rewrite /spec_ensure /=. iIntros (v) "_". iApply "H". }
    iMod (spec_post_fupd_elim with "H") as "H".
    iModIntro. iApply shot_all_false. rewrite /spec_ensure /=.
    iIntros (v). by iApply "H".
  Qed.

  (** A WP instance over any supplied invariant instance. Only value WPs
      are used below, so its state interpretation can be trivial. *)
  Local Definition trivial_irisGS (Hinv : invGS Σ) : irisGS Λ Σ.
  Proof.
    refine {| iris_invGS := Hinv;
              state_interp := λ _ _ _ _, True%I;
              fork_post := λ _, True%I;
              num_laters_per_step := λ _, 0 |}.
    intros. apply fupd_intro.
  Defined.

  Lemma has_spec_equiv_not_bind_congruent s :
    ¬ (∀ Hiris : irisGS Λ Σ, ∀ S T k,
      SpecMono S → SpecMono T → (∀ v, SpecMono (k v)) →
      (∀ e, has_spec s ∅ e S ⊣⊢ has_spec s ∅ e T) →
      ∀ e, has_spec s ∅ e (spec_bind S k) ⊣⊢
        has_spec s ∅ e (spec_bind T k)).
  Proof using Type* Hneq.
    intros Hcongr. apply pending_update_contradiction. intros Hinv γ.
    pose (Hiris := trivial_irisGS Hinv).
    pose (S := spec_ensure (Λ := Λ) (Σ := Σ) (λ _, emp%I)).
    pose (T := spec_post_fupd ∅ S).
    pose (k := λ v : val Λ, Spec (λ _ : val Λ → iProp Σ, shot γ v)).
    assert (Hk : ∀ v, SpecMono (k v)) by (intros v Φ Ψ HΦ; done).
    assert (Heq : ∀ e, has_spec s ∅ e S ⊣⊢ has_spec s ∅ e T).
    { intros e. symmetry. exact (has_spec_post_fupd s ∅ e S). }
    pose proof (Hcongr Hiris S T k ltac:(apply _) ltac:(apply _) Hk Heq
      (of_val v0)) as Hclient.
    iIntros "H". iPoseProof (pending_shot with "H") as "H".
    iAssert (has_spec s ∅ (of_val v0) (spec_bind S k)) as "HA".
    { rewrite /has_spec /spec_bind /S /k /spec_ensure /=.
      iIntros (Φ) "HA". iExFalso. iApply shot_all_false.
      iIntros (v). by iApply "HA". }
    iDestruct (Hclient with "HA") as "HB".
    iPoseProof ("HB" $! (λ _, False)%I with "[H]") as "Hfalse".
    { rewrite /spec_bind /T /spec_post_fupd /S /spec_ensure /k /=.
      iIntros (v) "_". iApply "H". }
    by rewrite wp_value_fupd'.
  Qed.

  Lemma spec_fupd_translation_not_preserves s :
    ¬ (∀ Hiris : irisGS Λ Σ, ∀ S T,
      spec_fupd_translation ∅ (λ _, True) S T →
      ∀ e, has_spec s ∅ e S ⊢ has_spec s ∅ e T).
  Proof using Type* Hneq.
    intros Hpres. apply pending_update_contradiction. intros Hinv γ.
    pose (Hiris := trivial_irisGS Hinv).
    pose (S := spec_ensure (Λ := Λ) (Σ := Σ) (λ _, emp%I)).
    pose (T := spec_ensure_fupd ∅ (Λ := Λ) (λ _, emp%I)).
    pose (k := λ v, spec_require (Λ := Λ) (shot γ v) (spec_ensure (λ _, False%I))).
    pose (l := λ v, spec_require (Λ := Λ) (shot γ v)
      (spec_ensure_fupd ∅ (λ _, False%I))).
    assert (Htr : spec_fupd_translation ∅ (λ _, True)
      (spec_bind S k) (spec_bind T l)).
    { apply SpecFupdBind.
      - apply SpecFupdEnsure.
      - intros v. apply SpecFupdRequire, SpecFupdEnsure.
      - done. }
    iIntros "H". iPoseProof (pending_shot with "H") as "H".
    iAssert (has_spec s ∅ (of_val v0) (spec_bind S k)) as "HA".
    { rewrite /has_spec /spec_bind /S /k /spec_require /spec_ensure /=.
      iIntros (Φ) "HA". iExFalso. iApply shot_all_false. iIntros (v).
      iDestruct ("HA" $! v with "[]") as "[$ _]"; done. }
    iPoseProof (Hpres Hiris _ _ Htr (of_val v0) with "HA") as "HB".
    iPoseProof ("HB" $! (λ _, False)%I with "[H]") as "Hfalse".
    { rewrite /spec_bind /T /spec_ensure_fupd /spec_post_fupd
        /spec_ensure /l /spec_require /=.
      iIntros (v) "_". iMod ("H" $! v) as "Hv". iModIntro.
      iFrame. iIntros (w) "[]". }
    by rewrite wp_value_fupd'.
  Qed.
End counterexamples.
