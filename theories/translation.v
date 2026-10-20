(** Replacing [ensure] by [spec_ensure_fupd] in generated specifications.

The relation pairs the original and translated interpretations directly.
[suffix_ok] constrains each original bind suffix family. The constant [True]
predicate allows all binds; requiring [SpecPreFupd E] of every member gives
satisfaction preservation; the constant [False] predicate excludes bind.
This keeps the existing specification constructors and surface syntax. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From spec_in_iris Require Import spec has_spec updates.
From spec_in_iris.prelude Require Import options.

Section translation.
  Context {Λ : language} `{!invGS Σ}.
  Context (E : coPset) (suffix_ok : (val Λ → spec Λ Σ) → Prop).
  Implicit Types S T : spec Λ Σ.

  Inductive spec_fupd_translation : spec Λ Σ → spec Λ Σ → Prop :=
  | SpecFupdRet v :
      spec_fupd_translation (spec_ret v) (spec_ret v)
  | SpecFupdEnsure Q :
      spec_fupd_translation (spec_ensure Q) (spec_ensure_fupd E Q)
  | SpecFupdRequire P S T :
      spec_fupd_translation S T →
      spec_fupd_translation (spec_require P S) (spec_require P T)
  | SpecFupdExists {X : Type} (F G : X → spec Λ Σ) :
      (∀ x, spec_fupd_translation (F x) (G x)) →
      spec_fupd_translation (spec_exists F) (spec_exists G)
  | SpecFupdIf b S1 T1 S2 T2 :
      spec_fupd_translation S1 T1 →
      spec_fupd_translation S2 T2 →
      spec_fupd_translation (spec_if b S1 S2) (spec_if b T1 T2)
  | SpecFupdBind S T k l :
      spec_fupd_translation S T →
      (∀ v, spec_fupd_translation (k v) (l v)) →
      suffix_ok k →
      spec_fupd_translation (spec_bind S k) (spec_bind T l).

  Lemma spec_fupd_translation_mono S T :
    spec_fupd_translation S T → SpecMono S ∧ SpecMono T.
  Proof.
    intros Htr. induction Htr as
      [v|Q|P S T Htr IH|X F G Htr IH|b S1 T1 S2 T2 H1 IH1 H2 IH2|
       S T k l HST IHST Hkl IHkl Hok].
    - split; apply _.
    - split; apply _.
    - destruct IH as [??]. split; apply _.
    - split; apply spec_exists_mono; intros x; apply (IH x).
    - destruct IH1 as [??], IH2 as [??]. split; apply _.
    - destruct IHST as [??]. split; apply spec_bind_spec_mono; try apply _;
        intros v; apply (IHkl v).
  Qed.

  Lemma spec_fupd_translation_refines S T :
    spec_fupd_translation S T → T ⊑ S.
  Proof.
    intros Htr. induction Htr as
      [v|Q|P S T Htr IH|X F G Htr IH|b S1 T1 S2 T2 H1 IH1 H2 IH2|
       S T k l HST IHST Hkl IHkl Hok].
    - reflexivity.
    - intros Φ. rewrite /spec_ensure_fupd /spec_post_fupd /spec_ensure /=.
      iIntros "H" (v) "HQ". iModIntro. by iApply ("H" with "HQ").
    - by apply spec_require_refines.
    - by apply spec_exists_refines.
    - by apply spec_if_refines.
    - destruct (spec_fupd_translation_mono _ _ HST) as [??].
      by apply spec_bind_mono.
  Qed.

  Lemma spec_fupd_translation_post_fupd S T :
    spec_fupd_translation S T → SpecPostFupd E T.
  Proof.
    intros Htr. induction Htr as
      [v|Q|P S T Htr IH|X F G Htr IH|b S1 T1 S2 T2 H1 IH1 H2 IH2|
       S T k l HST IHST Hkl IHkl Hok].
    - apply _.
    - apply _.
    - apply _.
    - apply _.
    - apply _.
    - destruct (spec_fupd_translation_mono _ _ HST) as [??]. apply _.
  Qed.

  (** The prefix and suffix induction hypotheses are combined using the
      reverse update-shifting law of each original suffix. *)
  Lemma spec_fupd_translation_post S T :
    (∀ k, suffix_ok k → ∀ v, SpecPreFupd E (k v)) →
    spec_fupd_translation S T →
    ∀ Φ, T Φ ⊢ S (λ v, (|={E}=> Φ v)%I).
  Proof.
    intros Hsafe Htr. induction Htr as
      [v|Q|P S T Htr IH|X F G Htr IH|b S1 T1 S2 T2 H1 IH1 H2 IH2|
       S T k l HST IHST Hkl IHkl Hok]; intros Φ.
    - apply fupd_intro.
    - done.
    - by apply bi.sep_mono_r.
    - by apply bi.exist_mono.
    - destruct b; [apply IH1|apply IH2].
    - destruct (spec_fupd_translation_mono _ _ HST) as [HS HT].
      rewrite /spec_bind /=. etrans; first apply IHST.
      apply spec_mono. intros v.
      pose proof (Hsafe _ Hok v) as Hpre.
      destruct (spec_fupd_translation_mono _ _ (Hkl v)) as [Hk Hl].
      etrans; first apply fupd_mono, IHkl.
      etrans; first apply spec_pre_fupd_elim.
      apply spec_mono. intros w. apply fupd_trans.
  Qed.
End translation.

Section satisfaction_translation.
  Context {Λ : language} `{!irisGS Λ Σ}.

  Lemma has_spec_fupd_translation s E e S T suffix_ok :
    (∀ k, suffix_ok k → ∀ v, SpecPreFupd E (k v)) →
    spec_fupd_translation E suffix_ok S T →
    has_spec s E e S ⊣⊢ has_spec s E e T.
  Proof.
    intros Hsafe Htr. iSplit.
    - rewrite /has_spec. iIntros "H" (Φ) "HT".
      iApply wp_fupd. iApply "H".
      by iApply (spec_fupd_translation_post with "HT").
    - iApply has_spec_mono. by eapply spec_fupd_translation_refines.
  Qed.

  Lemma has_spec_fupd_translation_safe s E e S T :
    spec_fupd_translation E (λ k, ∀ v, SpecPreFupd E (k v)) S T →
    has_spec s E e S ⊣⊢ has_spec s E e T.
  Proof. apply has_spec_fupd_translation. done. Qed.

  Lemma has_spec_fupd_translation_without_bind s E e S T :
    spec_fupd_translation E (λ _, False) S T →
    has_spec s E e S ⊣⊢ has_spec s E e T.
  Proof. apply has_spec_fupd_translation. intros k []. Qed.
End satisfaction_translation.
