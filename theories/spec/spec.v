(** First-class continuation-passing specifications and their algebra. *)
From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import language weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.prelude Require Import options.


Record spec (Λ : language) (Σ : gFunctors) := Spec {
  spec_car :> (val Λ → iProp Σ) → iProp Σ
}.
Global Arguments Spec {_ _} _.
Global Arguments spec_car {_ _} _ _.

Section spec_base.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Definition spec_ensure (Q : val Λ → iProp Σ) : spec Λ Σ :=
    Spec (λ Φ, (∀ v, Q v -∗ Φ v)%I).

  Definition spec_require (P : iProp Σ) (S : spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, (P ∗ S Φ)%I).

  Definition spec_exists {X : Type}
      (S : X → spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, (∃ x : X, S x Φ)%I).
End spec_base.

Section spec_order.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.

  (** [S ⊑ T] means that [S] is the stronger specification: every
      continuation accepted by [T] is accepted by [S]. *)
  Definition spec_refines (S T : spec Λ Σ) : Prop :=
    ∀ Φ : val Λ → iProp Σ, T Φ ⊢ S Φ.
  Global Instance spec_sqsubseteq : SqSubsetEq (spec Λ Σ) := spec_refines.

  Definition spec_equiv (S T : spec Λ Σ) : Prop :=
    S ⊑ T ∧ T ⊑ S.
  Global Instance spec_equiv_equiv : Equiv (spec Λ Σ) := spec_equiv.

  Global Instance spec_refines_preorder : PreOrder (⊑@{spec Λ Σ}).
  Proof.
    split.
    - intros S Φ. done.
    - intros S T U HST HTU Φ.
      iIntros "HU".
      iApply (HST Φ).
      iApply (HTU Φ).
      iExact "HU".
  Qed.

  Global Instance spec_equiv_equivalence : Equivalence ((≡) : relation (spec Λ Σ)).
  Proof.
    split.
    - intros S. split; reflexivity.
    - intros S T [HST HTS]. split; assumption.
    - intros S T U [HST HTS] [HTU HUT].
      split.
      + transitivity T; assumption.
      + transitivity T; assumption.
  Qed.
End spec_order.

Section spec_combinator_refinement.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.
  Global Instance spec_require_mono :
    Proper (flip (⊢) ==> (⊑) ==> (⊑)) (spec_require (Λ:=Λ) (Σ:=Σ)).
  Proof.
    intros P1 P2 Hpre S T HST Φ.
    rewrite /spec_require /=.
    iIntros "[HP' HT]".
    iSplitL "HP'".
    - iApply Hpre.
      iExact "HP'".
    - iApply (HST Φ).
      iExact "HT".
  Qed.

  Global Instance spec_ensure_mono :
    Proper (pointwise_relation _ (⊢) ==> (⊑)) (spec_ensure (Λ:=Λ) (Σ:=Σ)).
  Proof.
    intros Q Q2 Hpost Φ.
    rewrite /spec_ensure /=.
    iIntros "HK" (v) "HQ".
    iApply ("HK" $! v).
    iApply (Hpost v).
    iExact "HQ".
  Qed.

  Global Instance spec_exists_mono {X : Type} :
    Proper (pointwise_relation X (⊑) ==> (⊑)) (spec_exists (Λ:=Λ) (Σ:=Σ) (X:=X)).
  Proof.
    intros S T Hfam Φ.
    rewrite /spec_exists /=.
    iIntros "HT".
    iDestruct "HT" as (x) "HT".
    iExists x.
    iApply (Hfam x Φ).
    iExact "HT".
  Qed.

End spec_combinator_refinement.

Section spec_branch.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_if
      (b : bool)
      (S_then S_else : spec Λ Σ) : spec Λ Σ :=
    if b then S_then else S_else.

  Global Instance spec_if_mono (b : bool) :
    Proper ((⊑) ==> (⊑) ==> (⊑)) (spec_if b).
  Proof.
    intros S1 T1 H1 S2 T2 H2.
    destruct b; assumption.
  Qed.

End spec_branch.

Section spec_monotone.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Class SpecMono (S : spec Λ Σ) : Prop := spec_mono :
    ∀ (Φ Ψ : val Λ → iProp Σ),
      (∀ v, Φ v ⊢ Ψ v) →
      S Φ ⊢ S Ψ.

  Lemma spec_mono_equiv
      (S : spec Λ Σ)
      `{!SpecMono S}
      (Φ Ψ : val Λ → iProp Σ)
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v)
      (HΨΦ : ∀ v, Ψ v ⊢ Φ v) :
    S Φ ⊣⊢ S Ψ.
  Proof.
    iSplit.
    - iApply (spec_mono (S := S) Φ Ψ HΦΨ).
    - iApply (spec_mono (S := S) Ψ Φ HΨΦ).
  Qed.

  Global Instance spec_ensure_spec_mono
      (Q : val Λ → iProp Σ) :
    SpecMono (spec_ensure Q).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_ensure /=.
    iIntros "HK" (v) "HQ".
    iApply (HΦΨ v).
    iApply ("HK" with "HQ").
  Qed.

  Global Instance spec_require_spec_mono
      (P : iProp Σ)
      (S : spec Λ Σ)
      `{!SpecMono S} :
    SpecMono (spec_require P S).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_require /=.
    iIntros "[HP HS]".
    iSplitL "HP"; first done.
    iApply (spec_mono (S := S) Φ Ψ HΦΨ).
    iExact "HS".
  Qed.

  Global Instance spec_exists_spec_mono
      {X : Type}
      (S : X → spec Λ Σ)
      `{!∀ x, SpecMono (S x)} :
    SpecMono (spec_exists S).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_exists /=.
    iIntros "HS".
    iDestruct "HS" as (x) "HS".
    iExists x.
    iApply (spec_mono (S := S x) Φ Ψ HΦΨ).
    iExact "HS".
  Qed.

  Global Instance spec_if_spec_mono
      (b : bool)
      (S_then S_else : spec Λ Σ)
      `{!SpecMono S_then, !SpecMono S_else} :
    SpecMono (spec_if b S_then S_else).
  Proof.
    intros Φ Ψ HΦΨ.
    destruct b; rewrite /spec_if /=; apply spec_mono; exact HΦΨ.
  Qed.

  Lemma programmed_spec_mono_smoke
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    SpecMono
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_require (R x)
                (spec_if (cond x)
                  (spec_require (P_then x)
                    (spec_ensure (Q_then x)))
                  (spec_require (P_else x)
                    (spec_ensure (Q_else x))))))).
  Proof.
    apply spec_exists_spec_mono.
    intros x.
    typeclasses eauto.
  Qed.

  Lemma programmed_spec_post_weaken
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ)
      (Φ Ψ : val Λ → iProp Σ)
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v) :
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x)
                 (spec_ensure (Q_then x)))
               (spec_require (P_else x)
                 (spec_ensure (Q_else x)))))) Φ
      ⊢
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x)
                 (spec_ensure (Q_then x)))
               (spec_require (P_else x)
                 (spec_ensure (Q_else x)))))) Ψ.
  Proof.
    apply spec_mono.
    exact HΦΨ.
  Qed.

End spec_monotone.
Global Hint Mode SpecMono - - ! : typeclass_instances.

Section spec_bind.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Definition spec_bind
      (S : spec Λ Σ)
      (k : val Λ → spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, S (λ v, k v Φ)).

  Global Instance spec_bind_spec_mono
      (S : spec Λ Σ)
      (k : val Λ → spec Λ Σ)
      `{!SpecMono S, !∀ v, SpecMono (k v)} :
    SpecMono (spec_bind S k).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_bind /=.
    iIntros "HS".
    iApply (spec_mono
      (S := S)
      (λ v, k v Φ)
      (λ v, k v Ψ)).
    - intros v.
      apply (spec_mono (S := k v)).
      exact HΦΨ.
    - iExact "HS".
  Qed.

  Lemma spec_bind_mono_l
      (S1 S2 : spec Λ Σ)
      (k : val Λ → spec Λ Σ)
      (HS : S1 ⊑ S2) :
    spec_bind S1 k ⊑ spec_bind S2 k.
  Proof.
    intros Φ.
    rewrite /spec_bind /=.
    apply HS.
  Qed.

  Lemma spec_bind_mono_r
      (S : spec Λ Σ)
      (k1 k2 : val Λ → spec Λ Σ)
      `{!SpecMono S}
      (HK : ∀ v, k1 v ⊑ k2 v) :
    spec_bind S k1 ⊑ spec_bind S k2.
  Proof.
    intros Φ.
    rewrite /spec_bind /=.
    apply spec_mono.
    intros v.
    apply HK.
  Qed.

  Lemma spec_bind_mono
      (S1 S2 : spec Λ Σ)
      (k1 k2 : val Λ → spec Λ Σ)
      `{!SpecMono S1}
      (HS : S1 ⊑ S2)
      (HK : ∀ v, k1 v ⊑ k2 v) :
    spec_bind S1 k1 ⊑ spec_bind S2 k2.
  Proof.
    etrans.
    - eapply spec_bind_mono_r.
      + typeclasses eauto.
      + exact HK.
    - apply spec_bind_mono_l.
      exact HS.
  Qed.


  Global Instance spec_bind_mono'
      (S : spec Λ Σ) `{!SpecMono S} :
    Proper (pointwise_relation _ (⊑) ==> (⊑)) (spec_bind S).
  Proof.
    intros k1 k2 Hk.
    eapply spec_bind_mono_r.
    - typeclasses eauto.
    - exact Hk.
  Qed.

End spec_bind.

Section spec_bind_require_ensure.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.
  Lemma spec_bind_require_ensure_refines
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    spec_bind
      (spec_require P (spec_ensure Q))
      (λ v, spec_require (Q v) (spec_ensure R))
    ⊑ spec_require P (spec_ensure R).
  Proof.
    intros Φ.
    rewrite /spec_bind /spec_require /spec_ensure /=.
    iIntros "[HP HR]".
    iSplitL "HP"; first done.
    iIntros (v) "HQ".
    iSplitL "HQ"; first done.
    iExact "HR".
  Qed.
End spec_bind_require_ensure.

Section spec_equivalence.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  (** [Φ] and [Ψ] are CPS continuations; [Q] is a user postcondition. *)
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.
  Definition spec_ret
      (v : val Λ) : spec Λ Σ :=
    Spec (λ Φ, Φ v).

  Global Instance spec_ret_spec_mono
      (v : val Λ) :
    SpecMono (spec_ret v).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_ret /=.
    apply HΦΨ.
  Qed.

  Lemma spec_bind_ret_l
      (v : val Λ)
      (k : val Λ → spec Λ Σ) :
    spec_bind (spec_ret v) k ≡ k v.
  Proof.
    split; intros Φ;
      rewrite /spec_bind /spec_ret /=;
      done.
  Qed.

  Lemma spec_bind_ret_r
      (S : spec Λ Σ)
      `{!SpecMono S} :
    spec_bind S (λ v, spec_ret v) ≡ S.
  Proof.
    split; intros Φ;
      rewrite /spec_bind /spec_ret /=.
    - apply spec_mono.
      intros v; done.
    - apply spec_mono.
      intros v; done.
  Qed.

  Lemma spec_bind_assoc
      (S : spec Λ Σ)
      (k l : val Λ → spec Λ Σ) :
    spec_bind (spec_bind S k) l
    ≡ spec_bind S (λ v, spec_bind (k v) l).
  Proof.
    split; intros Φ;
      rewrite /spec_bind /=;
      done.
  Qed.

  Lemma spec_ret_refines_require_ensure
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    spec_ret v ⊑ spec_require (Q v) (spec_ensure Q).
  Proof.
    intros Φ.
    rewrite /spec_ret /spec_require /spec_ensure /=.
    iIntros "[HQ HK]".
    iApply ("HK" $! v with "HQ").
  Qed.
  Lemma programmed_spec_right_unit_smoke
      {X : Type}
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    spec_bind
      (spec_exists
        (λ x, spec_require (A x) (spec_ensure (Q x))))
      (λ v, spec_ret v)
    ≡ spec_exists
        (λ x, spec_require (A x) (spec_ensure (Q x))).
  Proof.
    apply spec_bind_ret_r.
    typeclasses eauto.
  Qed.
End spec_equivalence.

Section spec_frame.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S T U : spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Definition spec_frame
      (R : iProp Σ)
      (S : spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ,
      (R ∗ S (λ v, (R -∗ Φ v)%I))%I).

  Global Instance spec_frame_spec_mono
      (R : iProp Σ)
      (S : spec Λ Σ)
      `{!SpecMono S} :
    SpecMono (spec_frame R S).
  Proof.
    intros Φ Ψ HΦΨ.
    rewrite /spec_frame /=.
    iIntros "[HR HS]".
    iSplitL "HR"; first done.
    iApply (spec_mono
      (S := S)
      (λ v, (R -∗ Φ v)%I)
      (λ v, (R -∗ Ψ v)%I)).
    - intros v.
      iIntros "HK HR'".
      iApply (HΦΨ v).
      iApply ("HK" with "HR'").
    - iExact "HS".
  Qed.

  Global Instance spec_frame_mono (R : iProp Σ) :
    Proper ((⊑) ==> (⊑)) (spec_frame R).
  Proof.
    intros S T HST Φ.
    rewrite /spec_frame /=.
    iIntros "[HR HT]".
    iSplitL "HR"; first done.
    iApply (HST (λ v, (R -∗ Φ v)%I)).
    iExact "HT".
  Qed.

  Global Instance spec_frame_proper (R : iProp Σ) :
    Proper ((≡) ==> (≡)) (spec_frame R).
  Proof.
    intros S T [HST HTS].
    split.
    - apply spec_frame_mono.
      exact HST.
    - apply spec_frame_mono.
      exact HTS.
  Qed.

End spec_frame.

Section spec_frame_require_ensure.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.
  Lemma spec_frame_require_ensure
      (R P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    spec_frame R (spec_require P (spec_ensure Q))
    ≡ spec_require (P ∗ R)%I
        (spec_ensure (λ v, (Q v ∗ R)%I)).
  Proof.
    split; intros Φ;
      rewrite /spec_frame /spec_require /spec_ensure /=.
    - iIntros "[[HP HR] HK]".
      iSplitL "HR"; first done.
      iSplitL "HP"; first done.
      iIntros (v) "HQ HR'".
      iApply ("HK" $! v).
      iFrame.
    - iIntros "[HR [HP HK]]".
      iSplitL "HP HR"; first iFrame.
      iIntros (v) "[HQ HR']".
      iApply ("HK" $! v with "HQ HR'").
  Qed.
  Lemma spec_frame_mono_smoke
      (R P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    SpecMono
      (spec_frame R
        (spec_require P (spec_ensure Q))).
  Proof.
    typeclasses eauto.
  Qed.
End spec_frame_require_ensure.

Global Typeclasses Opaque spec_require spec_ensure spec_exists spec_ret
  spec_bind spec_if spec_frame.
