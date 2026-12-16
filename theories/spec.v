(** First-class continuation-passing specifications and their algebra. *)
From iris.base_logic.lib Require Import iprop.
From iris.program_logic Require Import language.
From iris.proofmode Require Import proofmode.
From spec_in_iris.prelude Require Import options.

Record spec (Λ : language) (Σ : gFunctors) := Spec {
  spec_car :> (val Λ → iProp Σ) → iProp Σ
}.
Global Arguments Spec {_ _} _.
Global Arguments spec_car {_ _} _ _.

Section spec_combinators.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_ret (v : val Λ) : spec Λ Σ :=
    Spec (λ Φ, Φ v).

  Definition spec_ensure (Q : val Λ → iProp Σ) : spec Λ Σ :=
    Spec (λ Φ, (∀ v, Q v -∗ Φ v)%I).

  Definition spec_require (P : iProp Σ) (S : spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, (P ∗ S Φ)%I).

  Definition spec_exists {X : Type} (S : X → spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, (∃ x : X, S x Φ)%I).

  Definition spec_if (b : bool) (S_then S_else : spec Λ Σ) : spec Λ Σ :=
    if b then S_then else S_else.

  Definition spec_bind (S : spec Λ Σ) (k : val Λ → spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, S (λ v, k v Φ)).

  Definition spec_frame (R : iProp Σ) (S : spec Λ Σ) : spec Λ Σ :=
    Spec (λ Φ, (R ∗ S (λ v, (R -∗ Φ v)%I))%I).
End spec_combinators.

Section spec_order.
  Context {Λ : language} {Σ : gFunctors}.

  (** [S ⊑ T] means that [S] is the stronger specification: every
      continuation accepted by [T] is accepted by [S]. *)
  Definition spec_refines (S T : spec Λ Σ) : Prop :=
    ∀ Φ : val Λ → iProp Σ, T Φ ⊢ S Φ.
  Global Instance spec_sqsubseteq_instance : SqSubsetEq (spec Λ Σ) :=
    spec_refines.

  Definition spec_equiv (S T : spec Λ Σ) : Prop :=
    S ⊑ T ∧ T ⊑ S.
  Global Instance spec_equiv_instance : Equiv (spec Λ Σ) := spec_equiv.

  Global Instance spec_refines_preorder : PreOrder (⊑@{spec Λ Σ}).
  Proof.
    split.
    - intros S Φ. done.
    - intros S T U HST HTU Φ. by rewrite (HTU Φ) (HST Φ).
  Qed.

  Global Instance spec_equiv_equivalence :
    Equivalence ((≡) : relation (spec Λ Σ)).
  Proof.
    split.
    - intros S. split; reflexivity.
    - intros S T [HST HTS]. split; assumption.
    - intros S T U [HST HTS] [HTU HUT]. split; etrans; eassumption.
  Qed.

  Global Instance spec_require_refines :
    Proper (flip (⊢) ==> (⊑) ==> (⊑)) (spec_require (Λ:=Λ) (Σ:=Σ)).
  Proof.
    intros P1 P2 Hpre S T HST Φ.
    rewrite /spec_require /=.
    by apply bi.sep_mono.
  Qed.

  Global Instance spec_ensure_refines :
    Proper (pointwise_relation _ (⊢) ==> (⊑)) (spec_ensure (Λ:=Λ) (Σ:=Σ)).
  Proof.
    intros Q Q2 Hpost Φ.
    rewrite /spec_ensure /=.
    iIntros "HK" (v) "HQ".
    iApply ("HK" $! v). by iApply (Hpost v).
  Qed.

  Global Instance spec_exists_refines {X : Type} :
    Proper (pointwise_relation X (⊑) ==> (⊑))
      (spec_exists (Λ:=Λ) (Σ:=Σ) (X:=X)).
  Proof.
    intros S T Hfam Φ.
    rewrite /spec_exists /=.
    apply bi.exist_mono. intros x. apply Hfam.
  Qed.

  Global Instance spec_if_refines (b : bool) :
    Proper ((⊑) ==> (⊑) ==> (⊑)) (spec_if b).
  Proof.
    intros S1 T1 H1 S2 T2 H2.
    destruct b; assumption.
  Qed.

  Global Instance spec_frame_refines (R : iProp Σ) :
    Proper ((⊑) ==> (⊑)) (spec_frame R).
  Proof.
    intros S T HST Φ.
    rewrite /spec_frame /=.
    apply bi.sep_mono_r, HST.
  Qed.

  Global Instance spec_frame_proper (R : iProp Σ) :
    Proper ((≡) ==> (≡)) (spec_frame R).
  Proof.
    intros S T [HST HTS].
    split; by apply spec_frame_refines.
  Qed.
End spec_order.

Section spec_monotone.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S : spec Λ Σ.
  Implicit Types k : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Φ Ψ Q : val Λ → iProp Σ.

  Class SpecMono (S : spec Λ Σ) : Prop := spec_mono :
    ∀ (Φ Ψ : val Λ → iProp Σ),
      (∀ v, Φ v ⊢ Ψ v) →
      S Φ ⊢ S Ψ.

  Lemma spec_mono_equiv S `{!SpecMono S} Φ Ψ
      (HΦΨ : ∀ v, Φ v ⊢ Ψ v) (HΨΦ : ∀ v, Ψ v ⊢ Φ v) :
    S Φ ⊣⊢ S Ψ.
  Proof.
    iSplit; by iApply spec_mono.
  Qed.

  Global Instance spec_ret_spec_mono (v : val Λ) :
    SpecMono (spec_ret v).
  Proof.
    intros Φ Ψ HΦΨ. apply HΦΨ.
  Qed.

  Global Instance spec_ensure_mono Q :
    SpecMono (spec_ensure Q).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_ensure /=.
    iIntros "HK" (v) "HQ".
    iApply (HΦΨ v). by iApply ("HK" with "HQ").
  Qed.

  Global Instance spec_require_mono P S `{!SpecMono S} :
    SpecMono (spec_require P S).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_require /=.
    apply bi.sep_mono_r. by apply spec_mono.
  Qed.

  Global Instance spec_exists_mono {X : Type} (S : X → spec Λ Σ)
      `{!∀ x, SpecMono (S x)} :
    SpecMono (spec_exists S).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_exists /=.
    apply bi.exist_mono. intros x. by apply spec_mono.
  Qed.

  Global Instance spec_if_mono (b : bool) S_then S_else
      `{!SpecMono S_then, !SpecMono S_else} :
    SpecMono (spec_if b S_then S_else).
  Proof.
    intros Φ Ψ HΦΨ. destruct b; by apply spec_mono.
  Qed.

  Global Instance spec_bind_spec_mono S k
      `{!SpecMono S, !∀ v, SpecMono (k v)} :
    SpecMono (spec_bind S k).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_bind /=.
    apply spec_mono. intros v. by apply spec_mono.
  Qed.

  Global Instance spec_frame_mono R S `{!SpecMono S} :
    SpecMono (spec_frame R S).
  Proof.
    intros Φ Ψ HΦΨ. rewrite /spec_frame /=.
    apply bi.sep_mono_r, spec_mono. intros v.
    iIntros "HK HR". iApply (HΦΨ v). by iApply ("HK" with "HR").
  Qed.
End spec_monotone.
Global Hint Mode SpecMono - - ! : typeclass_instances.

Section spec_laws.
  Context {Λ : language} {Σ : gFunctors}.
  Implicit Types S : spec Λ Σ.
  Implicit Types k l : val Λ → spec Λ Σ.
  Implicit Types P R : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.

  Lemma spec_bind_mono_l S1 S2 k (HS : S1 ⊑ S2) :
    spec_bind S1 k ⊑ spec_bind S2 k.
  Proof. intros Φ. apply HS. Qed.

  Lemma spec_bind_mono_r S k1 k2 `{!SpecMono S} (HK : ∀ v, k1 v ⊑ k2 v) :
    spec_bind S k1 ⊑ spec_bind S k2.
  Proof.
    intros Φ. rewrite /spec_bind /=.
    apply spec_mono. intros v. apply HK.
  Qed.

  Lemma spec_bind_mono S1 S2 k1 k2 `{!SpecMono S1}
      (HS : S1 ⊑ S2) (HK : ∀ v, k1 v ⊑ k2 v) :
    spec_bind S1 k1 ⊑ spec_bind S2 k2.
  Proof.
    etrans; [by apply spec_bind_mono_r | by apply spec_bind_mono_l].
  Qed.

  Global Instance spec_bind_mono_proper S `{!SpecMono S} :
    Proper (pointwise_relation _ (⊑) ==> (⊑)) (spec_bind S).
  Proof. intros k1 k2 Hk. by apply spec_bind_mono_r. Qed.

  (** The unit laws and associativity use only conversion, without
      postcondition monotonicity. *)
  Lemma spec_bind_ret_l (v : val Λ) k :
    spec_bind (spec_ret v) k ≡ k v.
  Proof. split; intros Φ; done. Qed.

  Lemma spec_bind_ret_r S :
    spec_bind S (λ v, spec_ret v) ≡ S.
  Proof. split; intros Φ; done. Qed.

  Lemma spec_bind_assoc S k l :
    spec_bind (spec_bind S k) l ≡ spec_bind S (λ v, spec_bind (k v) l).
  Proof. split; intros Φ; done. Qed.

  Lemma spec_ret_refines_require_ensure (v : val Λ) Q :
    spec_ret v ⊑ spec_require (Q v) (spec_ensure Q).
  Proof.
    intros Φ. rewrite /spec_ret /spec_require /spec_ensure /=.
    iIntros "[HQ HK]". iApply ("HK" $! v with "HQ").
  Qed.

  Lemma spec_bind_require_ensure_refines P (Q R : val Λ → iProp Σ) :
    spec_bind (spec_require P (spec_ensure Q))
      (λ v, spec_require (Q v) (spec_ensure R))
    ⊑ spec_require P (spec_ensure R).
  Proof.
    intros Φ. rewrite /spec_bind /spec_require /spec_ensure /=.
    iIntros "[$ HR]" (v) "HQ". iFrame.
  Qed.

  Lemma spec_frame_require_ensure R P Q :
    spec_frame R (spec_require P (spec_ensure Q))
    ≡ spec_require (P ∗ R)%I (spec_ensure (λ v, (Q v ∗ R)%I)).
  Proof.
    split; intros Φ; rewrite /spec_frame /spec_require /spec_ensure /=.
    - iIntros "[[HP HR] HK]". iFrame "HR HP".
      iIntros (v) "HQ HR". iApply ("HK" $! v). iFrame.
    - iIntros "[HR [HP HK]]". iSplitL "HP HR"; first iFrame.
      iIntros (v) "[HQ HR]". iApply ("HK" $! v with "HQ HR").
  Qed.
End spec_laws.

Global Typeclasses Opaque spec_require spec_ensure spec_exists spec_ret
  spec_bind spec_if spec_frame.
