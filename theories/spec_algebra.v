From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core spec_refinement spec_monotone spec_bind.
From spec_in_iris.prelude Require Import options.

Section spec_equivalence.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_equiv
      (S T : @spec Λ Σ) : Prop :=
    spec_refines S T ∧
    spec_refines T S.

  Lemma spec_equiv_refl
      (S : @spec Λ Σ) :
    spec_equiv S S.
  Proof.
    split; apply spec_refines_refl.
  Qed.

  Lemma spec_equiv_sym
      (S T : @spec Λ Σ) :
    spec_equiv S T →
    spec_equiv T S.
  Proof.
    intros [HST HTS].
    split; assumption.
  Qed.

  Lemma spec_equiv_trans
      (S T U : @spec Λ Σ) :
    spec_equiv S T →
    spec_equiv T U →
    spec_equiv S U.
  Proof.
    intros [HST HTS] [HTU HUT].
    split.
    - eapply spec_refines_trans; eassumption.
    - eapply spec_refines_trans; eassumption.
  Qed.

  Lemma has_spec_equiv
      `{!irisGS Λ Σ}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S T : @spec Λ Σ)
      (HST : spec_equiv S T) :
    has_spec st E e S
      ⊣⊢
    has_spec st E e T.
  Proof.
    destruct HST as [HST HTS].
    iSplit.
    - iIntros "HS".
      iApply (has_spec_refines with "HS").
      exact HST.
    - iIntros "HT".
      iApply (has_spec_refines with "HT").
      exact HTS.
  Qed.

  Definition spec_ret
      (v : val Λ) : @spec Λ Σ :=
    Spec (λ Φ, Φ v).

  Global Instance spec_ret_spec_mono
      (v : val Λ) :
    SpecMono (spec_ret v).
  Proof.
    constructor.
    intros Φ Ψ HΦΨ.
    rewrite /spec_ret /=.
    apply HΦΨ.
  Qed.

  Lemma spec_bind_ret_l_equiv
      (v : val Λ)
      (K : val Λ → @spec Λ Σ) :
    spec_equiv
      (spec_bind (spec_ret v) K)
      (K v).
  Proof.
    split; intros Φ;
      rewrite /spec_bind /spec_ret /=;
      done.
  Qed.

  Lemma spec_bind_ret_r_equiv
      (S : @spec Λ Σ)
      `{!SpecMono S} :
    spec_equiv
      (spec_bind S (λ v, spec_ret v))
      S.
  Proof.
    split; intros Φ;
      rewrite /spec_bind /spec_ret /=.
    - apply spec_mono.
      intros v; done.
    - apply spec_mono.
      intros v; done.
  Qed.

  Lemma spec_bind_assoc_equiv
      (S : @spec Λ Σ)
      (K L : val Λ → @spec Λ Σ) :
    spec_equiv
      (spec_bind
         (spec_bind S K)
         L)
      (spec_bind
         S
         (λ v, spec_bind (K v) L)).
  Proof.
    split; intros Φ;
      rewrite /spec_bind /=;
      done.
  Qed.

  Lemma has_spec_bind_ret_l_iff
      `{!irisGS Λ Σ}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (v : val Λ)
      (K : val Λ → @spec Λ Σ) :
    has_spec st E e
      (spec_bind (spec_ret v) K)
      ⊣⊢
    has_spec st E e (K v).
  Proof.
    apply has_spec_equiv.
    apply spec_bind_ret_l_equiv.
  Qed.

End spec_equivalence.

Section has_spec_return.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_of_val_ret
      (st : stuckness) (E : coPset)
      (v : val Λ) :
    ⊢ has_spec st E
         (of_val v)
         (spec_ret v).
  Proof.
    rewrite /has_spec /spec_ret /=.
    iIntros (Φ) "HΦ".
    iApply wp_value'.
    iExact "HΦ".
  Qed.

  Lemma spec_ret_refines_require_ensure
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    spec_refines
      (spec_ret v)
      (require (Q v) (ensure Q)).
  Proof.
    intros Φ.
    rewrite /spec_ret /require /ensure /=.
    iIntros "[HQ HK]".
    iApply ("HK" $! v with "HQ").
  Qed.

  Lemma has_spec_of_val_require_ensure
      (st : stuckness) (E : coPset)
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    ⊢ has_spec st E
         (of_val v)
         (require (Q v) (ensure Q)).
  Proof.
    iPoseProof (has_spec_of_val_ret st E v) as "Hret".
    iApply (has_spec_refines with "Hret").
    apply spec_ret_refines_require_ensure.
  Qed.

  Lemma wp_value_via_has_spec
      (st : stuckness) (E : coPset)
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    Q v
      ⊢
    WP (of_val v) @ st; E {{ Q }}.
  Proof.
    iIntros "HQ".
    iPoseProof
      (has_spec_of_val_require_ensure st E v Q)
      as "Hspec".
    iApply (has_spec_require_ensure_iff
      st E (of_val v) (Q v) Q with "Hspec HQ").
  Qed.

  Lemma programmed_spec_right_unit_smoke
      {X : Type}
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    spec_equiv
      (spec_bind
         (spec_family.spec_exists
            (λ x,
               require (A x)
                 (ensure (Q x))))
         (λ v, spec_ret v))
      (spec_family.spec_exists
         (λ x,
            require (A x)
              (ensure (Q x)))).
  Proof.
    apply spec_bind_ret_r_equiv.
    typeclasses eauto.
  Qed.

End has_spec_return.
