(** The [has_spec] judgment and its weakest-precondition rules. *)
From iris.program_logic Require Import lifting weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.spec Require Export spec.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Section has_spec_core.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Definition has_spec
      (st : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) : iProp Σ :=
    (∀ Φ : val Λ → iProp Σ,
        S Φ -∗ WP e @ st; E {{ Φ }})%I.

  Lemma has_spec_require_ensure_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e (spec_require P (spec_ensure Q))
      ⊣⊢
    (P -∗ WP e @ st; E {{ Q }}).
  Proof.
    rewrite /has_spec /spec_require /spec_ensure /=.
    iSplit.
    - iIntros "Hs HP".
      iApply ("Hs" $! Q).
      iSplitL "HP"; first done.
      iIntros (v) "HQ".
      iExact "HQ".
    - iIntros "Htriple" (Φ) "[HP HK]".
      iDestruct ("Htriple" with "HP") as "Hwp".
      iApply (wp_wand with "Hwp").
      iIntros (v) "HQ".
      iApply ("HK" with "HQ").
  Qed.
End has_spec_core.

Section has_spec_family.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Lemma has_spec_exists_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S : X → @spec Λ Σ) :
    has_spec st E e (spec_exists S)
      ⊣⊢
    (∀ x : X, has_spec st E e (S x)).
  Proof.
    rewrite /has_spec /spec_exists /=.
    iSplit.
    - iIntros "H" (x Φ) "HS".
      iApply ("H" $! Φ).
      iExists x.
      iExact "HS".
    - iIntros "H" (Φ) "HS".
      iDestruct "HS" as (x) "HS".
      iApply ("H" $! x Φ).
      iExact "HS".
  Qed.

  Lemma has_spec_dependent_require_ensure_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    has_spec st E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
      ⊣⊢
    (∀ x, A x -∗ WP e @ st; E {{ Q x }}).
  Proof.
    rewrite has_spec_exists_iff.
    iSplit.
    - iIntros "H" (x).
      rewrite -has_spec_require_ensure_iff.
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite has_spec_require_ensure_iff.
      iApply ("H" $! x).
  Qed.
End has_spec_family.

Section has_spec_structural.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Lemma has_spec_require_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (S : @spec Λ Σ) :
    has_spec st E e (spec_require P S)
      ⊣⊢
    (P -∗ has_spec st E e S).
  Proof.
    rewrite /has_spec /spec_require /=.
    iSplit.
    - iIntros "H HP" (Φ) "HS".
      iApply ("H" $! Φ).
      iFrame.
    - iIntros "H" (Φ) "[HP HS]".
      iDestruct ("H" with "HP") as "H".
      iApply ("H" $! Φ).
      iExact "HS".
  Qed.

  Lemma has_spec_ensure_iff
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e (spec_ensure Q)
      ⊣⊢
    WP e @ st; E {{ Q }}.
  Proof.
    rewrite /has_spec /spec_ensure /=.
    iSplit.
    - iIntros "H".
      iApply ("H" $! Q).
      iIntros (v) "HQ".
      iExact "HQ".
    - iIntros "HWP" (Φ) "HK".
      iApply (wp_wand with "HWP").
      iIntros (v) "HQ".
      iApply ("HK" with "HQ").
  Qed.

  Lemma has_spec_dependent_require_iff
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (K : X → @spec Λ Σ) :
    has_spec st E e
      (spec_exists
         (λ x, spec_require (A x) (K x)))
      ⊣⊢
    (∀ x, A x -∗ has_spec st E e (K x)).
  Proof.
    rewrite has_spec_exists_iff.
    iSplit.
    - iIntros "H" (x).
      rewrite -has_spec_require_iff.
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite has_spec_require_iff.
      iApply ("H" $! x).
  Qed.
End has_spec_structural.

Section has_spec_refinement.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Lemma has_spec_refines
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S T : @spec Λ Σ)
      (HST : spec_refines S T) :
    has_spec st E e S
      ⊢
    has_spec st E e T.
  Proof.
    rewrite /has_spec.
    iIntros "HS" (Φ) "HT".
    iApply ("HS" $! Φ).
    iApply (HST Φ).
    iExact "HT".
  Qed.
  Lemma has_spec_require_ensure_consequence
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P P' : iProp Σ)
      (Q Q' : val Λ → iProp Σ)
      (Hpre : P' ⊢ P)
      (Hpost : ∀ v, Q v ⊢ Q' v) :
    has_spec st E e (spec_require P (spec_ensure Q))
      ⊢
    has_spec st E e (spec_require P' (spec_ensure Q')).
  Proof.
    apply has_spec_refines.
    apply require_refines; first exact Hpre.
    apply ensure_refines.
    exact Hpost.
  Qed.
End has_spec_refinement.

Section has_spec_branch.
  Context {Λ : language} {Σ : gFunctors}.
    Context `{!irisGS Λ Σ}.

    Lemma has_spec_if_iff
        (st : stuckness) (E : coPset)
        (e : expr Λ)
        (b : bool)
        (S_then S_else : @spec Λ Σ) :
      has_spec st E e
        (spec_if b S_then S_else)
        ⊣⊢
      (if b
       then has_spec st E e S_then
       else has_spec st E e S_else).
    Proof.
      destruct b; rewrite /spec_if /=; done.
    Qed.

    Lemma has_spec_dependent_if_iff
        {X : Type}
        (st : stuckness) (E : coPset)
        (e : expr Λ)
        (A : X → iProp Σ)
        (cond : X → bool)
        (S_then S_else : X → @spec Λ Σ) :
      has_spec st E e
        (spec_exists
           (λ x,
              spec_require (A x)
                (spec_if (cond x)
                   (S_then x)
                   (S_else x))))
        ⊣⊢
      (∀ x,
         A x -∗
         (if cond x
          then has_spec st E e (S_then x)
          else has_spec st E e (S_else x)))%I.
    Proof.
      rewrite has_spec_dependent_require_iff.
      iSplit.
      - iIntros "H" (x) "HA".
        iDestruct ("H" $! x with "HA") as "Hbranch".
        rewrite -has_spec_if_iff.
        iExact "Hbranch".
      - iIntros "H" (x) "HA".
        rewrite has_spec_if_iff.
        iApply ("H" $! x with "HA").
    Qed.

    Lemma has_spec_programmed_if_iff
        {X : Type}
        (st : stuckness) (E : coPset)
        (e : expr Λ)
        (A R P_then P_else : X → iProp Σ)
        (cond : X → bool)
        (Q_then Q_else : X → val Λ → iProp Σ) :
      has_spec st E e
        (spec_exists
           (λ x,
              spec_require (A x)
                (spec_require (R x)
                  (spec_if (cond x)
                    (spec_require (P_then x)
                      (spec_ensure (Q_then x)))
                    (spec_require (P_else x)
                      (spec_ensure (Q_else x)))))))
        ⊣⊢
      (∀ x,
         A x -∗
         R x -∗
         (if cond x
          then P_then x -∗
               WP e @ st; E {{ Q_then x }}
          else P_else x -∗
               WP e @ st; E {{ Q_else x }}))%I.
    Proof.
      rewrite has_spec_dependent_require_iff.
      iSplit.
      - iIntros "H" (x) "HA HR".
        iDestruct ("H" $! x with "HA") as "H".
        iDestruct (has_spec_require_iff with "H") as "H".
        iDestruct ("H" with "HR") as "H".
        iDestruct (has_spec_if_iff with "H") as "H".
        destruct (cond x).
        + iDestruct (has_spec_require_iff with "H") as "H".
          iIntros "HP".
          iDestruct ("H" with "HP") as "H".
          iDestruct (has_spec_ensure_iff with "H") as "H".
          iExact "H".
        + iDestruct (has_spec_require_iff with "H") as "H".
          iIntros "HP".
          iDestruct ("H" with "HP") as "H".
          iDestruct (has_spec_ensure_iff with "H") as "H".
          iExact "H".
      - iIntros "H" (x) "HA".
        rewrite has_spec_require_iff.
        iIntros "HR".
        iDestruct ("H" $! x with "HA HR") as "H".
        rewrite has_spec_if_iff.
        destruct (cond x).
        + rewrite has_spec_require_iff.
          iIntros "HP".
          rewrite has_spec_ensure_iff.
          iApply ("H" with "HP").
        + rewrite has_spec_require_iff.
          iIntros "HP".
          rewrite has_spec_ensure_iff.
          iApply ("H" with "HP").
    Qed.

End has_spec_branch.

Section has_spec_bind.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Lemma has_spec_bind_ctx
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S : @spec Λ Σ)
      (K : val Λ → @spec Λ Σ) :
    ⊢ (has_spec st E e S -∗
     (∀ v,
        has_spec st E
          (C (of_val v))
          (K v)) -∗
     has_spec st E
       (C e)
       (spec_bind S K))%I.
  Proof.
    rewrite /has_spec /spec_bind /=.
    iIntros "He HC" (Φ) "HS".

    iApply (wp_bind C).

    iApply (wp_wand with "[He HS]").
    - iApply ("He" $! (λ v, K v Φ)).
      iExact "HS".
    - iIntros (v) "HK".
      iApply ("HC" $! v Φ).
      iExact "HK".
  Qed.

  Lemma has_spec_bind_require_ensure
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    ⊢ (has_spec st E e
       (spec_require P (spec_ensure Q)) -∗
     (∀ v,
        has_spec st E
          (C (of_val v))
          (spec_require (Q v) (spec_ensure R))) -∗
     has_spec st E
       (C e)
       (spec_require P (spec_ensure R)))%I.
  Proof.
    iIntros "He HC".

    iPoseProof
      (has_spec_bind_ctx
         C st E e
         (spec_require P (spec_ensure Q))
         (λ v, spec_require (Q v) (spec_ensure R))
         with "He HC")
      as "Hbind".

    iApply (has_spec_refines with "Hbind").
    apply spec_bind_require_ensure_refines.
  Qed.

  Lemma wp_bind_via_has_spec
      (C : expr Λ → expr Λ)
      `{!LanguageCtx C}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q R : val Λ → iProp Σ) :
    ⊢ ((P -∗ WP e @ st; E {{ Q }}) -∗
     (∀ v,
        Q v -∗
        WP C (of_val v) @ st; E {{ R }}) -∗
     P -∗
     WP C e @ st; E {{ R }})%I.
  Proof.
    iIntros "He HC".
    iApply (has_spec_require_ensure_iff st E (C e) P R).
    iApply (has_spec_bind_require_ensure C st E e P Q R
      with "[He] [HC]").
    - iApply (has_spec_require_ensure_iff st E e P Q).
      iExact "He".
    - iIntros (v).
      iApply (has_spec_require_ensure_iff
        st E (C (of_val v)) (Q v) R).
      iApply ("HC" $! v).
  Qed.
End has_spec_bind.

Section has_spec_equivalence.
  Context {Λ : language} {Σ : gFunctors}.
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
End has_spec_equivalence.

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
  Lemma has_spec_of_val_require_ensure
      (st : stuckness) (E : coPset)
      (v : val Λ)
      (Q : val Λ → iProp Σ) :
    ⊢ has_spec st E
         (of_val v)
         (spec_require (Q v) (spec_ensure Q)).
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
End has_spec_return.

Section has_spec_frame.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Lemma has_spec_frame
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (R : iProp Σ)
      (S : @spec Λ Σ) :
    ⊢ has_spec st E e S -∗
      has_spec st E e (spec_frame R S).
  Proof.
    rewrite /has_spec /spec_frame /=.
    iIntros "Hspec" (Φ) "[HR HS]".
    iApply (wp_frame_wand with "HR").
    iApply ("Hspec" $! (λ v, R -∗ Φ v)).
    iExact "HS".
  Qed.
  Lemma has_spec_require_ensure_frame
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P R : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ⊢ has_spec st E e
         (spec_require P (spec_ensure Q))
       -∗
       has_spec st E e
         (spec_require (P ∗ R)
           (spec_ensure (λ v, Q v ∗ R))).
  Proof.
    iIntros "Hspec".
    iPoseProof
      (has_spec_frame
         st E e R
         (spec_require P (spec_ensure Q))
         with "Hspec")
      as "Hframe".
    destruct
      (spec_frame_require_ensure_equiv R P Q)
      as [Href _].
    iApply (has_spec_refines with "Hframe").
    exact Href.
  Qed.

  Lemma wp_frame_via_has_spec
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P R : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ⊢ (P -∗ WP e @ st; E {{ Q }}) -∗
       (P ∗ R -∗
        WP e @ st; E {{ v, Q v ∗ R }}).
  Proof.
    iIntros "Htriple".
    iApply (has_spec_require_ensure_iff
      st E e (P ∗ R) (λ v, Q v ∗ R)).
    iApply (has_spec_require_ensure_frame
      st E e P R Q).
    iApply (has_spec_require_ensure_iff
      st E e P Q).
    iExact "Htriple".
  Qed.
End has_spec_frame.

Section spec_pure.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma has_spec_pure_exec
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e1 e2 : expr Λ)
      (S : @spec Λ Σ)
      (Hexec : PureExec φ n e1 e2)
      (Hφ : φ) :
    ⊢ has_spec st E e2 S -∗
      has_spec st E e1 S.
  Proof.
    rewrite /has_spec.
    iIntros "Hspec" (Φ) "HS".
    iApply
      (wp_pure_step_later
         st E e1 e2 φ n Φ
         Hexec Hφ).
    iNext n.
    iIntros "_".
    iApply ("Hspec" $! Φ with "HS").
  Qed.

  Lemma has_spec_pure_to_val
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e : expr Λ)
      (v : val Λ)
      (Hexec : PureExec φ n e (of_val v))
      (Hφ : φ) :
    ⊢ has_spec st E e (spec_ret v).
  Proof.
    iApply
      (has_spec_pure_exec
         st E φ n
         e (of_val v)
         (spec_ret v)
         Hexec Hφ).
    iApply has_spec_of_val_ret.
  Qed.

  Lemma wp_pure_via_has_spec
      `{!Inhabited (state Λ)}
      (st : stuckness)
      (E : coPset)
      (φ : Prop)
      (n : nat)
      (e1 e2 : expr Λ)
      (Φ : val Λ → iProp Σ)
      (Hexec : PureExec φ n e1 e2)
      (Hφ : φ) :
    WP e2 @ st; E {{ Φ }}
      ⊢
    WP e1 @ st; E {{ Φ }}.
  Proof.
    rewrite -!has_spec_ensure_iff.
    iApply
      (has_spec_pure_exec
         st E φ n e1 e2
         (spec_ensure Φ)
         Hexec Hφ).
  Qed.

End spec_pure.
