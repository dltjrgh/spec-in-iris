From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_refinement spec_structural.
From spec_in_iris.prelude Require Import options.

Import spec_core spec_family.

Section spec_branch.
  Context {Λ : language} {Σ : gFunctors}.

  Definition spec_if
      (b : bool)
      (S_then S_else : @spec Λ Σ) : @spec Λ Σ :=
    if b then S_then else S_else.

  Lemma spec_if_refines
      (b : bool)
      (S_then S_else T_then T_else : @spec Λ Σ)
      (H_then : spec_refines S_then T_then)
      (H_else : spec_refines S_else T_else) :
    spec_refines
      (spec_if b S_then S_else)
      (spec_if b T_then T_else).
  Proof.
    destruct b; assumption.
  Qed.

  Section has_spec_branch.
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
              require (A x)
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
              require (A x)
                (require (R x)
                  (spec_if (cond x)
                    (require (P_then x)
                      (ensure (Q_then x)))
                    (require (P_else x)
                      (ensure (Q_else x)))))))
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
End spec_branch.
