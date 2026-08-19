(** Proof-mode instances and tactics for first-class specifications. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.spec Require Export rules.
From spec_in_iris.prelude Require Import options.

Section spec_proofmode.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Global Instance into_forall_has_spec_exists
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (S : X → @spec Λ Σ) :
    IntoForall
      (has_spec st E e (spec_exists S))
      (λ x, has_spec st E e (S x)).
  Proof.
    rewrite /IntoForall has_spec_exists_iff.
    done.
  Qed.

  Global Instance into_wand_has_spec_require
      (p : bool)
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (S : @spec Λ Σ) :
    IntoWand p false
      (has_spec st E e (spec_require P S))
      P
      (has_spec st E e S).
  Proof.
    destruct p.
    - rewrite /IntoWand /= has_spec_require_iff.
      iIntros "#Hspec HP".
      iApply ("Hspec" with "HP").
    - rewrite /IntoWand /= has_spec_require_iff.
      done.
  Qed.

  Global Instance from_assumption_has_spec_ensure
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (Q : val Λ → iProp Σ) :
    FromAssumption false
      (has_spec st E e (spec_ensure Q))
      (WP e @ st; E {{ Q }}).
  Proof.
    rewrite /FromAssumption /= has_spec_ensure_iff.
    done.
  Qed.

  Lemma proofmode_apply_dependent_smoke
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    has_spec st E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
      ⊢
    (∀ x,
       A x -∗
       WP e @ st; E {{ Q x }}).
  Proof.
    iIntros "Hspec" (x) "HA".
    iSpecialize ("Hspec" $! x).
    iSpecialize ("Hspec" with "HA").
    iExact "Hspec".
  Qed.

  Lemma proofmode_apply_if_smoke
      {X : Type}
      (st : stuckness) (E : coPset)
      (e : expr Λ)
      (A P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    has_spec st E e
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_if (cond x)
                (spec_require (P_then x)
                  (spec_ensure (Q_then x)))
                (spec_require (P_else x)
                  (spec_ensure (Q_else x))))))
      ⊢
    (∀ x,
       A x -∗
       (if cond x
        then P_then x -∗
             WP e @ st; E {{ Q_then x }}
        else P_else x -∗
             WP e @ st; E {{ Q_else x }}))%I.
  Proof.
    iIntros "Hspec" (x) "HA".
    iSpecialize ("Hspec" $! x).
    iSpecialize ("Hspec" with "HA").

    iDestruct (has_spec_if_iff with "Hspec") as "Hspec".
    destruct (cond x).

    - iIntros "HP".
      iSpecialize ("Hspec" with "HP").
      iExact "Hspec".

    - iIntros "HP".
      iSpecialize ("Hspec" with "HP").
      iExact "Hspec".
  Qed.

End spec_proofmode.

Tactic Notation "iApplySpec" open_constr(lem) :=
  iPoseProofCore lem as false
    (fun H =>
       lazymatch iTypeOf H with
       | Some (_, @has_spec _ _ _ _ _ _ _) =>
           iApplyHyp H
       | Some (_, ?P) =>
           fail 1
             "iApplySpec: expected a [has_spec] conclusion"
             "after specialization, but got" P
       | None =>
           fail 1
             "iApplySpec: the proof-mode term did not produce"
             "an accessible hypothesis"
       end);
  iris.proofmode.reduction.pm_prettify.
