(** Proof-mode instances and tactics for first-class specifications. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec spec.
From spec_in_iris.prelude Require Import options.

Section spec_proofmode.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Global Instance into_forall_has_spec_exists
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (S : X → spec Λ Σ) :
    IntoForall
      (has_spec s E e (spec_exists S))
      (λ x, has_spec s E e (S x)).
  Proof.
    rewrite /IntoForall has_spec_exists.
    done.
  Qed.

  Global Instance into_wand_has_spec_require
      (p : bool)
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (S : spec Λ Σ) :
    IntoWand p false
      (has_spec s E e (spec_require P S))
      P
      (has_spec s E e S).
  Proof.
    destruct p.
    - rewrite /IntoWand /= has_spec_require.
      iIntros "#Hspec HP".
      iApply ("Hspec" with "HP").
    - rewrite /IntoWand /= has_spec_require.
      done.
  Qed.

  Global Instance from_assumption_has_spec_ensure
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (Q : val Λ → iProp Σ) :
    FromAssumption false
      (has_spec s E e (spec_ensure Q))
      (WP e @ s; E {{ Q }}).
  Proof.
    rewrite /FromAssumption /= has_spec_ensure.
    done.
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

Tactic Notation "iSpecBind" open_constr(ctx) :=
  iApply (has_spec_bind_ctx ctx _ _ _ _ _).
