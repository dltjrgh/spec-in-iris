From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_proofmode
  spec_judgment.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.spec_dsl.

Local Open Scope bi_scope.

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

Section spec_tactics_tests.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma iApplySpec_hoare_judgment_smoke
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    (JUDGMENT
       { P } e @ st; E { v, Q v }
     END)
    ⊢
    P -∗ WP e @ st; E {{ Q }}.
  Proof.
    iIntros "Hspec HP".
    iApplySpec ("Hspec" with "HP").
  Qed.

  Lemma iApplySpec_dependent_judgment_smoke
      {X : Type}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    (JUDGMENT
       e @ st; E satisfies
         require x : X, A x;
         ensure v, Q x v
     END)
    ⊢
    (∀ x,
       A x -∗
       WP e @ st; E {{ Q x }}).
  Proof.
    iIntros "Hspec" (x) "HA".
    iApplySpec ("Hspec" $! x with "HA").
  Qed.

  Lemma iApplySpec_rejects_non_spec
      (P : iProp Σ) :
    P ⊢ P.
  Proof.
    iIntros "HP".

    Fail iApplySpec "HP".

    iExact "HP".
  Qed.

  Lemma iApplySpec_rejects_wrong_expression
      (st : stuckness)
      (E : coPset)
      (e1 e2 : expr Λ)
      (Q : val Λ → iProp Σ) :
    has_spec st E e1 (spec_core.ensure Q)
      ⊢
    WP e2 @ st; E {{ Q }}
      -∗
    WP e2 @ st; E {{ Q }}.
  Proof.
    iIntros "Hspec Hwp".

    Fail iApplySpec "Hspec".

    iExact "Hwp".
  Qed.
End spec_tactics_tests.

Print Assumptions iApplySpec_hoare_judgment_smoke.
Print Assumptions iApplySpec_dependent_judgment_smoke.
Print Assumptions iApplySpec_rejects_non_spec.
