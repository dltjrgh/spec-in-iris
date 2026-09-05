(** Proof-mode instances and tactics for first-class specifications. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec persistent spec texan.
From spec_in_iris.prelude Require Import options.

Section spec_proofmode.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Class IntoHasSpec
      (R : iProp Σ)
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) : Prop := {
    into_has_spec : R ⊢ has_spec s E e S
  }.
  Global Hint Mode IntoHasSpec ! - - - -
    : typeclass_instances.

  Global Instance into_has_spec_raw
      s E e S :
    IntoHasSpec
      (has_spec s E e S)
      s E e S.
  Proof.
    constructor.
    done.
  Qed.

  Global Instance into_has_spec_persistent
      s E e S :
    IntoHasSpec
      (persistent_has_spec s E e S)
      s E e S.
  Proof.
    constructor.
    apply persistent_has_spec_elim.
  Qed.

  Global Instance into_has_spec_texan
      s E e P Q :
    IntoHasSpec
      (({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I)
      s E e
      (spec_require P (spec_ensure Q)).
  Proof.
    constructor.
    iIntros "Htexan".
    iApply persistent_has_spec_elim.
    iApply texan_triple_to_persistent_has_spec_require_ensure.
    iExact "Htexan".
  Qed.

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

Local Ltac iApplySpecViaView H R :=
  let Hspec := iFresh in
  tryif iPoseProof
          (into_has_spec (R := R) with H) as Hspec
  then iApplyHyp Hspec
  else fail 1
         "iApplySpec: no [IntoHasSpec] view for" R.

Tactic Notation "iApplySpec" open_constr(lem) :=
  iPoseProofCore lem as false
    (fun H =>
       lazymatch iTypeOf H with
       | Some (_, @has_spec _ _ _ _ _ _ _) =>
           iApplyHyp H
       | Some (_, ?R) =>
           iApplySpecViaView H R
       | None =>
           fail 1
             "iApplySpec: the proof-mode term did not produce"
             "an accessible hypothesis"
       end);
  iris.proofmode.reduction.pm_prettify.

Tactic Notation "iSpecBind" open_constr(ctx) :=
  iApply (has_spec_bind_ctx ctx _ _ _ _ _).
