(** Regression tests for specification and judgment notation. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import has_spec notation spec.
From spec_in_iris.prelude Require Import options.

Import spec_in_iris.notation.

Section notation.
  Context {Λ : language} {Σ : gFunctors}.

  Definition programmed_raw
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) : spec Λ Σ :=
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x) (spec_ensure (Q_then x)))
               (spec_require (P_else x) (spec_ensure (Q_else x)))))).

  Definition programmed_dsl
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) : spec Λ Σ :=
    SPEC
      require x : X, A x;
      require R x;
      if cond x then
        require P_then x;
        ensure v, Q_then x v
      else
        require P_else x;
        ensure v, Q_else x v
    END.

  Lemma programmed_dsl_expands
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else : X → val Λ → iProp Σ) :
    programmed_dsl A R P_then P_else cond Q_then Q_else
    = programmed_raw A R P_then P_else cond Q_then Q_else.
  Proof. reflexivity. Qed.

  Context `{!irisGS Λ Σ}.

  Definition general_judgment
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (S : spec Λ Σ) : iProp Σ :=
    JUDGMENT e @ s; E satisfies use S END.

  Lemma general_judgment_expands
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (S : spec Λ Σ) :
    general_judgment s E e S = has_spec s E e S.
  Proof. reflexivity. Qed.

  Definition hoare_judgment
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) : iProp Σ :=
    JUDGMENT { P } e @ s; E { v, Q v } END.

  Lemma hoare_judgment_iff
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    hoare_judgment s E e P Q
    ⊣⊢ (P -∗ WP e @ s; E {{ Q }}).
  Proof.
    unfold hoare_judgment.
    apply has_spec_require_ensure.
  Qed.

  Definition dependent_judgment
      {X : Type}
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) : iProp Σ :=
    JUDGMENT
      e @ s; E satisfies
        require x : X, A x;
        ensure v, Q x v
    END.

  Lemma dependent_judgment_iff
      {X : Type}
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    dependent_judgment s E e A Q
    ⊣⊢ (∀ x, A x -∗ WP e @ s; E {{ Q x }}).
  Proof.
    unfold dependent_judgment.
    apply has_spec_exists_require_ensure.
  Qed.

  Fail Definition non_boolean_branch
      (Q : val Λ → iProp Σ) : spec Λ Σ :=
    SPEC
      if 0 then
        ensure v, Q v
      else
        ensure v, Q v
    END.

  Fail Definition non_spec_judgment
      (s : stuckness)
      (E : coPset)
      (e : expr Λ) : iProp Σ :=
    JUDGMENT e @ s; E satisfies use True END.
End notation.
