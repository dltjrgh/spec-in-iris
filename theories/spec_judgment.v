From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import
  spec_core
  spec_family
  spec_structural
  spec_proofmode
  spec_dsl.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Declare Custom Entry spec_judgment.

Notation "'JUDGMENT' j 'END'" := j
  (j custom spec_judgment at level 99).

Notation "e '@' st ';' E 'satisfies' s" :=
  (has_spec st E e s)
  (in custom spec_judgment at level 90,
   e constr at level 200,
   st constr at level 200,
   E constr at level 200,
   s custom spec at level 99).

Notation "'{' P '}' e '@' st ';' E '{' v ',' Q '}'" :=
  (has_spec st E e
     (spec_core.require P
        (spec_core.ensure (λ v, Q))))
  (in custom spec_judgment at level 90,
   P constr at level 200,
   e constr at level 200,
   st constr at level 200,
   E constr at level 9,
   v ident,
   Q constr at level 200).

Section spec_judgment_tests.
  Context {Λ : language} {Σ : gFunctors}.

  Definition general_judgment_surface
      `{!irisGS Λ Σ}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (S : @spec Λ Σ) : iProp Σ :=
    JUDGMENT
      e @ st; E satisfies
        use S
    END.

  Lemma general_judgment_expands
      `{!irisGS Λ Σ}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (S : @spec Λ Σ) :
    general_judgment_surface st E e S
    =
    has_spec st E e S.
  Proof.
    reflexivity.
  Qed.

  Definition hoare_judgment_surface
      `{!irisGS Λ Σ}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) : iProp Σ :=
    JUDGMENT
      { P } e @ st; E { v, Q v }
    END.

  Definition hoare_judgment_via_dsl
      `{!irisGS Λ Σ}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) : iProp Σ :=
    JUDGMENT
      e @ st; E satisfies
        require P;
        ensure v, Q v
    END.

  Lemma hoare_judgment_is_dsl
      `{!irisGS Λ Σ}
      (st : stuckness)
      (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    hoare_judgment_surface st E e P Q
    =
    hoare_judgment_via_dsl st E e P Q.
  Proof.
    reflexivity.
  Qed.

  Section judgment_semantics.
    Context `{!irisGS Λ Σ}.

    Lemma hoare_judgment_iff
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (P : iProp Σ)
        (Q : val Λ → iProp Σ) :
      hoare_judgment_surface st E e P Q
      ⊣⊢
      (P -∗ WP e @ st; E {{ Q }}).
    Proof.
      unfold hoare_judgment_surface.
      apply has_spec_require_ensure_iff.
    Qed.

    Definition dependent_judgment_surface
        {X : Type}
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (A : X → iProp Σ)
        (Q : X → val Λ → iProp Σ) : iProp Σ :=
      JUDGMENT
        e @ st; E satisfies
          require x : X, A x;
          ensure v, Q x v
      END.

    Lemma dependent_judgment_iff
        {X : Type}
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (A : X → iProp Σ)
        (Q : X → val Λ → iProp Σ) :
      dependent_judgment_surface st E e A Q
      ⊣⊢
      (∀ x,
         A x -∗
         WP e @ st; E {{ Q x }}).
    Proof.
      unfold dependent_judgment_surface.
      apply has_spec_dependent_require_ensure_iff.
    Qed.

    Lemma hoare_judgment_apply_smoke
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (P : iProp Σ)
        (Q : val Λ → iProp Σ) :
      hoare_judgment_surface st E e P Q
      ⊢
      P -∗ WP e @ st; E {{ Q }}.
    Proof.
      iIntros "Hspec HP".
      iApply ("Hspec" with "HP").
    Qed.

    Lemma dependent_judgment_apply_smoke
        {X : Type}
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (A : X → iProp Σ)
        (Q : X → val Λ → iProp Σ) :
      dependent_judgment_surface st E e A Q
      ⊢
      (∀ x,
         A x -∗
         WP e @ st; E {{ Q x }}).
    Proof.
      iIntros "Hspec" (x) "HA".
      iApply ("Hspec" $! x with "HA").
    Qed.

  End judgment_semantics.
End spec_judgment_tests.

Print Assumptions general_judgment_expands.
Print Assumptions hoare_judgment_is_dsl.
Print Assumptions hoare_judgment_iff.
Print Assumptions dependent_judgment_iff.
Print Assumptions dependent_judgment_apply_smoke.
