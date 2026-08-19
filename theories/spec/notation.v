(** Surface syntax for specifications and specification judgments.

The reserved keywords are [SPEC], [END], [JUDGMENT], [require], [ensure],
[use], and [satisfies]. *)
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris.spec Require Export proofmode.
From spec_in_iris.prelude Require Import options.

Local Open Scope bi_scope.

Declare Custom Entry spec.

Notation "'SPEC' s 'END'" := s
  (s custom spec at level 99).

(* The shared level lets Rocq factor the two [require] prefixes at [:] or [;]. *)
Notation "'require' P ';' S" :=
  (spec_require P S)
  (in custom spec at level 90,
   P constr at level 99,
   S custom spec at level 90,
   right associativity).

Notation "'require' x ':' X ',' P ';' S" :=
  (spec_exists
     (λ x : X,
        spec_require P S))
  (in custom spec at level 90,
   x constr at level 99 as name,
   X constr at level 200,
   P constr at level 200,
   S custom spec at level 90,
   right associativity).

Notation "'ensure' v ',' Q" :=
  (spec_ensure (λ v, Q))
  (in custom spec at level 90,
   v ident,
   Q constr at level 200).

Notation "'if' b 'then' S1 'else' S2" :=
  (spec_if b S1 S2)
  (in custom spec at level 80,
   b constr at level 200,
   S1 custom spec at level 90,
   S2 custom spec at level 90).

Notation "'use' S" := S
  (in custom spec at level 0,
   S constr at level 200).

Section spec_dsl_tests.
  Context {Λ : language} {Σ : gFunctors}.

  Definition programmed_raw
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else :
         X → val Λ → iProp Σ) : @spec Λ Σ :=
    spec_exists
      (λ x,
         spec_require (A x)
           (spec_require (R x)
             (spec_if (cond x)
               (spec_require (P_then x)
                 (spec_ensure (Q_then x)))
               (spec_require (P_else x)
                 (spec_ensure (Q_else x)))))).

  Definition programmed_dsl
      {X : Type}
      (A R P_then P_else : X → iProp Σ)
      (cond : X → bool)
      (Q_then Q_else :
         X → val Λ → iProp Σ) : @spec Λ Σ :=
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
      (Q_then Q_else :
         X → val Λ → iProp Σ) :
    programmed_dsl
      A R P_then P_else cond Q_then Q_else
    =
    programmed_raw
      A R P_then P_else cond Q_then Q_else.
  Proof.
    reflexivity.
  Qed.

  Section dsl_semantics.
    Context `{!irisGS Λ Σ}.

    Lemma has_spec_programmed_dsl_iff
        {X : Type}
        (st : stuckness)
        (E : coPset)
        (e : expr Λ)
        (A R P_then P_else : X → iProp Σ)
        (cond : X → bool)
        (Q_then Q_else :
           X → val Λ → iProp Σ) :
      has_spec st E e
        (programmed_dsl
           A R P_then P_else
           cond Q_then Q_else)
      ⊣⊢
      (∀ x,
         A x -∗
         R x -∗
         (if cond x
          then
            P_then x -∗
            WP e @ st; E {{ Q_then x }}
          else
            P_else x -∗
            WP e @ st; E {{ Q_else x }}))%I.
    Proof.
      unfold programmed_dsl.
      apply has_spec_programmed_if_iff.
    Qed.

    Lemma programmed_dsl_mono_smoke
        {X : Type}
        (A R P_then P_else : X → iProp Σ)
        (cond : X → bool)
        (Q_then Q_else :
           X → val Λ → iProp Σ) :
      SpecMono
        (programmed_dsl
           A R P_then P_else
           cond Q_then Q_else).
    Proof.
      unfold programmed_dsl.
      typeclasses eauto.
    Qed.

  End dsl_semantics.
End spec_dsl_tests.

Print Assumptions programmed_dsl_expands.
Print Assumptions has_spec_programmed_dsl_iff.
Print Assumptions programmed_dsl_mono_smoke.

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
     (spec_require P
        (spec_ensure (λ v, Q))))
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
    has_spec st E e1 (spec_ensure Q)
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
