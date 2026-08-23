(** Regression tests for [iApplySpec] and [iSpecBind]. *)
From iris.heap_lang Require Import lang notation proofmode.
From iris.program_logic Require Import weakestpre.
From spec_in_iris Require Import has_spec proofmode spec.
From spec_in_iris.prelude Require Import options.

Section apply_spec.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma iApplySpec_dependent_smoke
      {X : Type}
      (s : stuckness)
      (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊢ (∀ x, A x -∗ WP e @ s; E {{ Q x }}).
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
      (s : stuckness)
      (E : coPset)
      (e1 e2 : expr Λ)
      (Q : val Λ → iProp Σ) :
    has_spec s E e1 (spec_ensure Q)
    ⊢ WP e2 @ s; E {{ Q }} -∗ WP e2 @ s; E {{ Q }}.
  Proof.
    iIntros "Hspec Hwp".
    Fail iApplySpec "Hspec".
    iExact "Hwp".
  Qed.
End apply_spec.

Section spec_bind.
  Context `{!heapGS Σ}.

  Lemma iSpecBind_smoke :
    ⊢ has_spec NotStuck ⊤
        ((λ: "x", "x") #())
        (spec_bind
           (spec_ret #())
           (λ v, spec_ensure (λ r, ⌜r = v⌝))).
  Proof.
    iSpecBind (fill [AppRCtx (λ: "x", "x")%E]).
    - iApply has_spec_of_val.
    - iIntros (v).
      rewrite has_spec_ensure.
      wp_pures.
      done.
  Qed.
End spec_bind.
