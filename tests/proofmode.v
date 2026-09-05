(** Regression tests for [iApplySpec] and [iSpecBind]. *)
From iris.heap_lang Require Import lang notation proofmode.
From iris.program_logic Require Import weakestpre.
From spec_in_iris Require Import has_spec persistent proofmode spec.
From spec_in_iris.prelude Require Import options.

Section apply_spec.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma into_has_spec_raw_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) :
    has_spec s E e S ⊢ has_spec s E e S.
  Proof.
    apply into_has_spec.
  Qed.

  Lemma into_has_spec_persistent_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) :
    persistent_has_spec s E e S ⊢ has_spec s E e S.
  Proof.
    apply into_has_spec.
  Qed.

  Lemma into_has_spec_texan_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊢
    has_spec s E e
      (spec_require P (spec_ensure Q)).
  Proof.
    apply into_has_spec.
  Qed.

  Lemma into_has_spec_raw_resolution_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) :
    ∃ (s' : stuckness) (E' : coPset)
        (e' : expr Λ) (S' : spec Λ Σ),
      IntoHasSpec
        (has_spec s E e S)
        s' E' e' S' ∧
      s' = s ∧ E' = E ∧ e' = e ∧ S' = S.
  Proof.
    do 4 eexists.
    split.
    - typeclasses eauto.
    - repeat split; reflexivity.
  Qed.

  Lemma into_has_spec_persistent_resolution_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ) (S : spec Λ Σ) :
    ∃ (s' : stuckness) (E' : coPset)
        (e' : expr Λ) (S' : spec Λ Σ),
      IntoHasSpec
        (persistent_has_spec s E e S)
        s' E' e' S' ∧
      s' = s ∧ E' = E ∧ e' = e ∧ S' = S.
  Proof.
    do 4 eexists.
    split.
    - typeclasses eauto.
    - repeat split; reflexivity.
  Qed.

  Lemma into_has_spec_texan_resolution_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ∃ (s' : stuckness) (E' : coPset)
        (e' : expr Λ) (S' : spec Λ Σ),
      IntoHasSpec
        (({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I)
        s' E' e' S' ∧
      s' = s ∧
      E' = E ∧
      e' = e ∧
      S' = spec_require P (spec_ensure Q).
  Proof.
    do 4 eexists.
    split.
    - typeclasses eauto.
    - lazymatch goal with
      | |- ?G =>
          tryif has_evar G
          then fail 1 "IntoHasSpec left unresolved output evars"
          else idtac
      end.
      repeat split; reflexivity.
  Qed.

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

  Lemma iApplySpec_persistent_ensure_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (Q : val Λ → iProp Σ) :
    persistent_has_spec s E e (spec_ensure Q)
    ⊢ WP e @ s; E {{ Q }}.
  Proof.
    iIntros "Hspec".
    iApplySpec "Hspec".
  Qed.

  Lemma iApplySpec_persistent_require_ensure_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊢ P -∗ WP e @ s; E {{ Q }}.
  Proof.
    iIntros "Hspec HP".
    iApplySpec "Hspec".
    rewrite /spec_require /spec_ensure /=.
    iSplitL "HP".
    - iExact "HP".
    - iIntros (v) "HQ".
      iExact "HQ".
  Qed.

  Lemma iApplySpec_texan_smoke
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊢ P -∗ WP e @ s; E {{ Q }}.
  Proof.
    iIntros "Htexan HP".
    iApplySpec "Htexan".
    rewrite /spec_require /spec_ensure /=.
    iSplitL "HP".
    - iExact "HP".
    - iIntros (v) "HQ".
      iExact "HQ".
  Qed.

  Lemma iApplySpec_texan_of_val_smoke
      (s : stuckness) (E : coPset)
      (v : val Λ)
      (P : iProp Σ)
      (Q : val Λ → iProp Σ) :
    ({{{ P }}}
       of_val v @ s; E
     {{{ r, RET r; Q r }}})%I
    ⊢ P -∗ WP (of_val v) @ s; E {{ Q }}.
  Proof.
    iIntros "Htexan HP".
    iApplySpec "Htexan".
    rewrite /spec_require /spec_ensure /=.
    iSplitL "HP".
    - iExact "HP".
    - iIntros (r) "HQ".
      iExact "HQ".
  Qed.

  Lemma iApplySpec_persistent_dependent_via_view_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    persistent_has_spec s E e
      (spec_exists
         (λ x,
            spec_require (A x)
              (spec_ensure (Q x))))
    ⊢ ∀ x, A x -∗ WP e @ s; E {{ Q x }}.
  Proof.
    iIntros "Hspec" (x) "HA".
    iPoseProof (into_has_spec with "Hspec") as "Hraw".
    iApplySpec ("Hraw" $! x with "HA").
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

  Lemma iApplySpec_rejects_persistent_wrong_expression
      (s : stuckness) (E : coPset)
      (e1 e2 : expr Λ)
      (Q : val Λ → iProp Σ) :
    persistent_has_spec s E e1 (spec_ensure Q)
    ⊢ WP e2 @ s; E {{ Q }} -∗
      WP e2 @ s; E {{ Q }}.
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
