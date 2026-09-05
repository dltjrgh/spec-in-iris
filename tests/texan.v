(** Regression tests for the Iris Texan bridge. *)
From iris.heap_lang Require Import lang notation proofmode.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From spec_in_iris Require Import persistent spec texan.
From spec_in_iris.prelude Require Import options.


Section texan.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.
  Implicit Types P : iProp Σ.
  Implicit Types Q : val Λ → iProp Σ.
  Implicit Types e : expr Λ.
  Implicit Types s : stuckness.
  Implicit Types E : coPset.

  Lemma texan_triple_shape_smoke
      s E e P Q :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊣⊢
    (□ ∀ Φ,
        P -∗
        ▷ (∀ v, Q v -∗ Φ v) -∗
        WP e @ s; E {{ Φ }})%I.
  Proof. done. Qed.

  Lemma texan_triple_to_persistent_has_spec_smoke
      s E e P Q :
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I
    ⊢
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q)).
  Proof.
    apply texan_triple_to_persistent_has_spec_require_ensure.
  Qed.

  Lemma texan_triple_to_persistent_has_spec_of_val_smoke
      s E (v : val Λ) P Q :
    ({{{ P }}}
       (of_val v) @ s; E
     {{{ r, RET r; Q r }}})%I
    ⊢
    persistent_has_spec s E (of_val v)
      (spec_require P (spec_ensure Q)).
  Proof.
    apply texan_triple_to_persistent_has_spec_require_ensure.
  Qed.

  Lemma persistent_has_spec_to_texan_triple_smoke
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_to_texan_triple.
    exact He.
  Qed.

  Lemma persistent_has_spec_texan_triple_smoke
      s E e P Q
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_require P (spec_ensure Q))
    ⊣⊢
    ({{{ P }}} e @ s; E {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_texan.
    exact He.
  Qed.
End texan.

Section heap_lang_texan.
  Context `{!heapGS Σ}.
  Implicit Types P : iProp Σ.
  Implicit Types Q : heap_lang.val → iProp Σ.

  Lemma persistent_has_spec_texan_triple_heap_lang_smoke
      P Q :
    persistent_has_spec NotStuck ⊤
      (((λ: "x", "x") #())%E)
      (spec_require P (spec_ensure Q))
    ⊣⊢
    ({{{ P }}}
       (((λ: "x", "x") #())%E) @ NotStuck; ⊤
     {{{ v, RET v; Q v }}})%I.
  Proof.
    apply persistent_has_spec_require_ensure_texan.
    done.
  Qed.
End heap_lang_texan.

Section texan_family_tests.
  Context {Λ : language}.
  Context `{!irisGS Λ Σ}.

  Lemma texan_triple_family_to_persistent_has_spec_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I
    ⊢
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x)))).
  Proof.
    apply texan_triple_family_to_persistent_has_spec_exists_require_ensure.
  Qed.

  Lemma persistent_has_spec_to_texan_triple_family_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ)
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊢
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I.
  Proof.
    apply persistent_has_spec_exists_require_ensure_to_texan_triple_family.
    exact He.
  Qed.

  Lemma persistent_has_spec_texan_triple_family_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ)
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊣⊢
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I.
  Proof.
    apply persistent_has_spec_exists_require_ensure_texan_family.
    exact He.
  Qed.

  Lemma texan_triple_family_shape_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    (∀ x : X,
       ({{{ A x }}} e @ s; E {{{ v, RET v; Q x v }}})%I)%I
    ⊣⊢
    (∀ x : X,
       □ ∀ Φ,
           A x -∗
           ▷ (∀ v, Q x v -∗ Φ v) -∗
           WP e @ s; E {{ Φ }})%I.
  Proof. done. Qed.

  Lemma texan_triple_family_to_persistent_has_spec_of_val_smoke
      {X : Type}
      (s : stuckness) (E : coPset)
      (v0 : val Λ)
      (A : X → iProp Σ)
      (Q : X → val Λ → iProp Σ) :
    (∀ x : X,
       ({{{ A x }}}
          (of_val v0) @ s; E
        {{{ r, RET r; Q x r }}})%I)%I
    ⊢
    persistent_has_spec s E (of_val v0)
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x)))).
  Proof.
    apply texan_triple_family_to_persistent_has_spec_exists_require_ensure.
  Qed.

  Lemma persistent_has_spec_nested_texan_family_smoke
      {X : Type}
      (Y : X → Type)
      (s : stuckness) (E : coPset)
      (e : expr Λ)
      (A : ∀ x : X, Y x → iProp Σ)
      (Q : ∀ x : X, Y x → val Λ → iProp Σ)
      (He : TCEq (to_val e) None) :
    persistent_has_spec s E e
      (spec_exists
         (λ x : X,
            spec_exists
              (λ y : Y x,
                 spec_require (A x y) (spec_ensure (Q x y)))))
    ⊣⊢
    (∀ (x : X) (y : Y x),
       ({{{ A x y }}}
          e @ s; E
        {{{ v, RET v; Q x y v }}})%I)%I.
  Proof.
    rewrite (persistent_has_spec_exists s E e
      (λ x : X,
         spec_exists
           (λ y : Y x,
              spec_require (A x y) (spec_ensure (Q x y))))).
    iSplit.
    - iIntros "H" (x).
      rewrite -(persistent_has_spec_exists_require_ensure_texan_family
        s E e (A x) (Q x) He).
      iApply ("H" $! x).
    - iIntros "H" (x).
      rewrite (persistent_has_spec_exists_require_ensure_texan_family
        s E e (A x) (Q x) He).
      iApply ("H" $! x).
  Qed.
End texan_family_tests.

Section heap_lang_texan_family_tests.
  Context `{!heapGS Σ}.

  Lemma persistent_has_spec_texan_family_heap_lang_smoke
      {X : Type}
      (A : X → iProp Σ)
      (Q : X → heap_lang.val → iProp Σ) :
    persistent_has_spec NotStuck ⊤
      (((λ: "x", "x") #())%E)
      (spec_exists
         (λ x, spec_require (A x) (spec_ensure (Q x))))
    ⊣⊢
    (∀ x : X,
       ({{{ A x }}}
          (((λ: "x", "x") #())%E) @ NotStuck; ⊤
        {{{ v, RET v; Q x v }}})%I)%I.
  Proof.
    apply persistent_has_spec_exists_require_ensure_texan_family.
    done.
  Qed.
End heap_lang_texan_family_tests.
